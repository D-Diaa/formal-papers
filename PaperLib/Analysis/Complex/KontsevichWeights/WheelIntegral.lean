module

public import PaperLib.Analysis.Complex.KontsevichWeights.AngleFunction
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Kontsevich Two-Vertex Wheel Integrals and Semicircular Arc Integrals

This module evaluates the two-vertex Kontsevich wheel integrals over the open upper half-plane
$\mathbb{H} = \{z \in \mathbb{C} \mid \mathrm{Im}(z) > 0\}$ together with the associated
one-dimensional semicircular boundary-arc integrals on $(0, \pi)$:

1. **Quadrant angle diffeomorphism at $x = i$**: explicit bijection between the open first quadrant
   $Q_+ = (0, \infty)^2$ and the open angle triangle
   $T_- = \{(\alpha, \beta) \in \mathbb{R}^2 \mid \pi < \alpha < 2\pi,\ 0 < \beta < \alpha - \pi\}$,
   differentiability, and Jacobian determinant identity
   $|\det D\Phi(u, v)| = \Omega(i, u + i v)$.
2. **Right- and left-quadrant wheel integrals at $x = i$**: exact closed-form evaluations over
   $\{y \in \mathbb{H} \mid \mathrm{Re}(y) > 0\}$ and $\{y \in \mathbb{H} \mid \mathrm{Re}(y) < 0\}$
   for all exponents $m, n \ge 1$ via change of variables and reflection $y \mapsto -\bar{y}$.
3. **General upper half-plane wheel integrals**: $G^{(1)}$-affine invariance yielding integrability
   and exact evaluations of both unsigned and signed wheel integrals for every $x \in \mathbb{H}$
   and $m, n \ge 1$, together with the $n = 1$ and $m = n$ specializations.
4. **Semicircular boundary-arc integrals**: closed-form evaluations along $q + e^{i\alpha}$ for
   $\alpha \in (0, \pi)$.

All results are proved under standard Lean axioms.

## Main declarations

- `openFirstQuadrant`, `lowerAngleTriangle`, `quadrantAngleMap`, `quadrantAngleInv`,
  `harmonicAngle_I_right_of_re_pos`, `harmonicAngle_I_left_of_quadrant`,
  `bijOn_quadrantAngleMap`, `injOn_quadrantAngleMap`, `image_quadrantAngleMap`,
  `differentiableAt_quadrantAngleMap`, `abs_det_fderiv_quadrantAngleMap`.
- `harmonicAngle_I_neg_conj`, `harmonicAngle_neg_conj_I`, `wheelDensity_I_neg_conj`,
  `integrableOn_wheelPowerDensity_I_re_pos`, `integral_wheelPowerDensity_I_re_pos`,
  `integrableOn_wheelPowerDensity_I_re_neg`, `integral_wheelPowerDensity_I_re_neg`.
- `reSign_affine`, `integrableOn_wheelPowerDensity`, `integrableOn_reSign_pow_wheelPowerDensity`,
  `integrableOn_reSign_wheelPowerDensity`, `integral_reSign_pow_wheelPowerDensity`,
  `integral_wheelPowerDensity`, `integral_reSign_wheelPowerDensity`,
  `integral_wheelPowerDensity_one_right`, `integral_wheelPowerDensity_self`.
- `semicirclePoint`, `harmonicAngle_semicirclePoint`, `hasDerivAt_harmonicAngle_semicirclePoint`,
  `boundaryHarmonicAngle_semicirclePoint`, `reStep_semicirclePoint`,
  `integrableOn_semicircle_boundaryHarmonicAngle_pow`,
  `integral_semicircle_boundaryHarmonicAngle_pow`,
  `integrableOn_semicircle_reStep_boundaryHarmonicAngle_pow`,
  `integral_semicircle_reStep_boundaryHarmonicAngle_pow`.

## Source correspondence

- M. Kontsevich, *Deformation quantization of Poisson manifolds*, Lett. Math. Phys. 66 (2003),
  157–216.
- M. Van den Bergh, *The Kontsevich weight of a wheel with spokes pointing outward*, Algebr.
  Represent. Theory 12 (2009), 443–479.
- P. Banks, E. Panzer, and B. Pym, *Multiple zeta values in deformation quantization*, Invent.
  Math. 222 (2020), 79–159.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology

namespace KontsevichWeights

/-! ### Quadrant Angle Diffeomorphism at `Complex.I` -/

/-- The open first quadrant `(0, ∞) × (0, ∞)` in `ℝ × ℝ`. -/
def openFirstQuadrant : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2}

theorem openFirstQuadrant_def : openFirstQuadrant = {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} := by rfl

@[simp]
theorem mem_openFirstQuadrant {p : ℝ × ℝ} : p ∈ openFirstQuadrant ↔ 0 < p.1 ∧ 0 < p.2 := by rfl

theorem openFirstQuadrant_eq_prod : openFirstQuadrant = Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) := by rfl

/-- The open lower angle triangle `{(α, β) | π < α < 2π ∧ 0 < β < α - π}`. -/
def lowerAngleTriangle : Set (ℝ × ℝ) :=
  {q : ℝ × ℝ | Real.pi < q.1 ∧ q.1 < 2 * Real.pi ∧ 0 < q.2 ∧ q.2 < q.1 - Real.pi}

theorem lowerAngleTriangle_def :
    lowerAngleTriangle =
      {q : ℝ × ℝ | Real.pi < q.1 ∧ q.1 < 2 * Real.pi ∧ 0 < q.2 ∧ q.2 < q.1 - Real.pi} := by rfl

@[simp]
theorem mem_lowerAngleTriangle {q : ℝ × ℝ} :
    q ∈ lowerAngleTriangle ↔
      Real.pi < q.1 ∧ q.1 < 2 * Real.pi ∧ 0 < q.2 ∧ q.2 < q.1 - Real.pi := by rfl

/-- The two-point harmonic angle coordinate map at `Complex.I`:
`(u, v) ↦ (φ(I, u + v I), φ(u + v I, I))`. -/
def quadrantAngleMap (p : ℝ × ℝ) : ℝ × ℝ :=
  (harmonicAngle Complex.I ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I),
    harmonicAngle ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) Complex.I)

theorem quadrantAngleMap_def (p : ℝ × ℝ) :
    quadrantAngleMap p =
      (harmonicAngle Complex.I ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I),
        harmonicAngle ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) Complex.I) := by rfl

@[simp]
theorem quadrantAngleMap_fst (p : ℝ × ℝ) :
    (quadrantAngleMap p).1 = harmonicAngle Complex.I ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) := by rfl

@[simp]
theorem quadrantAngleMap_snd (p : ℝ × ℝ) :
    (quadrantAngleMap p).2 = harmonicAngle ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) Complex.I := by rfl

/-- Explicit inverse of `quadrantAngleMap` from `lowerAngleTriangle` onto `openFirstQuadrant`. -/
def quadrantAngleInv (q : ℝ × ℝ) : ℝ × ℝ :=
  let θ₁ := (q.1 + q.2 - 2 * Real.pi) / 2
  let θ₂ := (2 * Real.pi - q.1 + q.2) / 2
  (2 / (Real.tan θ₂ - Real.tan θ₁), (Real.tan θ₂ + Real.tan θ₁) / (Real.tan θ₂ - Real.tan θ₁))

theorem quadrantAngleInv_def (q : ℝ × ℝ) :
    quadrantAngleInv q =
      (2 / (Real.tan ((2 * Real.pi - q.1 + q.2) / 2) -
          Real.tan ((q.1 + q.2 - 2 * Real.pi) / 2)),
        (Real.tan ((2 * Real.pi - q.1 + q.2) / 2) +
          Real.tan ((q.1 + q.2 - 2 * Real.pi) / 2)) /
          (Real.tan ((2 * Real.pi - q.1 + q.2) / 2) -
            Real.tan ((q.1 + q.2 - 2 * Real.pi) / 2))) := by rfl

private lemma arg_re_add_im_eq_arctan {u w : ℝ} (hu : 0 < u) :
    Complex.arg ((u : ℂ) + (w : ℂ) * Complex.I) = Real.arctan (w / u) := by
  set z : ℂ := (u : ℂ) + (w : ℂ) * Complex.I
  have habs : |Complex.arg z| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by simpa [z] using hu))
  rw [show w / u = z.im / z.re by simp [z], ← Complex.tan_arg z]
  exact (Real.arctan_tan (abs_lt.mp habs).1 (abs_lt.mp habs).2).symm

private lemma arg_div_eq_sub_of_mem_Ioc {z₁ z₂ : ℂ} (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0)
    (hmem : Complex.arg z₁ - Complex.arg z₂ ∈ Ioc (-Real.pi) Real.pi) :
    Complex.arg (z₁ / z₂) = Complex.arg z₁ - Complex.arg z₂ := by
  set θ : ℝ := Complex.arg z₁ - Complex.arg z₂
  have hdiv : z₁ / z₂ = ((‖z₁‖ / ‖z₂‖ : ℝ) : ℂ) *
      (Complex.cos θ + Complex.sin θ * Complex.I) := by
    rw [← Complex.exp_mul_I, Complex.ofReal_div,
      show (θ : ℂ) * Complex.I = Complex.arg z₁ * Complex.I - Complex.arg z₂ * Complex.I by
        simp [θ, sub_mul],
      Complex.exp_sub, div_mul_div_comm, Complex.norm_mul_exp_arg_mul_I,
      Complex.norm_mul_exp_arg_mul_I]
  rw [hdiv, Complex.arg_mul_cos_add_sin_mul_I
    (div_pos (norm_pos_iff.mpr hz₁) (norm_pos_iff.mpr hz₂)) hmem]

/-- Coordinate formula for `harmonicAngle Complex.I (u + v * I)` when `0 < u`. -/
theorem harmonicAngle_I_right_of_re_pos {u : ℝ} (hu : 0 < u) (v : ℝ) :
    harmonicAngle Complex.I ((u : ℂ) + (v : ℂ) * Complex.I) =
      2 * Real.pi + Complex.arg ((u : ℂ) + (v - 1 : ℝ) * Complex.I) -
        Complex.arg ((u : ℂ) + (v + 1 : ℝ) * Complex.I) := by
  set z₁ : ℂ := (u : ℂ) + (v - 1 : ℝ) * Complex.I
  set z₂ : ℂ := (u : ℂ) + (v + 1 : ℝ) * Complex.I
  have hz₁ : z₁ ≠ 0 := fun h ↦ hu.ne' (by simpa [z₁] using congrArg Complex.re h)
  have hz₂ : z₂ ≠ 0 := fun h ↦ hu.ne' (by simpa [z₂] using congrArg Complex.re h)
  have hθ₁ : Complex.arg z₁ = Real.arctan ((v - 1) / u) := arg_re_add_im_eq_arctan hu
  have hθ₂ : Complex.arg z₂ = Real.arctan ((v + 1) / u) := arg_re_add_im_eq_arctan hu
  have hlt : Complex.arg z₁ < Complex.arg z₂ := by
    rw [hθ₁, hθ₂, Real.arctan_lt_arctan_iff]
    exact div_lt_div_of_pos_right (by linarith) hu
  have hdiff_gt : -Real.pi < Complex.arg z₁ - Complex.arg z₂ := by
    rw [hθ₁, hθ₂]
    linarith [(Real.arctan_mem_Ioo ((v - 1) / u)).1, (Real.arctan_mem_Ioo ((v + 1) / u)).2]
  have hratio : ((u : ℂ) + (v : ℂ) * Complex.I - Complex.I) /
      ((u : ℂ) + (v : ℂ) * Complex.I - starRingEnd ℂ Complex.I) = z₁ / z₂ := by
    congr 1 <;> simp [z₁, z₂] <;> ring
  have harg := arg_div_eq_sub_of_mem_Ioc hz₁ hz₂ ⟨hdiff_gt, by linarith⟩
  rw [harmonicAngle_def, hratio, argPos_eq_arg_add_two_pi_of_nonpos (by linarith), harg]
  ring

/-- Coordinate formula for `harmonicAngle (u + v * I) Complex.I` on the open first quadrant. -/
theorem harmonicAngle_I_left_of_quadrant {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    harmonicAngle ((u : ℂ) + (v : ℂ) * Complex.I) Complex.I =
      Complex.arg ((u : ℂ) + (v - 1 : ℝ) * Complex.I) +
        Complex.arg ((u : ℂ) + (v + 1 : ℝ) * Complex.I) := by
  set z₁ : ℂ := (u : ℂ) + (v - 1 : ℝ) * Complex.I
  set z₂ : ℂ := (u : ℂ) + (v + 1 : ℝ) * Complex.I
  have hz₁ : z₁ ≠ 0 := fun h ↦ hu.ne' (by simpa [z₁] using congrArg Complex.re h)
  have hcz₂ : starRingEnd ℂ z₂ ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr
    (fun h ↦ hu.ne' (by simpa [z₂] using congrArg Complex.re h))
  have hθ₁ : Complex.arg z₁ = Real.arctan ((v - 1) / u) := arg_re_add_im_eq_arctan hu
  have hθ₂ : Complex.arg z₂ = Real.arctan ((v + 1) / u) := arg_re_add_im_eq_arctan hu
  have hcarg : Complex.arg (starRingEnd ℂ z₂) = -Complex.arg z₂ := by
    rw [Complex.arg_conj, ite_eq_right_iff.mpr]
    intro hpi; linarith [hθ₂, (Real.arctan_mem_Ioo ((v + 1) / u)).2, Real.pi_pos]
  have hsum_pos : 0 < Complex.arg z₁ + Complex.arg z₂ := by
    have ha := Real.arctan_lt_arctan_iff.mpr
      (div_lt_div_of_pos_right (a := -(v + 1)) (b := v - 1) (by linarith) hu)
    rw [neg_div, Real.arctan_neg] at ha; linarith [hθ₁, hθ₂, ha]
  have hsum_lt : Complex.arg z₁ + Complex.arg z₂ < Real.pi := by
    rw [hθ₁, hθ₂]
    linarith [(Real.arctan_mem_Ioo ((v - 1) / u)).2, (Real.arctan_mem_Ioo ((v + 1) / u)).2]
  have hratio : (Complex.I - ((u : ℂ) + (v : ℂ) * Complex.I)) /
      (Complex.I - starRingEnd ℂ ((u : ℂ) + (v : ℂ) * Complex.I)) =
      z₁ / starRingEnd ℂ z₂ := by
    rw [show Complex.I - ((u : ℂ) + (v : ℂ) * Complex.I) = -z₁ by simp [z₁]; ring,
      show Complex.I - starRingEnd ℂ ((u : ℂ) + (v : ℂ) * Complex.I) = -starRingEnd ℂ z₂ by
        simp [z₂, map_add, map_mul]; ring,
      neg_div_neg_eq]
  have harg : Complex.arg (z₁ / starRingEnd ℂ z₂) = Complex.arg z₁ + Complex.arg z₂ := by
    rw [arg_div_eq_sub_of_mem_Ioc hz₁ hcz₂
      ⟨by rw [hcarg]; linarith [Real.pi_pos], by rw [hcarg]; linarith⟩, hcarg, sub_neg_eq_add]
  rw [harmonicAngle_def, hratio, argPos_eq_arg_of_pos (by linarith), harg]

/-- `quadrantAngleMap` maps `openFirstQuadrant` bijectively onto `lowerAngleTriangle`. -/
theorem bijOn_quadrantAngleMap :
    BijOn quadrantAngleMap openFirstQuadrant lowerAngleTriangle := by
  refine ⟨fun p ⟨hu, hv⟩ ↦ ?_, ?_, ?_⟩
  · have hθ₁ := arg_re_add_im_eq_arctan (w := p.2 - 1) hu
    have hθ₂ := arg_re_add_im_eq_arctan (w := p.2 + 1) hu
    have hθ₂_pos : 0 < Real.arctan ((p.2 + 1) / p.1) :=
      Real.arctan_pos.mpr (div_pos (by linarith) hu)
    have hθ₂_lt : Real.arctan ((p.2 + 1) / p.1) < Real.pi / 2 := Real.arctan_lt_pi_div_two _
    have hθ₁_lt_θ₂ : Real.arctan ((p.2 - 1) / p.1) < Real.arctan ((p.2 + 1) / p.1) :=
      Real.arctan_lt_arctan_iff.mpr (div_lt_div_of_pos_right (by linarith) hu)
    have hneg_lt : -Real.arctan ((p.2 + 1) / p.1) < Real.arctan ((p.2 - 1) / p.1) := by
      have ha := Real.arctan_lt_arctan_iff.mpr
        (div_lt_div_of_pos_right (a := -(p.2 + 1)) (b := p.2 - 1) (by linarith) hu)
      rwa [neg_div, Real.arctan_neg] at ha
    rw [mem_lowerAngleTriangle, quadrantAngleMap_fst, quadrantAngleMap_snd,
      harmonicAngle_I_right_of_re_pos hu p.2, harmonicAngle_I_left_of_quadrant hu hv, hθ₁, hθ₂]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · refine (show LeftInvOn quadrantAngleInv quadrantAngleMap openFirstQuadrant from
      fun p ⟨hu, hv⟩ ↦ ?_).injOn
    have hθ₁ := arg_re_add_im_eq_arctan (w := p.2 - 1) hu
    have hθ₂ := arg_re_add_im_eq_arctan (w := p.2 + 1) hu
    rw [quadrantAngleInv_def, quadrantAngleMap_fst, quadrantAngleMap_snd,
      harmonicAngle_I_right_of_re_pos hu p.2, harmonicAngle_I_left_of_quadrant hu hv, hθ₁, hθ₂,
      show (2 * Real.pi - (2 * Real.pi + Real.arctan ((p.2 - 1) / p.1) -
        Real.arctan ((p.2 + 1) / p.1)) + (Real.arctan ((p.2 - 1) / p.1) +
        Real.arctan ((p.2 + 1) / p.1))) / 2 = Real.arctan ((p.2 + 1) / p.1) by ring,
      show (2 * Real.pi + Real.arctan ((p.2 - 1) / p.1) - Real.arctan ((p.2 + 1) / p.1) +
        (Real.arctan ((p.2 - 1) / p.1) + Real.arctan ((p.2 + 1) / p.1)) - 2 * Real.pi) / 2 =
        Real.arctan ((p.2 - 1) / p.1) by ring,
      Real.tan_arctan, Real.tan_arctan]
    ext <;> dsimp <;> field_simp [hu.ne'] <;> ring
  · intro q ⟨hq1, hq2, hq3, hq4⟩
    set θ₁ : ℝ := (q.1 + q.2 - 2 * Real.pi) / 2
    set θ₂ : ℝ := (2 * Real.pi - q.1 + q.2) / 2
    have hθ₁_gt : -(Real.pi / 2) < θ₁ := by simp only [θ₁]; linarith
    have hθ₂_lt : θ₂ < Real.pi / 2 := by simp only [θ₂]; linarith
    have hθ₁_lt_θ₂ : θ₁ < θ₂ := by simp only [θ₁, θ₂]; linarith
    have hneg_lt : -θ₂ < θ₁ := by simp only [θ₁, θ₂]; linarith
    have ht_lt : Real.tan θ₁ < Real.tan θ₂ :=
      Real.tanOrderIso.strictMono (a := ⟨θ₁, hθ₁_gt, by linarith⟩)
        (b := ⟨θ₂, by linarith, hθ₂_lt⟩) hθ₁_lt_θ₂
    have ht_sum : 0 < Real.tan θ₂ + Real.tan θ₁ := by
      have hnt : Real.tan (-θ₂) < Real.tan θ₁ :=
        Real.tanOrderIso.strictMono (a := ⟨-θ₂, by linarith, by linarith⟩)
          (b := ⟨θ₁, hθ₁_gt, by linarith⟩) hneg_lt
      rw [Real.tan_neg] at hnt; linarith
    have hd_pos : 0 < Real.tan θ₂ - Real.tan θ₁ := sub_pos.mpr ht_lt
    have hp_mem : quadrantAngleInv q ∈ openFirstQuadrant :=
      ⟨div_pos two_pos hd_pos, div_pos ht_sum hd_pos⟩
    refine ⟨quadrantAngleInv q, hp_mem, ?_⟩
    obtain ⟨hu, hv⟩ := hp_mem
    have hu_eq : (quadrantAngleInv q).1 = 2 / (Real.tan θ₂ - Real.tan θ₁) := by
      rw [quadrantAngleInv_def]
    have hv_eq : (quadrantAngleInv q).2 =
        (Real.tan θ₂ + Real.tan θ₁) / (Real.tan θ₂ - Real.tan θ₁) := by
      rw [quadrantAngleInv_def]
    have hdiv1 : ((quadrantAngleInv q).2 - 1) / (quadrantAngleInv q).1 = Real.tan θ₁ := by
      rw [hu_eq, hv_eq]; field_simp [hd_pos.ne']; ring
    have hdiv2 : ((quadrantAngleInv q).2 + 1) / (quadrantAngleInv q).1 = Real.tan θ₂ := by
      rw [hu_eq, hv_eq]; field_simp [hd_pos.ne']; ring
    ext
    · rw [quadrantAngleMap_fst, harmonicAngle_I_right_of_re_pos hu (quadrantAngleInv q).2,
        arg_re_add_im_eq_arctan hu, arg_re_add_im_eq_arctan hu, hdiv1, hdiv2,
        Real.arctan_tan hθ₁_gt (by linarith), Real.arctan_tan (by linarith) hθ₂_lt]
      simp only [θ₁, θ₂]; ring
    · rw [quadrantAngleMap_snd, harmonicAngle_I_left_of_quadrant hu hv,
        arg_re_add_im_eq_arctan hu, arg_re_add_im_eq_arctan hu, hdiv1, hdiv2,
        Real.arctan_tan hθ₁_gt (by linarith), Real.arctan_tan (by linarith) hθ₂_lt]
      simp only [θ₁, θ₂]; ring

/-- `quadrantAngleMap` is injective on `openFirstQuadrant`. -/
theorem injOn_quadrantAngleMap : InjOn quadrantAngleMap openFirstQuadrant :=
  bijOn_quadrantAngleMap.injOn

/-- The image of `openFirstQuadrant` under `quadrantAngleMap` is `lowerAngleTriangle`. -/
theorem image_quadrantAngleMap : quadrantAngleMap '' openFirstQuadrant = lowerAngleTriangle :=
  bijOn_quadrantAngleMap.image_eq

/-- `quadrantAngleMap` is Fréchet differentiable at every point of `openFirstQuadrant`. -/
theorem differentiableAt_quadrantAngleMap {p : ℝ × ℝ} (hp : p ∈ openFirstQuadrant) :
    DifferentiableAt ℝ quadrantAngleMap p := by
  have hev : quadrantAngleMap =ᶠ[𝓝 p] fun x : ℝ × ℝ ↦
      (2 * Real.pi + Real.arctan ((x.2 - 1) * x.1⁻¹) - Real.arctan ((x.2 + 1) * x.1⁻¹),
        Real.arctan ((x.2 - 1) * x.1⁻¹) + Real.arctan ((x.2 + 1) * x.1⁻¹)) := by
    filter_upwards [(isOpen_Ioi.prod isOpen_Ioi).mem_nhds
      (by rwa [← openFirstQuadrant_eq_prod])] with x hx
    rw [← openFirstQuadrant_eq_prod] at hx
    obtain ⟨hx1, hx2⟩ := hx
    ext
    · rw [quadrantAngleMap_fst, harmonicAngle_I_right_of_re_pos hx1 x.2,
        arg_re_add_im_eq_arctan hx1, arg_re_add_im_eq_arctan hx1, div_eq_mul_inv, div_eq_mul_inv]
    · rw [quadrantAngleMap_snd, harmonicAngle_I_left_of_quadrant hx1 hx2,
        arg_re_add_im_eq_arctan hx1, arg_re_add_im_eq_arctan hx1, div_eq_mul_inv, div_eq_mul_inv]
  refine hev.differentiableAt_iff.mpr ?_
  have hinv : DifferentiableAt ℝ (fun x : ℝ × ℝ ↦ x.1⁻¹) p :=
    (differentiableAt_inv_iff.mpr hp.1.ne').comp p differentiableAt_fst
  have hd1 : DifferentiableAt ℝ (fun x : ℝ × ℝ ↦ Real.arctan ((x.2 - 1) * x.1⁻¹)) p :=
    ((differentiableAt_snd.sub (differentiableAt_const (1 : ℝ))).mul hinv).arctan
  have hd2 : DifferentiableAt ℝ (fun x : ℝ × ℝ ↦ Real.arctan ((x.2 + 1) * x.1⁻¹)) p :=
    ((differentiableAt_snd.add (differentiableAt_const (1 : ℝ))).mul hinv).arctan
  exact (((differentiableAt_const (2 * Real.pi)).add hd1).sub hd2).prodMk (hd1.add hd2)

private def finTwoProdEquiv : (Fin 2 → ℝ) ≃ₗ[ℝ] ℝ × ℝ where
  toFun v := (v 0, v 1)
  invFun p i := if i = 0 then p.1 else p.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv v := by ext i; fin_cases i <;> simp
  right_inv p := by ext <;> simp

private lemma det_clm_prod (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) :
    L.det = (L (1, 0)).1 * (L (0, 1)).2 - (L (0, 1)).1 * (L (1, 0)).2 := by
  set M : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    (finTwoProdEquiv.symm : (ℝ × ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) ∘ₗ
      L.toLinearMap ∘ₗ (finTwoProdEquiv : (Fin 2 → ℝ) →ₗ[ℝ] (ℝ × ℝ))
  have hconj : LinearMap.det M = LinearMap.det L.toLinearMap :=
    LinearMap.det_conj L.toLinearMap finTwoProdEquiv.symm
  change LinearMap.det L.toLinearMap = _
  rw [← hconj, ← LinearMap.det_toMatrix' M, Matrix.det_fin_two]
  simp only [M, LinearMap.toMatrix'_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    finTwoProdEquiv, LinearMap.coe_mk, AddHom.coe_mk, Fin.isValue]
  have e0 : (Pi.single (M := fun _ : Fin 2 ↦ ℝ) 0 1 0,
      Pi.single (M := fun _ : Fin 2 ↦ ℝ) 0 1 1) = ((1 : ℝ), (0 : ℝ)) := by simp
  have e1 : (Pi.single (M := fun _ : Fin 2 ↦ ℝ) 1 1 0,
      Pi.single (M := fun _ : Fin 2 ↦ ℝ) 1 1 1) = ((0 : ℝ), (1 : ℝ)) := by simp
  rw [e0, e1]; simp

/-- On `openFirstQuadrant`, the absolute Jacobian determinant of `quadrantAngleMap` equals
`wheelDensity Complex.I (p.1 + p.2 * Complex.I)`. -/
theorem abs_det_fderiv_quadrantAngleMap {p : ℝ × ℝ} (hp : p ∈ openFirstQuadrant) :
    |(fderiv ℝ quadrantAngleMap p).det| =
      wheelDensity Complex.I ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) := by
  obtain ⟨hu, hv⟩ := hp
  set y : ℂ := (p.1 : ℂ) + (p.2 : ℂ) * Complex.I
  have hf := (differentiableAt_quadrantAngleMap ⟨hu, hv⟩).hasFDerivAt
  have hcutR := harmonicRatio_off_cut (a := Complex.I) (b := y) (by simp)
    (by simpa [y] using hv.le) (Or.inl (by simpa [y] using hu.ne))
  have hcutL := harmonicRatio_off_cut (a := y) (b := Complex.I) (by simpa [y] using hv)
    (by simp) (Or.inl (by simpa [y] using hu.ne'))
  have hlin1 : HasDerivAt (fun t : ℝ ↦ (t, p.2)) (1, 0) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  have hlin2 : HasDerivAt (fun t : ℝ ↦ (p.1, t)) (0, 1) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  have h11 : ((fderiv ℝ quadrantAngleMap p) (1, 0)).1 = dHarmonicAngleRightRe Complex.I y :=
    (by simpa [Function.comp_def, Prod.mk.eta] using (hf.fst).comp_hasDerivAt p.1 hlin1 :
      HasDerivAt (fun t : ℝ ↦ (quadrantAngleMap (t, p.2)).1) _ p.1).unique
      (hasDerivAt_harmonicAngle_right_re hcutR)
  have h12 : ((fderiv ℝ quadrantAngleMap p) (1, 0)).2 = dHarmonicAngleLeftRe y Complex.I :=
    (by simpa [Function.comp_def, Prod.mk.eta] using (hf.snd).comp_hasDerivAt p.1 hlin1 :
      HasDerivAt (fun t : ℝ ↦ (quadrantAngleMap (t, p.2)).2) _ p.1).unique
      (hasDerivAt_harmonicAngle_left_re hcutL)
  have h21 : ((fderiv ℝ quadrantAngleMap p) (0, 1)).1 = dHarmonicAngleRightIm Complex.I y :=
    (by simpa [Function.comp_def, Prod.mk.eta] using (hf.fst).comp_hasDerivAt p.2 hlin2 :
      HasDerivAt (fun t : ℝ ↦ (quadrantAngleMap (p.1, t)).1) _ p.2).unique
      (hasDerivAt_harmonicAngle_right_im hcutR)
  have h22 : ((fderiv ℝ quadrantAngleMap p) (0, 1)).2 = dHarmonicAngleLeftIm y Complex.I :=
    (by simpa [Function.comp_def, Prod.mk.eta] using (hf.snd).comp_hasDerivAt p.2 hlin2 :
      HasDerivAt (fun t : ℝ ↦ (quadrantAngleMap (p.1, t)).2) _ p.2).unique
      (hasDerivAt_harmonicAngle_left_im hcutL)
  have hy₁ : y ≠ Complex.I := fun h ↦ hu.ne' (by simpa [y] using congrArg Complex.re h)
  have hy₂ : y ≠ -Complex.I := fun h ↦ hu.ne' (by simpa [y] using congrArg Complex.re h)
  have hw_pos : 0 < wheelDensity Complex.I y := by
    rw [wheelDensity_I hy₁ hy₂]
    exact div_pos (by simpa [y] using mul_pos (by norm_num : (0 : ℝ) < 4) hu)
      (mul_pos (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hy₁)) 2)
        (pow_pos (norm_pos_iff.mpr fun h ↦ hy₂ (eq_neg_of_add_eq_zero_left h)) 2))
  rw [det_clm_prod, h11, h12, h21, h22, ← wheelDensity_def, abs_of_pos hw_pos]

/-! ### Reflection Identities and Quadrant Wheel Integrals at `Complex.I` -/

/-- Reflection of `harmonicAngle Complex.I y` under `y ↦ -conj y` off the imaginary axis. -/
theorem harmonicAngle_I_neg_conj {y : ℂ} (hy_re : y.re ≠ 0) :
    harmonicAngle Complex.I (-starRingEnd ℂ y) = 2 * Real.pi - harmonicAngle Complex.I y := by
  set w : ℂ := (y - Complex.I) / (y - starRingEnd ℂ Complex.I)
  have hden : 0 < Complex.normSq (y - starRingEnd ℂ Complex.I) := Complex.normSq_pos.mpr fun h0 ↦
    hy_re (by simpa [sub_eq_zero] using congrArg Complex.re h0)
  have hw_im : w.im ≠ 0 := by
    rw [show w.im = (-2 * y.re) / Complex.normSq (y - starRingEnd ℂ Complex.I) by
      simp only [w, Complex.div_im, Complex.sub_re, Complex.sub_im, Complex.conj_re,
        Complex.conj_im, Complex.I_re, Complex.I_im]; ring]
    exact div_ne_zero (mul_ne_zero (by norm_num) hy_re) hden.ne'
  have hratio : (-starRingEnd ℂ y - Complex.I) / (-starRingEnd ℂ y - starRingEnd ℂ Complex.I) =
      starRingEnd ℂ w := by
    simp only [w, map_div₀, map_sub, Complex.conj_I, map_neg]
    rw [← neg_div_neg_eq]; congr 1 <;> ring
  rw [harmonicAngle_def, harmonicAngle_def, hratio, argPos_conj hw_im]

/-- Reflection of `harmonicAngle y Complex.I` under `y ↦ -conj y` on `ℍ` off the imaginary axis. -/
theorem harmonicAngle_neg_conj_I {y : ℂ} (hy_im : 0 < y.im) (hy_re : y.re ≠ 0) :
    harmonicAngle (-starRingEnd ℂ y) Complex.I = 2 * Real.pi - harmonicAngle y Complex.I := by
  set w : ℂ := (Complex.I - y) / (Complex.I - starRingEnd ℂ y)
  have hden : 0 < Complex.normSq (Complex.I - starRingEnd ℂ y) := Complex.normSq_pos.mpr fun h0 ↦
    (by linarith : (0 : ℝ) < 1 + y.im).ne' (by simpa [sub_eq_zero] using congrArg Complex.im h0)
  have hw_im : w.im ≠ 0 := by
    rw [show w.im = (2 * y.im * y.re) / Complex.normSq (Complex.I - starRingEnd ℂ y) by
      simp only [w, Complex.div_im, Complex.sub_re, Complex.sub_im, Complex.conj_re,
        Complex.conj_im, Complex.I_re, Complex.I_im]; ring]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hy_im.ne') hy_re) hden.ne'
  have hratio : (Complex.I - -starRingEnd ℂ y) / (Complex.I - starRingEnd ℂ (-starRingEnd ℂ y)) =
      starRingEnd ℂ w := by
    simp only [w, map_div₀, map_sub, map_neg, Complex.conj_I, RingHomCompTriple.comp_apply,
      RingHom.id_apply]
    rw [← neg_div_neg_eq]; congr 1 <;> ring
  rw [harmonicAngle_def, harmonicAngle_def, hratio, argPos_conj hw_im]

/-- Reflection of `wheelDensity Complex.I y` under `y ↦ -conj y` away from `±I`. -/
theorem wheelDensity_I_neg_conj {y : ℂ} (hy₁ : y ≠ Complex.I) (hy₂ : y ≠ -Complex.I) :
    wheelDensity Complex.I (-starRingEnd ℂ y) = -wheelDensity Complex.I y := by
  have hc₁ : -starRingEnd ℂ y ≠ Complex.I := fun h ↦ hy₁ <| by
    simpa [map_neg] using congrArg (fun z ↦ -starRingEnd ℂ z) h
  have hc₂ : -starRingEnd ℂ y ≠ -Complex.I := fun h ↦ hy₂ <| by
    simpa [map_neg] using congrArg (fun z ↦ -starRingEnd ℂ z) h
  have hn₁ : ‖-starRingEnd ℂ y - Complex.I‖ = ‖y - Complex.I‖ := by
    rw [show -starRingEnd ℂ y - Complex.I = -starRingEnd ℂ (y - Complex.I) by
      simp [map_sub]; ring, norm_neg, Complex.norm_conj]
  have hn₂ : ‖-starRingEnd ℂ y + Complex.I‖ = ‖y + Complex.I‖ := by
    rw [show -starRingEnd ℂ y + Complex.I = -starRingEnd ℂ (y + Complex.I) by
      simp [map_add]; ring, norm_neg, Complex.norm_conj]
  rw [wheelDensity_I hc₁ hc₂, wheelDensity_I hy₁ hy₂, hn₁, hn₂]
  simp only [Complex.neg_re, Complex.conj_re]; ring

private def wheelPolyIntegral (m n : ℕ) : ℝ :=
  ∫ t in (0 : ℝ)..1, (m : ℝ) * (t + 1) ^ (m - 1) * t ^ n

private lemma poly_binom_integral (c : ℝ) (a d : ℕ) :
    (∫ t in (0 : ℝ)..1, c * (t + 1) ^ a * t ^ d) =
      ∑ k ∈ Finset.range (a + 1), (a.choose k : ℝ) * c / ((a : ℝ) + d + 1 - k) := by
  have hexp : ∀ t : ℝ, c * (t + 1) ^ a * t ^ d =
      ∑ k ∈ Finset.range (a + 1), (a.choose k : ℝ) * c * t ^ (a - k + d) := fun t ↦ by
    rw [add_comm t 1, add_pow, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [one_pow, one_mul, pow_add]; ring
  simp_rw [hexp]
  rw [intervalIntegral.integral_finsetSum fun k _ ↦
    ((continuous_pow _).const_mul _).intervalIntegrable 0 1]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  rw [intervalIntegral.integral_const_mul, integral_pow, one_pow,
    zero_pow (Nat.succ_ne_zero _), sub_zero, mul_one_div]
  congr 1; rw [Nat.cast_add, Nat.cast_sub (by omega)]; ring

private lemma wheelPolyIntegral_eq_sum (m n : ℕ) :
    wheelPolyIntegral n m =
      ∑ l ∈ Finset.range n, ((n - 1).choose l : ℝ) * (n : ℝ) / ((m : ℝ) + n - l) := by
  by_cases hn : n = 0
  · subst hn; simp [wheelPolyIntegral]
  · rw [wheelPolyIntegral, poly_binom_integral, show n - 1 + 1 = n by omega]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    congr 1; rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hn), Nat.cast_one]; ring

private lemma wheelPolyIntegral_eq_two_pow_sub_sum (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    wheelPolyIntegral m n =
      (2 : ℝ) ^ m - ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * (n : ℝ) / ((m : ℝ) + n - k) := by
  set f1 : ℝ → ℝ := fun t ↦ (m : ℝ) * (t + 1) ^ (m - 1) * t ^ n
  set f2 : ℝ → ℝ := fun t ↦ (n : ℝ) * (t + 1) ^ m * t ^ (n - 1)
  have hftc : (∫ t in (0 : ℝ)..1, (f1 t + f2 t)) = (2 : ℝ) ^ m := by
    have hd : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ (s + 1) ^ m * s ^ n) (f1 t + f2 t) t := fun t _ ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ (s + 1) ^ m) ((m : ℝ) * (t + 1) ^ (m - 1) * 1) t :=
        ((hasDerivAt_id' t).add_const (1 : ℝ)).pow m
      have h2 : HasDerivAt (fun s : ℝ ↦ s ^ n) ((n : ℝ) * t ^ (n - 1) * 1) t :=
        (hasDerivAt_id' t).pow n
      exact (h1.mul h2).congr_deriv (by simp only [f1, f2]; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun t ↦ f1 t + f2 t).intervalIntegrable 0 1),
      zero_pow (by omega : n ≠ 0), mul_zero, sub_zero, one_pow, mul_one]
    norm_num
  have hadd := intervalIntegral.integral_add (a := (0 : ℝ)) (b := 1) (μ := volume)
    ((by fun_prop : Continuous f1).intervalIntegrable 0 1)
    ((by fun_prop : Continuous f2).intervalIntegrable 0 1)
  have hf2 : (∫ t in (0 : ℝ)..1, f2 t) =
      ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * (n : ℝ) / ((m : ℝ) + n - k) := by
    rw [poly_binom_integral]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1; rw [Nat.cast_sub hn, Nat.cast_one]; ring
  have hw : wheelPolyIntegral m n = ∫ t in (0 : ℝ)..1, f1 t := rfl
  linarith

private lemma wheelPolyIntegral_sub_one_right {m : ℕ} (hm : 1 ≤ m) :
    wheelPolyIntegral m 1 - wheelPolyIntegral 1 m =
      (2 : ℝ) ^ m * (1 - 2 / ((m : ℝ) + 1)) := by
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  have h1m : wheelPolyIntegral 1 m = 1 / ((m : ℝ) + 1) := by
    simp only [wheelPolyIntegral, Nat.cast_one, Nat.sub_self, pow_zero, mul_one, one_mul,
      integral_pow, one_pow, zero_pow (Nat.succ_ne_zero m), sub_zero]
  have hm_1 : wheelPolyIntegral m 1 =
      (m : ℝ) * (((2 : ℝ) ^ (m + 1) - 1) / ((m : ℝ) + 1)) - ((2 : ℝ) ^ m - 1) := by
    have hsplit : ∀ t : ℝ, (m : ℝ) * (t + 1) ^ (m - 1) * t ^ 1 =
        (m : ℝ) * (t + 1) ^ m - (m : ℝ) * (t + 1) ^ (m - 1) := fun t ↦ by
      have hp : (t + 1) ^ m = (t + 1) ^ (m - 1) * (t + 1) := by
        conv_lhs => rw [show m = m - 1 + 1 by omega, pow_succ]
      rw [pow_one, hp]; ring
    rw [wheelPolyIntegral]
    simp_rw [hsplit]
    rw [intervalIntegral.integral_sub (μ := volume)
      ((by fun_prop : Continuous fun t : ℝ ↦ (m : ℝ) * (t + 1) ^ m).intervalIntegrable 0 1)
      ((by fun_prop : Continuous fun t : ℝ ↦ (m : ℝ) * (t + 1) ^ (m - 1)).intervalIntegrable 0 1)]
    have hi1 : (∫ t in (0 : ℝ)..1, (m : ℝ) * (t + 1) ^ m) =
        (m : ℝ) * (((2 : ℝ) ^ (m + 1) - 1) / ((m : ℝ) + 1)) := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_add_right (fun u : ℝ ↦ u ^ m) 1, zero_add, integral_pow]
      norm_num
    have hi2 : (∫ t in (0 : ℝ)..1, (m : ℝ) * (t + 1) ^ (m - 1)) = (2 : ℝ) ^ m - 1 := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_add_right (fun u : ℝ ↦ u ^ (m - 1)) 1,
        zero_add, integral_pow]
      have hm_ne : (m : ℝ) ≠ 0 := by positivity
      rw [show m - 1 + 1 = m by omega, Nat.cast_sub hm, Nat.cast_one, sub_add_cancel, one_pow]
      norm_num; field_simp
    rw [hi1, hi2]
  rw [hm_1, h1m]; field_simp; rw [pow_succ]; ring

private lemma isAddHaarMeasure_volume_real_prod :
    Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) := by
  let b := (stdOrthonormalBasis ℝ ℝ).toBasis
  have hb : b.addHaar = (volume : Measure ℝ) := OrthonormalBasis.addHaar_eq_volume _
  rw [Measure.volume_eq_prod, ← hb, ← b.prod_addHaar b]
  exact isAddHaarMeasure_basis_addHaar _

private lemma isOpen_lowerAngleTriangle : IsOpen lowerAngleTriangle := by
  rw [lowerAngleTriangle_def]
  exact (isOpen_lt (by fun_prop) continuous_fst).inter <|
    (isOpen_lt continuous_fst (by fun_prop)).inter <|
      (isOpen_lt (by fun_prop) continuous_snd).inter <|
        isOpen_lt continuous_snd (by fun_prop)

private lemma measurableSet_lowerAngleTriangle : MeasurableSet lowerAngleTriangle :=
  isOpen_lowerAngleTriangle.measurableSet

private lemma measurableSet_openFirstQuadrant : MeasurableSet openFirstQuadrant := by
  rw [openFirstQuadrant_eq_prod]; exact measurableSet_Ioi.prod measurableSet_Ioi

private lemma lowerAngleTriangle_subset_box :
    lowerAngleTriangle ⊆ Ioo Real.pi (2 * Real.pi) ×ˢ Ioo (0 : ℝ) Real.pi :=
  fun _ ⟨hq1, hq2, hq3, hq4⟩ ↦ ⟨⟨hq1, hq2⟩, ⟨hq3, by linarith⟩⟩

private lemma integrableOn_lowerAngleTriangle_of_continuous {g : ℝ × ℝ → ℝ} (hg : Continuous g) :
    IntegrableOn g lowerAngleTriangle :=
  (hg.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    fun _ hq ↦ (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
      (lowerAngleTriangle_subset_box hq)

private lemma integral_lowerAngleTriangle_right {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (∫ q in lowerAngleTriangle, (m : ℝ) * (n : ℝ) * q.1 ^ (m - 1) * q.2 ^ (n - 1)) =
      wheelPolyIntegral m n * Real.pi ^ (m + n) := by
  set g : ℝ × ℝ → ℝ := fun q ↦ (m : ℝ) * (n : ℝ) * q.1 ^ (m - 1) * q.2 ^ (n - 1)
  have hbox_int : IntegrableOn (lowerAngleTriangle.indicator g)
      (Ioo Real.pi (2 * Real.pi) ×ˢ Ioo (0 : ℝ) Real.pi) :=
    (((by fun_prop : Continuous g).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)).indicator
      measurableSet_lowerAngleTriangle
  rw [show (∫ q in lowerAngleTriangle, g q) =
      ∫ q in Ioo Real.pi (2 * Real.pi) ×ˢ Ioo (0 : ℝ) Real.pi, lowerAngleTriangle.indicator g q by
      rw [setIntegral_indicator measurableSet_lowerAngleTriangle,
        inter_eq_right.mpr lowerAngleTriangle_subset_box],
    Measure.volume_eq_prod, setIntegral_prod _ (by rwa [← Measure.volume_eq_prod])]
  have hinner : ∀ α ∈ Ioo Real.pi (2 * Real.pi),
      (∫ β in Ioo (0 : ℝ) Real.pi, lowerAngleTriangle.indicator g (α, β)) =
        (m : ℝ) * α ^ (m - 1) * (α - Real.pi) ^ n := fun α ⟨hα1, hα2⟩ ↦ by
    have hind_eq : (fun β ↦ lowerAngleTriangle.indicator g (α, β)) =
        (Ioo (0 : ℝ) (α - Real.pi)).indicator
          (fun β ↦ (m : ℝ) * α ^ (m - 1) * ((n : ℝ) * β ^ (n - 1))) := by
      ext β; simp only [indicator, mem_lowerAngleTriangle, mem_Ioo, hα1, hα2, true_and, g]; ring_nf
    rw [hind_eq, setIntegral_indicator measurableSet_Ioo,
      inter_eq_right.mpr (Ioo_subset_Ioo_right (by linarith)),
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_pow,
      zero_pow (Nat.succ_ne_zero _), sub_zero]
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    rw [show n - 1 + 1 = n by omega, Nat.cast_sub hn, Nat.cast_one, sub_add_cancel]; field_simp
  rw [setIntegral_congr_fun measurableSet_Ioo hinner, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  have hcomp := intervalIntegral.smul_integral_comp_mul_add
    (f := fun α : ℝ ↦ (m : ℝ) * α ^ (m - 1) * (α - Real.pi) ^ n)
    (a := 0) (b := 1) Real.pi Real.pi
  simp only [mul_zero, zero_add, mul_one, ← two_mul, smul_eq_mul] at hcomp
  rw [← hcomp, wheelPolyIntegral, mul_comm _ (Real.pi ^ (m + n)),
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  simp only [show Real.pi * t + Real.pi = Real.pi * (t + 1) by ring, mul_pow]
  rw [show m + n = 1 + (m - 1) + n by omega, pow_add, pow_add, pow_one]; ring

private lemma integral_lowerAngleTriangle_left {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (∫ q in lowerAngleTriangle,
      (m : ℝ) * (n : ℝ) * (2 * Real.pi - q.1) ^ (m - 1) * (2 * Real.pi - q.2) ^ (n - 1)) =
      wheelPolyIntegral n m * Real.pi ^ (m + n) := by
  set g : ℝ × ℝ → ℝ := fun q ↦
    (m : ℝ) * (n : ℝ) * (2 * Real.pi - q.1) ^ (m - 1) * (2 * Real.pi - q.2) ^ (n - 1)
  have hbox_int : Integrable (lowerAngleTriangle.indicator g)
      ((volume.restrict (Ioo Real.pi (2 * Real.pi))).prod
        (volume.restrict (Ioo (0 : ℝ) Real.pi))) := by
    rw [Measure.prod_restrict]
    exact (((by fun_prop : Continuous g).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)).indicator
      measurableSet_lowerAngleTriangle
  have heq_prod : (∫ q in lowerAngleTriangle, g q) =
      ∫ q, lowerAngleTriangle.indicator g q ∂
        ((volume.restrict (Ioo Real.pi (2 * Real.pi))).prod
          (volume.restrict (Ioo (0 : ℝ) Real.pi))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod,
      setIntegral_indicator measurableSet_lowerAngleTriangle,
      inter_eq_right.mpr lowerAngleTriangle_subset_box]
  rw [heq_prod, integral_prod_symm _ hbox_int]
  have hinner : ∀ β ∈ Ioo (0 : ℝ) Real.pi,
      (∫ α in Ioo Real.pi (2 * Real.pi), lowerAngleTriangle.indicator g (α, β)) =
        (n : ℝ) * (2 * Real.pi - β) ^ (n - 1) * (Real.pi - β) ^ m := fun β ⟨hβ1, hβ2⟩ ↦ by
    have hind_eq : (fun α ↦ lowerAngleTriangle.indicator g (α, β)) =
        (Ioo (β + Real.pi) (2 * Real.pi)).indicator
          (fun α ↦ (n : ℝ) * (2 * Real.pi - β) ^ (n - 1) *
            ((m : ℝ) * (2 * Real.pi - α) ^ (m - 1))) := by
      ext α
      by_cases hmem : α ∈ Ioo (β + Real.pi) (2 * Real.pi)
      · have ht : (α, β) ∈ lowerAngleTriangle :=
          ⟨by linarith [hmem.1], hmem.2, hβ1, by linarith [hmem.1]⟩
        rw [indicator_of_mem ht, indicator_of_mem hmem]
        dsimp only [g]; ring
      · have ht : (α, β) ∉ lowerAngleTriangle := fun ⟨_, ha2, _, ha4⟩ ↦ hmem ⟨by linarith, ha2⟩
        simp [indicator_of_notMem hmem, indicator_of_notMem ht]
    rw [hind_eq, setIntegral_indicator measurableSet_Ioo,
      inter_eq_right.mpr (Ioo_subset_Ioo_left (by linarith)),
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_const_mul]
    have hd : ∀ α ∈ uIcc (β + Real.pi) (2 * Real.pi),
        HasDerivAt (fun s : ℝ ↦ -((2 * Real.pi - s) ^ m))
          ((m : ℝ) * (2 * Real.pi - α) ^ (m - 1)) α := fun α _ ↦ by
      have hp : HasDerivAt (fun s : ℝ ↦ (2 * Real.pi - s) ^ m)
          ((m : ℝ) * (2 * Real.pi - α) ^ (m - 1) * (-1)) α :=
        ((hasDerivAt_id' α).const_sub (2 * Real.pi)).pow m
      exact hp.neg.congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
      sub_self, zero_pow (by omega : m ≠ 0), neg_zero, zero_sub, neg_neg,
      show 2 * Real.pi - (β + Real.pi) = Real.pi - β by ring]
  rw [setIntegral_congr_fun measurableSet_Ioo hinner, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le Real.pi_pos.le]
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun u : ℝ ↦ (n : ℝ) * (u + Real.pi) ^ (n - 1) * u ^ m) Real.pi (a := 0) (b := Real.pi)
  simp only [sub_self, sub_zero] at hsub
  rw [show (∫ β in (0 : ℝ)..Real.pi, (n : ℝ) * (2 * Real.pi - β) ^ (n - 1) * (Real.pi - β) ^ m) =
      ∫ u in (0 : ℝ)..Real.pi, (n : ℝ) * (u + Real.pi) ^ (n - 1) * u ^ m by
    rw [← hsub]; exact intervalIntegral.integral_congr fun β _ ↦ by
      rw [show Real.pi - β + Real.pi = 2 * Real.pi - β by ring]]
  have hcomp := intervalIntegral.smul_integral_comp_mul_left
    (f := fun u : ℝ ↦ (n : ℝ) * (u + Real.pi) ^ (n - 1) * u ^ m) (a := 0) (b := 1) Real.pi
  simp only [mul_zero, mul_one, smul_eq_mul] at hcomp
  rw [← hcomp, wheelPolyIntegral, mul_comm _ (Real.pi ^ (m + n)),
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  simp only [show Real.pi * t + Real.pi = Real.pi * (t + 1) by ring, mul_pow]
  rw [show m + n = 1 + (n - 1) + m by omega, pow_add, pow_add, pow_one]; ring

private lemma integrableOn_image_of_measurePreserving {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
    {e : α → β} (he_mp : MeasurePreserving e μ ν) (he_emb : MeasurableEmbedding e)
    {s : Set α} {f : β → ℝ} :
    IntegrableOn f (e '' s) ν ↔ IntegrableOn (fun x ↦ f (e x)) s μ := by
  have hrest := he_mp.restrict_preimage_emb he_emb (e '' s)
  rw [preimage_image_eq s he_emb.injective] at hrest
  exact (hrest.integrable_comp_emb he_emb).symm

private lemma symm_realProd_eq_add_mul_I (p : ℝ × ℝ) :
    Complex.measurableEquivRealProd.symm p = (p.1 : ℂ) + (p.2 : ℂ) * Complex.I := by
  apply Complex.ext <;> simp

private lemma image_symm_openFirstQuadrant :
    Complex.measurableEquivRealProd.symm '' openFirstQuadrant =
      {y ∈ UpperHalfPlane.upperHalfPlaneSet | 0 < y.re} := by
  ext y; constructor
  · rintro ⟨p, ⟨hp1, hp2⟩, rfl⟩
    exact ⟨by simpa [UpperHalfPlane.upperHalfPlaneSet] using hp2, by simpa using hp1⟩
  · rintro ⟨hy_im, hy_re⟩
    exact ⟨(y.re, y.im), ⟨hy_re, hy_im⟩, by apply Complex.ext <;> simp⟩

private lemma eqOn_quadrant_re_pos (m n : ℕ) :
    EqOn
      (fun p : ℝ × ℝ ↦
        |(fderiv ℝ quadrantAngleMap p).det| •
          ((m : ℝ) * (n : ℝ) * (quadrantAngleMap p).1 ^ (m - 1) *
            (quadrantAngleMap p).2 ^ (n - 1)))
      (fun p : ℝ × ℝ ↦ (m : ℝ) * (n : ℝ) *
        harmonicAngle Complex.I (Complex.measurableEquivRealProd.symm p) ^ (m - 1) *
        harmonicAngle (Complex.measurableEquivRealProd.symm p) Complex.I ^ (n - 1) *
        wheelDensity Complex.I (Complex.measurableEquivRealProd.symm p))
      openFirstQuadrant := fun p hp ↦ by
  dsimp only
  rw [symm_realProd_eq_add_mul_I, abs_det_fderiv_quadrantAngleMap hp,
    quadrantAngleMap_fst, quadrantAngleMap_snd, smul_eq_mul]
  ring

/-- Integrability of the two-vertex wheel power density on `{y ∈ ℍ | 0 < y.re}` at `x = I`. -/
theorem integrableOn_wheelPowerDensity_I_re_pos (m n : ℕ) :
    IntegrableOn
      (fun y : ℂ ↦ (m : ℝ) * (n : ℝ) * harmonicAngle Complex.I y ^ (m - 1) *
        harmonicAngle y Complex.I ^ (n - 1) * wheelDensity Complex.I y)
      {y ∈ UpperHalfPlane.upperHalfPlaneSet | 0 < y.re} := by
  have : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) := isAddHaarMeasure_volume_real_prod
  set g : ℝ × ℝ → ℝ := fun q ↦ (m : ℝ) * (n : ℝ) * q.1 ^ (m - 1) * q.2 ^ (n - 1)
  have hg_int : IntegrableOn g (quadrantAngleMap '' openFirstQuadrant) := by
    rw [image_quadrantAngleMap]
    exact integrableOn_lowerAngleTriangle_of_continuous (by fun_prop)
  have hjac := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
    measurableSet_openFirstQuadrant
    (fun p hp ↦ (differentiableAt_quadrantAngleMap hp).hasFDerivAt.hasFDerivWithinAt)
    injOn_quadrantAngleMap g).mp hg_int
  rw [← image_symm_openFirstQuadrant,
    integrableOn_image_of_measurePreserving Complex.volume_preserving_equiv_real_prod.symm
      Complex.measurableEquivRealProd.symm.measurableEmbedding]
  exact hjac.congr_fun (eqOn_quadrant_re_pos m n) measurableSet_openFirstQuadrant

/-- Exact evaluation of the two-vertex wheel integral on `{y ∈ ℍ | 0 < y.re}` at `x = I`. -/
theorem integral_wheelPowerDensity_I_re_pos {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (∫ y in {y ∈ UpperHalfPlane.upperHalfPlaneSet | 0 < y.re},
      (m : ℝ) * (n : ℝ) * harmonicAngle Complex.I y ^ (m - 1) *
        harmonicAngle y Complex.I ^ (n - 1) * wheelDensity Complex.I y) =
      ((2 : ℝ) ^ m - ∑ k ∈ Finset.range (m + 1),
        (m.choose k : ℝ) * (n : ℝ) / ((m : ℝ) + n - k)) * Real.pi ^ (m + n) := by
  have : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) := isAddHaarMeasure_volume_real_prod
  set g : ℝ × ℝ → ℝ := fun q ↦ (m : ℝ) * (n : ℝ) * q.1 ^ (m - 1) * q.2 ^ (n - 1)
  rw [← image_symm_openFirstQuadrant,
    Complex.volume_preserving_equiv_real_prod.symm.setIntegral_image_emb
      Complex.measurableEquivRealProd.symm.measurableEmbedding,
    setIntegral_congr_fun measurableSet_openFirstQuadrant (eqOn_quadrant_re_pos m n).symm,
    ← integral_image_eq_integral_abs_det_fderiv_smul volume measurableSet_openFirstQuadrant
      (fun p hp ↦ (differentiableAt_quadrantAngleMap hp).hasFDerivAt.hasFDerivWithinAt)
      injOn_quadrantAngleMap g,
    image_quadrantAngleMap, integral_lowerAngleTriangle_right hm hn,
    wheelPolyIntegral_eq_two_pow_sub_sum m hn]

private def negConjLIE : ℂ ≃ₗᵢ[ℝ] ℂ where
  toFun z := -starRingEnd ℂ z
  invFun z := -starRingEnd ℂ z
  map_add' z w := by simp [map_add]; ring
  map_smul' r z := by simp [Complex.real_smul, map_mul]
  left_inv z := by simp [map_neg]
  right_inv z := by simp [map_neg]
  norm_map' z := by simp

private def leftQuadrantEquiv : (ℝ × ℝ) ≃ᵐ ℂ :=
  Complex.measurableEquivRealProd.symm.trans negConjLIE.toMeasurableEquiv

private lemma measurePreserving_leftQuadrantEquiv :
    MeasurePreserving leftQuadrantEquiv volume volume :=
  negConjLIE.measurePreserving.comp Complex.volume_preserving_equiv_real_prod.symm

private lemma leftQuadrantEquiv_apply (p : ℝ × ℝ) :
    leftQuadrantEquiv p = -starRingEnd ℂ ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) := by
  apply Complex.ext <;> simp [leftQuadrantEquiv, negConjLIE]

private lemma image_leftQuadrantEquiv_openFirstQuadrant :
    leftQuadrantEquiv '' openFirstQuadrant =
      {y ∈ UpperHalfPlane.upperHalfPlaneSet | y.re < 0} := by
  ext y; constructor
  · rintro ⟨p, ⟨hp1, hp2⟩, rfl⟩
    rw [leftQuadrantEquiv_apply]
    exact ⟨by simpa [UpperHalfPlane.upperHalfPlaneSet] using hp2, by simpa using hp1⟩
  · rintro ⟨hy_im, hy_re⟩
    refine ⟨(-y.re, y.im), ⟨neg_pos.mpr hy_re, hy_im⟩, ?_⟩
    rw [leftQuadrantEquiv_apply]
    apply Complex.ext <;> simp

private lemma eqOn_quadrant_re_neg (m n : ℕ) :
    EqOn
      (fun p : ℝ × ℝ ↦
        |(fderiv ℝ quadrantAngleMap p).det| •
          (-((m : ℝ) * (n : ℝ) * (2 * Real.pi - (quadrantAngleMap p).1) ^ (m - 1) *
            (2 * Real.pi - (quadrantAngleMap p).2) ^ (n - 1))))
      (fun p : ℝ × ℝ ↦ (m : ℝ) * (n : ℝ) *
        harmonicAngle Complex.I (leftQuadrantEquiv p) ^ (m - 1) *
        harmonicAngle (leftQuadrantEquiv p) Complex.I ^ (n - 1) *
        wheelDensity Complex.I (leftQuadrantEquiv p))
      openFirstQuadrant := fun p ⟨hu, hv⟩ ↦ by
  dsimp only
  set y : ℂ := (p.1 : ℂ) + (p.2 : ℂ) * Complex.I
  have hy_re : y.re ≠ 0 := by simpa [y] using hu.ne'
  have hy_im : 0 < y.im := by simpa [y] using hv
  have hy₁ : y ≠ Complex.I := fun h ↦ hy_re (by simpa using congrArg Complex.re h)
  have hy₂ : y ≠ -Complex.I := fun h ↦ hy_re (by simpa using congrArg Complex.re h)
  rw [leftQuadrantEquiv_apply, harmonicAngle_I_neg_conj hy_re,
    harmonicAngle_neg_conj_I hy_im hy_re, wheelDensity_I_neg_conj hy₁ hy₂,
    abs_det_fderiv_quadrantAngleMap ⟨hu, hv⟩, quadrantAngleMap_fst, quadrantAngleMap_snd,
    smul_eq_mul]
  ring

/-- Integrability of the two-vertex wheel power density on `{y ∈ ℍ | y.re < 0}` at `x = I`. -/
theorem integrableOn_wheelPowerDensity_I_re_neg (m n : ℕ) :
    IntegrableOn
      (fun y : ℂ ↦ (m : ℝ) * (n : ℝ) * harmonicAngle Complex.I y ^ (m - 1) *
        harmonicAngle y Complex.I ^ (n - 1) * wheelDensity Complex.I y)
      {y ∈ UpperHalfPlane.upperHalfPlaneSet | y.re < 0} := by
  have : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) := isAddHaarMeasure_volume_real_prod
  set g : ℝ × ℝ → ℝ := fun q ↦
    -((m : ℝ) * (n : ℝ) * (2 * Real.pi - q.1) ^ (m - 1) * (2 * Real.pi - q.2) ^ (n - 1))
  have hg_int : IntegrableOn g (quadrantAngleMap '' openFirstQuadrant) := by
    rw [image_quadrantAngleMap]
    exact integrableOn_lowerAngleTriangle_of_continuous (by fun_prop)
  have hjac := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
    measurableSet_openFirstQuadrant
    (fun p hp ↦ (differentiableAt_quadrantAngleMap hp).hasFDerivAt.hasFDerivWithinAt)
    injOn_quadrantAngleMap g).mp hg_int
  rw [← image_leftQuadrantEquiv_openFirstQuadrant,
    integrableOn_image_of_measurePreserving measurePreserving_leftQuadrantEquiv
      leftQuadrantEquiv.measurableEmbedding]
  exact hjac.congr_fun (eqOn_quadrant_re_neg m n) measurableSet_openFirstQuadrant

/-- Exact evaluation of the two-vertex wheel integral on `{y ∈ ℍ | y.re < 0}` at `x = I`. -/
theorem integral_wheelPowerDensity_I_re_neg {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (∫ y in {y ∈ UpperHalfPlane.upperHalfPlaneSet | y.re < 0},
      (m : ℝ) * (n : ℝ) * harmonicAngle Complex.I y ^ (m - 1) *
        harmonicAngle y Complex.I ^ (n - 1) * wheelDensity Complex.I y) =
      -(∑ l ∈ Finset.range n,
        ((n - 1).choose l : ℝ) * (n : ℝ) / ((m : ℝ) + n - l)) * Real.pi ^ (m + n) := by
  have : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) := isAddHaarMeasure_volume_real_prod
  set g : ℝ × ℝ → ℝ := fun q ↦
    -((m : ℝ) * (n : ℝ) * (2 * Real.pi - q.1) ^ (m - 1) * (2 * Real.pi - q.2) ^ (n - 1))
  rw [← image_leftQuadrantEquiv_openFirstQuadrant,
    measurePreserving_leftQuadrantEquiv.setIntegral_image_emb
      leftQuadrantEquiv.measurableEmbedding,
    setIntegral_congr_fun measurableSet_openFirstQuadrant (eqOn_quadrant_re_neg m n).symm,
    ← integral_image_eq_integral_abs_det_fderiv_smul volume measurableSet_openFirstQuadrant
      (fun p hp ↦ (differentiableAt_quadrantAngleMap hp).hasFDerivAt.hasFDerivWithinAt)
      injOn_quadrantAngleMap g,
    image_quadrantAngleMap]
  simp only [g, integral_neg, integral_lowerAngleTriangle_left hm hn,
    wheelPolyIntegral_eq_sum m n, neg_mul]

/-! ### General Upper Half-Plane Wheel Integrals -/

/-- `G^(1)`-affine invariance of `reSign` under `z ↦ a * z + b` for `a > 0`, `b : ℝ`. -/
theorem reSign_affine {a b : ℝ} (ha : 0 < a) (x y : ℂ) :
    reSign ((a : ℂ) * x + b) ((a : ℂ) * y + b) = reSign x y := by
  rw [reSign_def, reSign_def]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, add_lt_add_iff_right, mul_lt_mul_iff_right₀ ha]

private lemma measurableSet_re_pos_uhp :
    MeasurableSet {y ∈ UpperHalfPlane.upperHalfPlaneSet | 0 < y.re} :=
  UpperHalfPlane.isOpen_upperHalfPlaneSet.measurableSet.inter
    (isOpen_lt continuous_const Complex.continuous_re).measurableSet

private lemma measurableSet_re_neg_uhp :
    MeasurableSet {y ∈ UpperHalfPlane.upperHalfPlaneSet | y.re < 0} :=
  UpperHalfPlane.isOpen_upperHalfPlaneSet.measurableSet.inter
    (isOpen_lt Complex.continuous_re continuous_const).measurableSet

private lemma re_pos_union_re_neg_ae_eq_uhp :
    ({y ∈ UpperHalfPlane.upperHalfPlaneSet | 0 < y.re} ∪
        {y ∈ UpperHalfPlane.upperHalfPlaneSet | y.re < 0} : Set ℂ) =ᵐ[volume]
      UpperHalfPlane.upperHalfPlaneSet := by
  have hre0 : volume {z : ℂ | z.re = 0} = 0 := by
    have hpre : {z : ℂ | z.re = 0} =
        Complex.measurableEquivRealProd ⁻¹' ({(0 : ℝ)} ×ˢ univ) := by
      ext z; simp
    rw [hpre, Complex.volume_preserving_equiv_real_prod.measure_preimage
      ((measurableSet_singleton (0 : ℝ)).prod MeasurableSet.univ).nullMeasurableSet,
      Measure.volume_eq_prod, Measure.prod_prod, measure_singleton, zero_mul]
  rw [ae_eq_set]
  refine ⟨measure_mono_null (fun z hz ↦ False.elim (hz.2 (hz.1.elim (·.1) (·.1))))
    (measure_empty (μ := volume)),
    measure_mono_null (fun z ⟨hz_uhp, hz_not⟩ ↦ ?_) hre0⟩
  rcases lt_trichotomy z.re 0 with hlt | heq | hgt
  · exact False.elim (hz_not (Or.inr ⟨hz_uhp, hlt⟩))
  · exact heq
  · exact False.elim (hz_not (Or.inl ⟨hz_uhp, hgt⟩))

private lemma integrableOn_reSign_pow_I (k m n : ℕ) :
    IntegrableOn
      (fun y : ℂ ↦ reSign Complex.I y ^ k *
        ((m : ℝ) * (n : ℝ) * harmonicAngle Complex.I y ^ (m - 1) *
          harmonicAngle y Complex.I ^ (n - 1) * wheelDensity Complex.I y))
      UpperHalfPlane.upperHalfPlaneSet := by
  have hpos : IntegrableOn
      (fun y : ℂ ↦ reSign Complex.I y ^ k *
        ((m : ℝ) * (n : ℝ) * harmonicAngle Complex.I y ^ (m - 1) *
          harmonicAngle y Complex.I ^ (n - 1) * wheelDensity Complex.I y))
      {y ∈ UpperHalfPlane.upperHalfPlaneSet | 0 < y.re} :=
    IntegrableOn.congr_fun
      ((integrableOn_wheelPowerDensity_I_re_pos m n).const_mul ((-1 : ℝ) ^ k))
      (fun y ⟨_, hy⟩ ↦ by simp [reSign_def, hy, hy.not_gt]) measurableSet_re_pos_uhp
  have hneg : IntegrableOn
      (fun y : ℂ ↦ reSign Complex.I y ^ k *
        ((m : ℝ) * (n : ℝ) * harmonicAngle Complex.I y ^ (m - 1) *
          harmonicAngle y Complex.I ^ (n - 1) * wheelDensity Complex.I y))
      {y ∈ UpperHalfPlane.upperHalfPlaneSet | y.re < 0} :=
    (integrableOn_wheelPowerDensity_I_re_neg m n).congr_fun
      (fun y ⟨_, hy⟩ ↦ by dsimp only; simp [reSign_def, hy]) measurableSet_re_neg_uhp
  exact (hpos.union hneg).congr_set_ae re_pos_union_re_neg_ae_eq_uhp.symm

private lemma integral_reSign_pow_I (k : ℕ) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (∫ y in UpperHalfPlane.upperHalfPlaneSet,
      reSign Complex.I y ^ k *
        ((m : ℝ) * (n : ℝ) * harmonicAngle Complex.I y ^ (m - 1) *
          harmonicAngle y Complex.I ^ (n - 1) * wheelDensity Complex.I y)) =
      ((-1 : ℝ) ^ k * wheelPolyIntegral m n - wheelPolyIntegral n m) * Real.pi ^ (m + n) := by
  set F : ℂ → ℝ := fun y ↦ reSign Complex.I y ^ k *
    ((m : ℝ) * (n : ℝ) * harmonicAngle Complex.I y ^ (m - 1) *
      harmonicAngle y Complex.I ^ (n - 1) * wheelDensity Complex.I y)
  have hint := integrableOn_reSign_pow_I k m n
  have hdisj : Disjoint {y ∈ UpperHalfPlane.upperHalfPlaneSet | 0 < y.re}
      {y ∈ UpperHalfPlane.upperHalfPlaneSet | y.re < 0} :=
    disjoint_left.mpr fun _ ⟨_, h1⟩ ⟨_, h2⟩ ↦ lt_asymm h1 h2
  rw [← setIntegral_congr_set re_pos_union_re_neg_ae_eq_uhp,
    setIntegral_union hdisj measurableSet_re_neg_uhp
      (hint.mono_set fun _ ⟨h, _⟩ ↦ h) (hint.mono_set fun _ ⟨h, _⟩ ↦ h)]
  have hpos_eq : (∫ y in {y ∈ UpperHalfPlane.upperHalfPlaneSet | 0 < y.re}, F y) =
      (-1 : ℝ) ^ k * (wheelPolyIntegral m n * Real.pi ^ (m + n)) := by
    have hc : EqOn F
        (fun y ↦ (-1 : ℝ) ^ k * ((m : ℝ) * (n : ℝ) * harmonicAngle Complex.I y ^ (m - 1) *
          harmonicAngle y Complex.I ^ (n - 1) * wheelDensity Complex.I y))
        {y ∈ UpperHalfPlane.upperHalfPlaneSet | 0 < y.re} :=
      fun y ⟨_, hy⟩ ↦ by simp [F, reSign_def, hy, hy.not_gt]
    rw [setIntegral_congr_fun measurableSet_re_pos_uhp hc, integral_const_mul,
      integral_wheelPowerDensity_I_re_pos hm hn, wheelPolyIntegral_eq_two_pow_sub_sum m hn]
  have hneg_eq : (∫ y in {y ∈ UpperHalfPlane.upperHalfPlaneSet | y.re < 0}, F y) =
      -(wheelPolyIntegral n m * Real.pi ^ (m + n)) := by
    have hc : EqOn F
        (fun y ↦ (m : ℝ) * (n : ℝ) * harmonicAngle Complex.I y ^ (m - 1) *
          harmonicAngle y Complex.I ^ (n - 1) * wheelDensity Complex.I y)
        {y ∈ UpperHalfPlane.upperHalfPlaneSet | y.re < 0} :=
      fun y ⟨_, hy⟩ ↦ by simp [F, reSign_def, hy]
    rw [setIntegral_congr_fun measurableSet_re_neg_uhp hc,
      integral_wheelPowerDensity_I_re_neg hm hn, wheelPolyIntegral_eq_sum m n, neg_mul]
  rw [hpos_eq, hneg_eq]; ring

private lemma affine_uhp_image {a : ℝ} (ha : 0 < a) (b : ℝ) :
    (fun z : ℂ ↦ (a : ℂ) * z + b) '' UpperHalfPlane.upperHalfPlaneSet =
      UpperHalfPlane.upperHalfPlaneSet := by
  ext w; constructor
  · rintro ⟨z, hz, rfl⟩
    change 0 < z.im at hz
    simpa using mul_pos ha hz
  · intro hw
    change 0 < w.im at hw
    refine ⟨((a⁻¹ : ℝ) : ℂ) * (w - b), ?_, ?_⟩
    · change 0 < (((a⁻¹ : ℝ) : ℂ) * (w - b)).im
      simpa using mul_pos (inv_pos.mpr ha) hw
    · push_cast; field_simp [Complex.ofReal_ne_zero.mpr ha.ne']; ring

private lemma affine_injOn {a : ℝ} (ha : 0 < a) (b : ℝ) (s : Set ℂ) :
    InjOn (fun z : ℂ ↦ (a : ℂ) * z + b) s :=
  fun _ _ _ _ h ↦ mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr ha.ne') (add_right_cancel h)

private lemma hasFDerivWithinAt_affine (a b : ℝ) (s : Set ℂ) (z : ℂ) :
    HasFDerivWithinAt (fun w : ℂ ↦ (a : ℂ) * w + b)
      (a • ContinuousLinearMap.id ℝ ℂ) s z := by
  rw [show (fun w : ℂ ↦ (a : ℂ) * w + b) = fun w : ℂ ↦ a • w + (b : ℂ) by
    ext w; simp [Complex.real_smul]]
  exact (((hasFDerivAt_id z).const_smul a).add_const (b : ℂ)).hasFDerivWithinAt

private lemma abs_det_affine_clm {a : ℝ} (ha : 0 < a) :
    |(a • ContinuousLinearMap.id ℝ ℂ).det| = a ^ 2 := by
  change |LinearMap.det (a • (LinearMap.id : ℂ →ₗ[ℝ] ℂ))| = a ^ 2
  have hfr : Module.finrank ℝ ℂ = 2 := by
    rw [Module.finrank_eq_card_basis Complex.basisOneI, Fintype.card_fin]
  rw [LinearMap.det_smul, hfr, LinearMap.det_id, mul_one, abs_of_pos (pow_pos ha 2)]

private lemma eqOn_affine_reSign_pow {x : ℂ} (hx : 0 < x.im) (k m n : ℕ) :
    EqOn
      (fun z : ℂ ↦ reSign Complex.I z ^ k *
        ((m : ℝ) * (n : ℝ) * harmonicAngle Complex.I z ^ (m - 1) *
          harmonicAngle z Complex.I ^ (n - 1) * wheelDensity Complex.I z))
      (fun z : ℂ ↦ |(x.im • ContinuousLinearMap.id ℝ ℂ).det| •
        (reSign x ((x.im : ℂ) * z + x.re) ^ k *
          ((m : ℝ) * (n : ℝ) * harmonicAngle x ((x.im : ℂ) * z + x.re) ^ (m - 1) *
            harmonicAngle ((x.im : ℂ) * z + x.re) x ^ (n - 1) *
            wheelDensity x ((x.im : ℂ) * z + x.re))))
      UpperHalfPlane.upperHalfPlaneSet := fun z _ ↦ by
  dsimp only
  have hx_eq : (x.im : ℂ) * Complex.I + (x.re : ℂ) = x := by
    rw [add_comm]; exact Complex.re_add_im x
  have hre : reSign x ((x.im : ℂ) * z + x.re) = reSign Complex.I z := by
    have h := reSign_affine (b := x.re) hx Complex.I z; rwa [hx_eq] at h
  have ha1 : harmonicAngle x ((x.im : ℂ) * z + x.re) = harmonicAngle Complex.I z := by
    have h := harmonicAngle_affine (b := x.re) hx Complex.I z; rwa [hx_eq] at h
  have ha2 : harmonicAngle ((x.im : ℂ) * z + x.re) x = harmonicAngle z Complex.I := by
    have h := harmonicAngle_affine (b := x.re) hx z Complex.I; rwa [hx_eq] at h
  have hw : wheelDensity x ((x.im : ℂ) * z + x.re) = x.im⁻¹ ^ 2 * wheelDensity Complex.I z := by
    have h := wheelDensity_affine (b := x.re) hx Complex.I z; rwa [hx_eq] at h
  rw [abs_det_affine_clm hx, smul_eq_mul, hre, ha1, ha2, hw]
  have ha0 : x.im ≠ 0 := hx.ne'
  field_simp

/-- Integrability of `reSign x y ^ k` times the two-vertex wheel power density over `ℍ`. -/
theorem integrableOn_reSign_pow_wheelPowerDensity {x : ℂ} (hx : 0 < x.im) (k m n : ℕ) :
    IntegrableOn
      (fun y : ℂ ↦ reSign x y ^ k *
        ((m : ℝ) * (n : ℝ) * harmonicAngle x y ^ (m - 1) *
          harmonicAngle y x ^ (n - 1) * wheelDensity x y))
      UpperHalfPlane.upperHalfPlaneSet := by
  rw [← affine_uhp_image hx x.re,
    integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
      UpperHalfPlane.isOpen_upperHalfPlaneSet.measurableSet
      (fun z _ ↦ hasFDerivWithinAt_affine x.im x.re UpperHalfPlane.upperHalfPlaneSet z)
      (affine_injOn hx x.re UpperHalfPlane.upperHalfPlaneSet)]
  exact (integrableOn_reSign_pow_I k m n).congr_fun (eqOn_affine_reSign_pow hx k m n)
    UpperHalfPlane.isOpen_upperHalfPlaneSet.measurableSet

/-- Integrability of the unsigned two-vertex wheel power density over `ℍ`. -/
theorem integrableOn_wheelPowerDensity {x : ℂ} (hx : 0 < x.im) (m n : ℕ) :
    IntegrableOn
      (fun y : ℂ ↦ (m : ℝ) * (n : ℝ) * harmonicAngle x y ^ (m - 1) *
        harmonicAngle y x ^ (n - 1) * wheelDensity x y)
      UpperHalfPlane.upperHalfPlaneSet := by
  simpa using integrableOn_reSign_pow_wheelPowerDensity hx 0 m n

/-- Integrability of the signed two-vertex wheel power density over `ℍ`. -/
theorem integrableOn_reSign_wheelPowerDensity {x : ℂ} (hx : 0 < x.im) (m n : ℕ) :
    IntegrableOn
      (fun y : ℂ ↦ reSign x y *
        ((m : ℝ) * (n : ℝ) * harmonicAngle x y ^ (m - 1) *
          harmonicAngle y x ^ (n - 1) * wheelDensity x y))
      UpperHalfPlane.upperHalfPlaneSet := by
  simpa using integrableOn_reSign_pow_wheelPowerDensity hx 1 m n

private lemma integral_reSign_pow_eq_poly {x : ℂ} (hx : 0 < x.im) (k : ℕ) {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (∫ y in UpperHalfPlane.upperHalfPlaneSet,
      reSign x y ^ k *
        ((m : ℝ) * (n : ℝ) * harmonicAngle x y ^ (m - 1) *
          harmonicAngle y x ^ (n - 1) * wheelDensity x y)) =
      ((-1 : ℝ) ^ k * wheelPolyIntegral m n - wheelPolyIntegral n m) * Real.pi ^ (m + n) := by
  conv_lhs => rw [← affine_uhp_image hx x.re]
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume
      UpperHalfPlane.isOpen_upperHalfPlaneSet.measurableSet
      (fun z _ ↦ hasFDerivWithinAt_affine x.im x.re UpperHalfPlane.upperHalfPlaneSet z)
      (affine_injOn hx x.re UpperHalfPlane.upperHalfPlaneSet),
    setIntegral_congr_fun UpperHalfPlane.isOpen_upperHalfPlaneSet.measurableSet
      (eqOn_affine_reSign_pow hx k m n).symm,
    integral_reSign_pow_I k hm hn]

/-- Exact evaluation of the `reSign x y ^ k`-weighted two-vertex wheel integral on `ℍ`. -/
theorem integral_reSign_pow_wheelPowerDensity {x : ℂ} (hx : 0 < x.im) (k : ℕ) {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (∫ y in UpperHalfPlane.upperHalfPlaneSet,
      reSign x y ^ k *
        ((m : ℝ) * (n : ℝ) * harmonicAngle x y ^ (m - 1) *
          harmonicAngle y x ^ (n - 1) * wheelDensity x y)) =
      ((-1 : ℝ) ^ k *
          ((2 : ℝ) ^ m - ∑ j ∈ Finset.range (m + 1),
            (m.choose j : ℝ) * (n : ℝ) / ((m : ℝ) + n - j)) -
        ∑ l ∈ Finset.range n,
          ((n - 1).choose l : ℝ) * (n : ℝ) / ((m : ℝ) + n - l)) * Real.pi ^ (m + n) := by
  rw [integral_reSign_pow_eq_poly hx k hm hn,
    wheelPolyIntegral_eq_two_pow_sub_sum m hn, wheelPolyIntegral_eq_sum m n]

/-- Exact evaluation of the unsigned two-vertex wheel integral on `ℍ` for all `x ∈ ℍ` and
`m, n ≥ 1`. -/
theorem integral_wheelPowerDensity {x : ℂ} (hx : 0 < x.im) {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (∫ y in UpperHalfPlane.upperHalfPlaneSet,
      (m : ℝ) * (n : ℝ) * harmonicAngle x y ^ (m - 1) *
        harmonicAngle y x ^ (n - 1) * wheelDensity x y) =
      ((2 : ℝ) ^ m -
        (∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * (n : ℝ) / ((m : ℝ) + n - k)) -
        (∑ l ∈ Finset.range n, ((n - 1).choose l : ℝ) * (n : ℝ) / ((m : ℝ) + n - l))) *
        Real.pi ^ (m + n) := by
  simpa using integral_reSign_pow_wheelPowerDensity hx 0 hm hn

/-- Exact evaluation of the signed two-vertex wheel integral on `ℍ` for all `x ∈ ℍ` and
`m, n ≥ 1`. -/
theorem integral_reSign_wheelPowerDensity {x : ℂ} (hx : 0 < x.im) {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (∫ y in UpperHalfPlane.upperHalfPlaneSet,
      reSign x y *
        ((m : ℝ) * (n : ℝ) * harmonicAngle x y ^ (m - 1) *
          harmonicAngle y x ^ (n - 1) * wheelDensity x y)) =
      (-(2 : ℝ) ^ m +
        (∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * (n : ℝ) / ((m : ℝ) + n - k)) -
        (∑ l ∈ Finset.range n, ((n - 1).choose l : ℝ) * (n : ℝ) / ((m : ℝ) + n - l))) *
        Real.pi ^ (m + n) := by
  have h := integral_reSign_pow_wheelPowerDensity hx 1 hm hn
  simp only [pow_one] at h
  rw [h]; ring

/-- Specialization of `integral_wheelPowerDensity` at `n = 1` for `m ≥ 1`. -/
theorem integral_wheelPowerDensity_one_right {x : ℂ} (hx : 0 < x.im) {m : ℕ} (hm : 1 ≤ m) :
    (∫ y in UpperHalfPlane.upperHalfPlaneSet,
      (m : ℝ) * harmonicAngle x y ^ (m - 1) * wheelDensity x y) =
      (2 : ℝ) ^ m * (1 - 2 / ((m : ℝ) + 1)) * Real.pi ^ (m + 1) := by
  have h := integral_reSign_pow_eq_poly hx 0 hm le_rfl
  simp only [pow_zero, one_mul, Nat.cast_one, mul_one, Nat.sub_self] at h
  rw [h, wheelPolyIntegral_sub_one_right hm]

/-- Vanishing of the symmetric two-vertex wheel integral (`m = n ≥ 1`). -/
theorem integral_wheelPowerDensity_self {x : ℂ} (hx : 0 < x.im) {m : ℕ} (hm : 1 ≤ m) :
    (∫ y in UpperHalfPlane.upperHalfPlaneSet,
      (m : ℝ) * (m : ℝ) * harmonicAngle x y ^ (m - 1) *
        harmonicAngle y x ^ (m - 1) * wheelDensity x y) = 0 := by
  simpa using integral_reSign_pow_eq_poly hx 0 hm hm

/-! ### Semicircular Boundary-Arc Integrals on `(0, π)` -/

/-- Point `q + exp(i α)` on the upper unit semicircle centered at a real boundary point `q`. -/
def semicirclePoint (q : ℝ) (α : ℝ) : ℂ := (q : ℂ) + Complex.exp (Complex.I * α)

theorem semicirclePoint_def (q α : ℝ) :
    semicirclePoint q α = (q : ℂ) + Complex.exp (Complex.I * α) := by rfl

@[simp]
theorem semicirclePoint_re (q α : ℝ) : (semicirclePoint q α).re = q + Real.cos α := by
  rw [semicirclePoint_def, mul_comm Complex.I, Complex.exp_mul_I]
  simp [Complex.cos_ofReal_re]

@[simp]
theorem semicirclePoint_im (q α : ℝ) : (semicirclePoint q α).im = Real.sin α := by
  rw [semicirclePoint_def, mul_comm Complex.I, Complex.exp_mul_I]
  simp [Complex.sin_ofReal_re, Complex.cos_ofReal_im]

/-- Along the upper unit semicircle `q + exp(i α)` (`0 < α < π`), the harmonic angle to the center
`q` equals `2 * α`. -/
theorem harmonicAngle_semicirclePoint (q : ℝ) {α : ℝ} (hα : 0 < α ∧ α < Real.pi) :
    harmonicAngle (semicirclePoint q α) q = 2 * α := by
  have haff := harmonicAngle_affine (a := 1) (b := q) zero_lt_one (Complex.exp (Complex.I * α)) 0
  rw [harmonicAngle_exp_I_zero hα] at haff
  simpa [semicirclePoint_def, add_comm] using haff

/-- Derivative of `t ↦ harmonicAngle (semicirclePoint q t) q` on `(0, π)`. -/
theorem hasDerivAt_harmonicAngle_semicirclePoint (q : ℝ) {α : ℝ} (hα : 0 < α ∧ α < Real.pi) :
    HasDerivAt (fun t ↦ harmonicAngle (semicirclePoint q t) q) 2 α := by
  have hev : (fun t ↦ harmonicAngle (semicirclePoint q t) q) =ᶠ[𝓝 α] fun t ↦ 2 * t := by
    filter_upwards [isOpen_Ioo.mem_nhds hα] with t ht
    exact harmonicAngle_semicirclePoint q ht
  exact (by simpa using (hasDerivAt_id α).const_mul (2 : ℝ) :
    HasDerivAt (fun t : ℝ ↦ 2 * t) 2 α).congr_of_eventuallyEq hev

private lemma cos_pos_iff_lt_pi_div_two {α : ℝ} (hα : 0 < α ∧ α < Real.pi) :
    0 < Real.cos α ↔ α < Real.pi / 2 := by
  refine ⟨fun hcos ↦ ?_, fun hlt ↦ Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hlt⟩⟩
  by_contra hge
  push Not at hge
  have hle := Real.strictAntiOn_cos.antitoneOn
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    ⟨by linarith [Real.pi_pos], hα.2.le⟩ hge
  rw [Real.cos_pi_div_two] at hle
  linarith

/-- Evaluation of `boundaryHarmonicAngle q (semicirclePoint q α)` for `0 < α < π`. -/
theorem boundaryHarmonicAngle_semicirclePoint (q : ℝ) {α : ℝ} (hα : 0 < α ∧ α < Real.pi) :
    boundaryHarmonicAngle q (semicirclePoint q α) =
      if α < Real.pi / 2 then 2 * Real.pi else 0 := by
  rw [boundaryHarmonicAngle_def, semicirclePoint_re]
  simp [cos_pos_iff_lt_pi_div_two hα]

/-- Evaluation of `reStep (semicirclePoint q α) q` for `0 < α < π`. -/
theorem reStep_semicirclePoint (q : ℝ) {α : ℝ} (hα : 0 < α ∧ α < Real.pi) :
    reStep (semicirclePoint q α) q = if α < Real.pi / 2 then 1 else 0 := by
  rw [reStep_def, semicirclePoint_re]
  simp [cos_pos_iff_lt_pi_div_two hα]

private lemma integrableOn_Ioo_step_pow (c₁ c₂ : ℝ) (n : ℕ) :
    IntegrableOn
      (fun α : ℝ ↦ (if α < Real.pi / 2 then c₁ else c₂) * ((n : ℝ) * (2 * α) ^ (n - 1) * 2))
      (Ioo (0 : ℝ) Real.pi) := by
  have hleft : IntegrableOn
      (fun α : ℝ ↦ (if α < Real.pi / 2 then c₁ else c₂) * ((n : ℝ) * (2 * α) ^ (n - 1) * 2))
      (Ioo (0 : ℝ) (Real.pi / 2)) :=
    (((by fun_prop : Continuous (fun α : ℝ ↦ c₁ * ((n : ℝ) * (2 * α) ^ (n - 1) * 2)))
      ).continuousOn.integrableOn_compact isCompact_Icc |>.mono_set Ioo_subset_Icc_self).congr_fun
      (fun α hα ↦ by dsimp only; simp [hα.2]) measurableSet_Ioo
  have hright : IntegrableOn
      (fun α : ℝ ↦ (if α < Real.pi / 2 then c₁ else c₂) * ((n : ℝ) * (2 * α) ^ (n - 1) * 2))
      (Ico (Real.pi / 2) Real.pi) :=
    (((by fun_prop : Continuous (fun α : ℝ ↦ c₂ * ((n : ℝ) * (2 * α) ^ (n - 1) * 2)))
      ).continuousOn.integrableOn_compact isCompact_Icc |>.mono_set Ico_subset_Icc_self).congr_fun
      (fun α hα ↦ by dsimp only; simp [not_lt.mpr hα.1]) measurableSet_Ico
  have hunion : Ioo (0 : ℝ) (Real.pi / 2) ∪ Ico (Real.pi / 2) Real.pi = Ioo (0 : ℝ) Real.pi :=
    Ioo_union_Ico_eq_Ioo (by positivity) (by linarith [Real.pi_pos])
  exact hunion ▸ hleft.union hright

private lemma integral_Ioo_step_pow (c₁ c₂ : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (∫ α in Ioo (0 : ℝ) Real.pi,
      (if α < Real.pi / 2 then c₁ else c₂) * ((n : ℝ) * (2 * α) ^ (n - 1) * 2)) =
      c₁ * Real.pi ^ n + c₂ * ((2 * Real.pi) ^ n - Real.pi ^ n) := by
  set F : ℝ → ℝ := fun α ↦
    (if α < Real.pi / 2 then c₁ else c₂) * ((n : ℝ) * (2 * α) ^ (n - 1) * 2)
  have hunion : Ioo (0 : ℝ) (Real.pi / 2) ∪ Ico (Real.pi / 2) Real.pi = Ioo (0 : ℝ) Real.pi :=
    Ioo_union_Ico_eq_Ioo (by positivity) (by linarith [Real.pi_pos])
  have hdisj : Disjoint (Ioo (0 : ℝ) (Real.pi / 2)) (Ico (Real.pi / 2) Real.pi) :=
    disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h2.1 h1.2
  have hint := integrableOn_Ioo_step_pow c₁ c₂ n
  have hd : ∀ α : ℝ, HasDerivAt (fun t : ℝ ↦ (2 * t) ^ n) ((n : ℝ) * (2 * α) ^ (n - 1) * 2) α :=
    fun α ↦ (by simpa using (hasDerivAt_id α).const_mul (2 : ℝ) :
      HasDerivAt (fun t : ℝ ↦ 2 * t) 2 α).pow n
  rw [← hunion, setIntegral_union hdisj measurableSet_Ico
    (hint.mono_set (hunion ▸ subset_union_left))
    (hint.mono_set (hunion ▸ subset_union_right))]
  have h1 : (∫ α in Ioo (0 : ℝ) (Real.pi / 2), F α) = c₁ * Real.pi ^ n := by
    have hc : EqOn F (fun α ↦ c₁ * ((n : ℝ) * (2 * α) ^ (n - 1) * 2))
        (Ioo (0 : ℝ) (Real.pi / 2)) := fun α hα ↦ by simp [F, hα.2]
    rw [setIntegral_congr_fun measurableSet_Ioo hc,
      integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by positivity),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun α _ ↦ hd α)
        ((by fun_prop : Continuous _).intervalIntegrable _ _),
      mul_zero, zero_pow (by omega : n ≠ 0), sub_zero, show 2 * (Real.pi / 2) = Real.pi by ring]
  have h2 : (∫ α in Ico (Real.pi / 2) Real.pi, F α) =
      c₂ * ((2 * Real.pi) ^ n - Real.pi ^ n) := by
    have hc : EqOn F (fun α ↦ c₂ * ((n : ℝ) * (2 * α) ^ (n - 1) * 2))
        (Ico (Real.pi / 2) Real.pi) := fun α hα ↦ by simp [F, not_lt.mpr hα.1]
    rw [setIntegral_congr_fun measurableSet_Ico hc,
      integral_Ico_eq_integral_Ioo, integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun α _ ↦ hd α)
        ((by fun_prop : Continuous _).intervalIntegrable _ _),
      show 2 * (Real.pi / 2) = Real.pi by ring]
  rw [h1, h2]

private lemma eqOn_semicircle_boundaryHarmonicAngle_pow (q : ℝ) (m n : ℕ) :
    EqOn
      (fun α ↦ (if α < Real.pi / 2 then (2 * Real.pi) ^ m else (0 : ℝ) ^ m) *
        ((n : ℝ) * (2 * α) ^ (n - 1) * 2))
      (fun α ↦ boundaryHarmonicAngle q (semicirclePoint q α) ^ m *
        ((n : ℝ) * harmonicAngle (semicirclePoint q α) q ^ (n - 1) * 2))
      (Ioo (0 : ℝ) Real.pi) := fun α hα ↦ by
  dsimp only
  rw [boundaryHarmonicAngle_semicirclePoint q hα, harmonicAngle_semicirclePoint q hα]
  split_ifs <;> rfl

/-- Integrability of `boundaryHarmonicAngle q (semicirclePoint q α) ^ m * d(φ^n)` on `(0, π)`. -/
theorem integrableOn_semicircle_boundaryHarmonicAngle_pow (q : ℝ) (m n : ℕ) :
    IntegrableOn
      (fun α ↦ boundaryHarmonicAngle q (semicirclePoint q α) ^ m *
        ((n : ℝ) * harmonicAngle (semicirclePoint q α) q ^ (n - 1) * 2))
      (Ioo (0 : ℝ) Real.pi) :=
  (integrableOn_Ioo_step_pow ((2 * Real.pi) ^ m) (0 ^ m) n).congr_fun
    (eqOn_semicircle_boundaryHarmonicAngle_pow q m n) measurableSet_Ioo

/-- Exact evaluation of the semicircular boundary-arc integral of
`boundaryHarmonicAngle q (semicirclePoint q α) ^ m * (n * φ(semicirclePoint q α, q)^(n-1) * 2)`
over `(0, π)` for all `m : ℕ` and `n ≥ 1`. -/
theorem integral_semicircle_boundaryHarmonicAngle_pow (q : ℝ) (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (∫ α in Ioo (0 : ℝ) Real.pi,
      boundaryHarmonicAngle q (semicirclePoint q α) ^ m *
        ((n : ℝ) * harmonicAngle (semicirclePoint q α) q ^ (n - 1) * 2)) =
      if m = 0 then (2 * Real.pi) ^ n else (2 : ℝ) ^ m * Real.pi ^ (m + n) := by
  rw [setIntegral_congr_fun measurableSet_Ioo
      (eqOn_semicircle_boundaryHarmonicAngle_pow q m n).symm,
    integral_Ioo_step_pow ((2 * Real.pi) ^ m) (0 ^ m) hn]
  by_cases hm : m = 0
  · subst hm; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm, zero_pow hm, zero_mul, add_zero, mul_pow,
      pow_add, mul_assoc]

/-- Integrability of `reStep ^ k * boundaryHarmonicAngle ^ m * d(φ^n)` on `(0, π)`. -/
theorem integrableOn_semicircle_reStep_boundaryHarmonicAngle_pow (q : ℝ) (k m n : ℕ) :
    IntegrableOn
      (fun α ↦ reStep (semicirclePoint q α) q ^ k *
        boundaryHarmonicAngle q (semicirclePoint q α) ^ m *
        ((n : ℝ) * harmonicAngle (semicirclePoint q α) q ^ (n - 1) * 2))
      (Ioo (0 : ℝ) Real.pi) :=
  (integrableOn_Ioo_step_pow ((1 : ℝ) ^ k * (2 * Real.pi) ^ m)
    ((0 : ℝ) ^ k * (0 : ℝ) ^ m) n).congr_fun
    (fun α hα ↦ by
      dsimp only
      rw [reStep_semicirclePoint q hα, boundaryHarmonicAngle_semicirclePoint q hα,
        harmonicAngle_semicirclePoint q hα]
      split_ifs <;> rfl)
    measurableSet_Ioo

/-- Exact evaluation of the `reStep`-weighted semicircular boundary-arc integral over `(0, π)`
for `k ≥ 1`, `m : ℕ`, and `n ≥ 1`. -/
theorem integral_semicircle_reStep_boundaryHarmonicAngle_pow (q : ℝ) {k : ℕ} (hk : 1 ≤ k) (m : ℕ)
    {n : ℕ} (hn : 1 ≤ n) :
    (∫ α in Ioo (0 : ℝ) Real.pi,
      reStep (semicirclePoint q α) q ^ k *
        boundaryHarmonicAngle q (semicirclePoint q α) ^ m *
        ((n : ℝ) * harmonicAngle (semicirclePoint q α) q ^ (n - 1) * 2)) =
      (2 : ℝ) ^ m * Real.pi ^ (m + n) := by
  have hc : EqOn
      (fun α ↦ reStep (semicirclePoint q α) q ^ k *
        boundaryHarmonicAngle q (semicirclePoint q α) ^ m *
        ((n : ℝ) * harmonicAngle (semicirclePoint q α) q ^ (n - 1) * 2))
      (fun α ↦ (if α < Real.pi / 2 then (2 * Real.pi) ^ m else 0) *
        ((n : ℝ) * (2 * α) ^ (n - 1) * 2))
      (Ioo (0 : ℝ) Real.pi) := fun α hα ↦ by
    dsimp only
    rw [reStep_pow _ _ hk, reStep_semicirclePoint q hα,
      boundaryHarmonicAngle_semicirclePoint q hα, harmonicAngle_semicirclePoint q hα]
    split_ifs <;> simp
  rw [setIntegral_congr_fun measurableSet_Ioo hc,
    integral_Ioo_step_pow ((2 * Real.pi) ^ m) 0 hn, zero_mul, add_zero, mul_pow, pow_add,
    mul_assoc]

end KontsevichWeights
