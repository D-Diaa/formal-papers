module

public import PaperLib.Geometry.SubRiemannian.CayleyHeisenberg.Basic
public import TauCeti.Geometry.Euclidean.Volume.Sphere

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.LinearAlgebra.Matrix.Block
import TauCeti.Analysis.InnerProductSpace.NormDet
import TauCeti.MeasureTheory.Function.AreaFormula.Integral

/-!
# The CR Cayley Transform, Chordal Distance Identity, and Exact Jacobian

This module develops the CR Cayley transform from the $(2n + 1)$-dimensional CR Heisenberg group
`CRHeisenberg n` onto the punctured unit sphere
$S^{2n+1} \setminus \{(0, \dots, 0, -1)\} \subset \mathbb{C}^{n+1}$, its explicit inverse,
the CR chordal distance identity intertwining $1 - \langle \mathcal{C}(q), \mathcal{C}(p) \rangle$
with the Korányi gauge, and the exact geometric Jacobian $2^{2n+1} / \varrho(p)^{n+1}$ together
with surface-measure pushforward and change-of-variables formulas on $S^{2n+1}$.

## Main declarations

- `CRHeisenberg.cayleyDenom`, `CRHeisenberg.cayleyRho`, `CRHeisenberg.cayleyAmbient`,
  `CRHeisenberg.cayleyTransform`, `CRHeisenberg.southPole`, `CRHeisenberg.cayleyInv`,
  `CRHeisenberg.range_cayleyTransform`: the CR Cayley transform and its explicit inverse onto the
  punctured unit sphere in $\mathbb{C}^{n+1}$.
- `CRHeisenberg.one_sub_inner_cayleyAmbient`, `CRHeisenberg.norm_one_sub_inner_cayleyAmbient`:
  exact CR chordal distance identity intertwining
  $1 - \langle \mathcal{C}(q), \mathcal{C}(p) \rangle$ with the Korányi gauge.
- `CRHeisenberg.cayleyJacobian`,
  `CRHeisenberg.normDet_fderiv_cayleyAmbient_comp_euclidCoords_symm`,
  `CRHeisenberg.map_cayleyTransform_withDensity_haarMeasure`,
  `CRHeisenberg.lintegral_sphere_eq_lintegral_cayley`,
  `CRHeisenberg.integrable_sphere_iff_integrable_cayley`,
  `CRHeisenberg.integral_sphere_eq_integral_cayley`,
  `CRHeisenberg.integral_cayleyJacobian_eq_roundSphereVolume`: exact geometric Jacobian
  $2^{2n+1} / \varrho(p)^{n+1}$, pushforward identity, and surface-measure change-of-variables
  formulas on $S^{2n+1}$.
-/

@[expose] public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace CRHeisenberg

/-! ### The CR Cayley Transform, Chordal Distance Identity, and Exact Jacobian -/

section CayleyTransform

variable {n : ℕ}

/-- Complex Cayley denominator $D(z, t) = 1 + \|z\|^2 - i t$ on `CRHeisenberg n`. -/
noncomputable def cayleyDenom (p : CRHeisenberg n) : ℂ :=
  ((1 + ‖p.horiz‖ ^ 2 : ℝ) : ℂ) - Complex.I * (p.vert : ℂ)

/-- Real Cayley denominator squared modulus
$\varrho(z, t) = |D(z, t)|^2 = (1 + \|z\|^2)^2 + t^2$. -/
noncomputable def cayleyRho (p : CRHeisenberg n) : ℝ :=
  (1 + ‖p.horiz‖ ^ 2) ^ 2 + p.vert ^ 2

theorem cayleyDenom_def (p : CRHeisenberg n) :
    cayleyDenom p = ((1 + ‖p.horiz‖ ^ 2 : ℝ) : ℂ) - Complex.I * (p.vert : ℂ) := rfl

theorem cayleyRho_def (p : CRHeisenberg n) :
    cayleyRho p = (1 + ‖p.horiz‖ ^ 2) ^ 2 + p.vert ^ 2 := rfl

@[simp, grind =] theorem cayleyDenom_re (p : CRHeisenberg n) :
    (cayleyDenom p).re = 1 + ‖p.horiz‖ ^ 2 := by simp [cayleyDenom, -Complex.ofReal_pow]

@[simp, grind =] theorem cayleyDenom_im (p : CRHeisenberg n) :
    (cayleyDenom p).im = -p.vert := by simp [cayleyDenom, -Complex.ofReal_pow]

/-- `Complex.normSq (cayleyDenom p) = cayleyRho p`. -/
@[simp, grind =] theorem normSq_cayleyDenom (p : CRHeisenberg n) :
    Complex.normSq (cayleyDenom p) = cayleyRho p := by
  rw [Complex.normSq_apply, cayleyDenom_re, cayleyDenom_im, cayleyRho]; ring

/-- Lower bound `1 ≤ cayleyRho p`. -/
theorem one_le_cayleyRho (p : CRHeisenberg n) : 1 ≤ cayleyRho p := by
  rw [cayleyRho]; nlinarith [sq_nonneg ‖p.horiz‖, sq_nonneg p.vert]

/-- Positivity `0 < cayleyRho p`. -/
theorem cayleyRho_pos (p : CRHeisenberg n) : 0 < cayleyRho p :=
  lt_of_lt_of_le zero_lt_one (one_le_cayleyRho p)

/-- The Cayley denominator `cayleyDenom p` is never zero. -/
theorem cayleyDenom_ne_zero (p : CRHeisenberg n) : cayleyDenom p ≠ 0 := by
  intro h; have := congrArg Complex.normSq h
  rw [normSq_cayleyDenom, map_zero] at this; linarith [cayleyRho_pos p]

/-- `‖cayleyDenom p‖ = √(cayleyRho p)`. -/
theorem norm_cayleyDenom (p : CRHeisenberg n) : ‖cayleyDenom p‖ = √(cayleyRho p) := by
  rw [Complex.norm_def, normSq_cayleyDenom]

/-- Ambient $\mathbb{C}^{n+1}$-valued **CR Cayley transform**
$\mathcal{C}(z, t) = \bigl(\frac{2z}{D(z, t)},\, \frac{1 - \|z\|^2 + it}{D(z, t)}\bigr)$. -/
noncomputable def cayleyAmbient (p : CRHeisenberg n) : EuclideanSpace ℂ (Fin (n + 1)) :=
  WithLp.toLp 2 <| Fin.lastCases
    ((((1 - ‖p.horiz‖ ^ 2 : ℝ) : ℂ) + Complex.I * (p.vert : ℂ)) / cayleyDenom p)
    (fun j : Fin n ↦ 2 * p.horiz j / cayleyDenom p)

@[simp, grind =] theorem cayleyAmbient_castSucc (p : CRHeisenberg n) (j : Fin n) :
    cayleyAmbient p j.castSucc = 2 * p.horiz j / cayleyDenom p := by simp [cayleyAmbient]

@[simp, grind =] theorem cayleyAmbient_last (p : CRHeisenberg n) :
    cayleyAmbient p (Fin.last n) =
      (((1 - ‖p.horiz‖ ^ 2 : ℝ) : ℂ) + Complex.I * (p.vert : ℂ)) / cayleyDenom p := by
  simp [cayleyAmbient]

/-- Alternative form `cayleyAmbient p (Fin.last n) = 2 / cayleyDenom p - 1`. -/
theorem cayleyAmbient_last_eq (p : CRHeisenberg n) :
    cayleyAmbient p (Fin.last n) = 2 / cayleyDenom p - 1 := by
  rw [cayleyAmbient_last, div_sub_one (cayleyDenom_ne_zero p)]
  congr 1; apply Complex.ext <;> simp [cayleyDenom] <;> ring

/-- The CR Cayley transform maps every point of `CRHeisenberg n` onto the unit sphere of
$\mathbb{C}^{n+1}$. -/
@[simp, grind =] theorem norm_cayleyAmbient (p : CRHeisenberg n) :
    ‖cayleyAmbient p‖ = 1 := by
  have hsq : ‖cayleyAmbient p‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
    have hsum : ∑ j : Fin n, ‖cayleyAmbient p j.castSucc‖ ^ 2 =
        4 * ‖p.horiz‖ ^ 2 / cayleyRho p := by
      simp only [cayleyAmbient_castSucc, norm_div, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num,
        div_pow, mul_pow, norm_cayleyDenom, Real.sq_sqrt (cayleyRho_pos p).le]
      rw [← Finset.sum_div, ← Finset.mul_sum, EuclideanSpace.norm_sq_eq]; norm_num
    have hlast : ‖cayleyAmbient p (Fin.last n)‖ ^ 2 =
        ((1 - ‖p.horiz‖ ^ 2) ^ 2 + p.vert ^ 2) / cayleyRho p := by
      rw [cayleyAmbient_last, norm_div, div_pow, norm_cayleyDenom,
        Real.sq_sqrt (cayleyRho_pos p).le, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      congr 1; simp [-Complex.ofReal_pow]; ring
    rw [hsum, hlast, ← add_div, div_eq_one_iff_eq (cayleyRho_pos p).ne', cayleyRho]; ring
  exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg (cayleyAmbient p)])

/-- The **CR Cayley transform**
$\mathcal{C} : \mathbb{H}^n \to S^{2n+1} \subset \mathbb{C}^{n+1}$. -/
noncomputable def cayleyTransform (p : CRHeisenberg n) :
    Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 :=
  ⟨cayleyAmbient p, by simp⟩

@[simp, grind =] theorem coe_cayleyTransform (p : CRHeisenberg n) :
    ((cayleyTransform p : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
      EuclideanSpace ℂ (Fin (n + 1))) = cayleyAmbient p := rfl

/-- The excluded south pole $e_{\mathrm{S}} = (0, \dots, 0, -1) \in S^{2n+1}$. -/
noncomputable def southPole (n : ℕ) : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 :=
  ⟨EuclideanSpace.single (Fin.last n) (-1 : ℂ), by simp⟩

@[simp, grind =] theorem southPole_castSucc (j : Fin n) :
    ((southPole n : EuclideanSpace ℂ (Fin (n + 1))) j.castSucc) = 0 := by
  simp [southPole, (Fin.castSucc_lt_last j).ne]

@[simp, grind =] theorem southPole_last :
    ((southPole n : EuclideanSpace ℂ (Fin (n + 1))) (Fin.last n)) = -1 := by simp [southPole]

/-- `cayleyAmbient p (Fin.last n) + 1 = 2 / cayleyDenom p`. -/
theorem cayleyAmbient_last_add_one (p : CRHeisenberg n) :
    cayleyAmbient p (Fin.last n) + 1 = 2 / cayleyDenom p := by rw [cayleyAmbient_last_eq]; ring

/-- `cayleyTransform p` never equals `southPole n`. -/
theorem cayleyTransform_ne_southPole (p : CRHeisenberg n) :
    cayleyTransform p ≠ southPole n := by
  intro h
  have hl := congrArg (fun ζ : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 ↦
    (ζ : EuclideanSpace ℂ (Fin (n + 1))) (Fin.last n) + 1) h
  simp only [coe_cayleyTransform, cayleyAmbient_last_add_one, southPole_last, neg_add_cancel] at hl
  exact div_ne_zero (by norm_num) (cayleyDenom_ne_zero p) hl

/-- Explicit inverse **CR Cayley transform**
$\mathcal{C}^{-1}(\zeta) = \bigl(\frac{\zeta'}{1 + \zeta_{n+1}},\,
-\mathrm{Im}\frac{1 - \zeta_{n+1}}{1 + \zeta_{n+1}}\bigr)$
defined on $S^{2n+1}$ (meaningful on $S^{2n+1} \setminus \{e_{\mathrm{S}}\}$). -/
noncomputable def cayleyInv (ζ : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    CRHeisenberg n :=
  ⟨WithLp.toLp 2 fun j : Fin n ↦
      (ζ : EuclideanSpace ℂ (Fin (n + 1))) j.castSucc /
        (1 + (ζ : EuclideanSpace ℂ (Fin (n + 1))) (Fin.last n)),
    -((1 - (ζ : EuclideanSpace ℂ (Fin (n + 1))) (Fin.last n)) /
      (1 + (ζ : EuclideanSpace ℂ (Fin (n + 1))) (Fin.last n))).im⟩

/-- Left inverse identity `cayleyInv (cayleyTransform p) = p`. -/
@[simp] theorem cayleyInv_cayleyTransform (p : CRHeisenberg n) :
    cayleyInv (cayleyTransform p) = p := by
  have hden : (1 : ℂ) + cayleyAmbient p (Fin.last n) = 2 / cayleyDenom p := by
    rw [add_comm, cayleyAmbient_last_add_one]
  have hnum : (1 : ℂ) - cayleyAmbient p (Fin.last n) =
      2 * (((‖p.horiz‖ ^ 2 : ℝ) : ℂ) - Complex.I * (p.vert : ℂ)) / cayleyDenom p := by
    rw [cayleyAmbient_last_eq, sub_sub_eq_add_sub, show (1 : ℂ) + 1 = 2 by norm_num,
      sub_div' (cayleyDenom_ne_zero p)]
    congr 1; apply Complex.ext
    · simp [cayleyDenom]; ring
    · simp [cayleyDenom]
  ext j
  · simp only [cayleyInv, coe_cayleyTransform, cayleyAmbient_castSucc, hden]
    field_simp [cayleyDenom_ne_zero p]
  · simp only [cayleyInv, coe_cayleyTransform, hnum, hden]
    rw [show (2 * (((‖p.horiz‖ ^ 2 : ℝ) : ℂ) - Complex.I * (p.vert : ℂ)) / cayleyDenom p) /
        (2 / cayleyDenom p) = ((‖p.horiz‖ ^ 2 : ℝ) : ℂ) - Complex.I * (p.vert : ℂ) by
      field_simp [cayleyDenom_ne_zero p]]
    simp [-Complex.ofReal_pow]

/-- `cayleyTransform` is injective. -/
theorem cayleyTransform_injective : Function.Injective (cayleyTransform (n := n)) :=
  Function.LeftInverse.injective cayleyInv_cayleyTransform

/-- `cayleyAmbient` is injective. -/
theorem cayleyAmbient_injective : Function.Injective (cayleyAmbient (n := n)) := fun _ _ h ↦
  cayleyTransform_injective (Subtype.ext h)

/-- If $\zeta \in S^{2n+1}$ is not the south pole, then $1 + \zeta_{n+1} \neq 0$. -/
theorem one_add_last_ne_zero_of_ne_southPole
    {ζ : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1} (hζ : ζ ≠ southPole n) :
    (1 : ℂ) + (ζ : EuclideanSpace ℂ (Fin (n + 1))) (Fin.last n) ≠ 0 := by
  intro h0
  have hlast : (ζ : EuclideanSpace ℂ (Fin (n + 1))) (Fin.last n) = -1 := by linear_combination h0
  have hnorm : ‖(ζ : EuclideanSpace ℂ (Fin (n + 1)))‖ ^ 2 = 1 := by
    rw [mem_sphere_zero_iff_norm.mp ζ.2, one_pow]
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc, hlast, norm_neg, norm_one, one_pow] at hnorm
  have hsum : ∑ j : Fin n, ‖(ζ : EuclideanSpace ℂ (Fin (n + 1))) j.castSucc‖ ^ 2 = 0 := by linarith
  apply hζ; apply Subtype.ext; ext i
  refine Fin.lastCases (by rw [hlast, southPole_last]) (fun j ↦ ?_) i
  have hj := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum j (Finset.mem_univ j)
  rw [norm_eq_zero.mp ((pow_eq_zero_iff (by norm_num)).mp hj), southPole_castSucc]

/-- Right inverse identity `cayleyTransform (cayleyInv ζ) = ζ` for `ζ ≠ southPole n`. -/
theorem cayleyTransform_cayleyInv
    {ζ : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1} (hζ : ζ ≠ southPole n) :
    cayleyTransform (cayleyInv ζ) = ζ := by
  set w : ℂ := (ζ : EuclideanSpace ℂ (Fin (n + 1))) (Fin.last n)
  have h1w : (1 : ℂ) + w ≠ 0 := one_add_last_ne_zero_of_ne_southPole hζ
  have hhoriz_sq : ‖(cayleyInv ζ).horiz‖ ^ 2 = (1 - ‖w‖ ^ 2) / ‖1 + w‖ ^ 2 := by
    have hnorm : ‖(ζ : EuclideanSpace ℂ (Fin (n + 1)))‖ ^ 2 = 1 := by
      rw [mem_sphere_zero_iff_norm.mp ζ.2, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc] at hnorm
    rw [EuclideanSpace.norm_sq_eq]; simp only [cayleyInv, norm_div, div_pow]
    rw [← Finset.sum_div]; congr 1; linarith
  have hre : ((1 - w) / (1 + w)).re = (1 - ‖w‖ ^ 2) / ‖1 + w‖ ^ 2 := by
    rw [Complex.div_re, Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq (z := w),
      Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.add_re, Complex.sub_im, Complex.one_im,
      zero_sub, Complex.add_im, zero_add]; ring
  have hquot : ((‖(cayleyInv ζ).horiz‖ ^ 2 : ℝ) : ℂ) - Complex.I * ((cayleyInv ζ).vert : ℂ) =
      (1 - w) / (1 + w) := by
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, zero_mul, mul_zero, sub_zero, hhoriz_sq, hre]
    · simp [cayleyInv, w, -Complex.ofReal_pow]
  have hdenom : cayleyDenom (cayleyInv ζ) = 2 / (1 + w) := by
    rw [← show (1 : ℂ) + (1 - w) / (1 + w) = 2 / (1 + w) by field_simp [h1w]; ring, ← hquot]
    apply Complex.ext <;> simp [cayleyDenom]
  apply Subtype.ext; ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · rw [coe_cayleyTransform, cayleyAmbient_last_eq, hdenom]; field_simp [h1w]; ring
  · rw [coe_cayleyTransform, cayleyAmbient_castSucc, hdenom]
    change 2 * ((ζ : EuclideanSpace ℂ (Fin (n + 1))) j.castSucc / (1 + w)) / (2 / (1 + w)) = _
    field_simp [h1w]

/-- The range of `cayleyTransform` is the punctured unit sphere `{southPole n}ᶜ`. -/
theorem range_cayleyTransform :
    Set.range (cayleyTransform (n := n)) = ({southPole n} : Set _)ᶜ := by
  ext ζ; exact ⟨fun ⟨p, hp⟩ ↦ hp ▸ cayleyTransform_ne_southPole p,
    fun hζ ↦ ⟨cayleyInv ζ, cayleyTransform_cayleyInv hζ⟩⟩

/-- The range of `cayleyAmbient` is `Metric.sphere 0 1 \ {(southPole n : ℂ^{n+1})}`. -/
theorem range_cayleyAmbient :
    Set.range (cayleyAmbient (n := n)) =
      Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 \
        {(southPole n : EuclideanSpace ℂ (Fin (n + 1)))} := by
  ext ξ; constructor
  · rintro ⟨p, rfl⟩; exact ⟨by simp, fun h ↦ cayleyTransform_ne_southPole p (Subtype.ext h)⟩
  · rintro ⟨hmem, hne⟩
    refine ⟨cayleyInv ⟨ξ, hmem⟩, congrArg Subtype.val
      (cayleyTransform_cayleyInv (ζ := ⟨ξ, hmem⟩) fun h ↦ ?_)⟩
    exact hne (Set.mem_singleton_iff.mpr (congrArg Subtype.val h))

/-- Exact complex **CR chordal identity** intertwining the Hermitian inner product on $S^{2n+1}$
with the Heisenberg group quotient $q^{-1} p$:
$$1 - \langle \mathcal{C}(q), \mathcal{C}(p) \rangle_{\mathbb{C}}
  = \frac{2(\|(q^{-1}p)_z\|^2 - i (q^{-1}p)_t)}{D(p)\,\overline{D(q)}}.$$ -/
theorem one_sub_inner_cayleyAmbient (p q : CRHeisenberg n) :
    (1 : ℂ) - inner ℂ (cayleyAmbient q) (cayleyAmbient p) =
      2 * (((‖(q⁻¹ * p).horiz‖ ^ 2 : ℝ) : ℂ) - Complex.I * ((q⁻¹ * p).vert : ℂ)) /
        (cayleyDenom p * star (cayleyDenom q)) := by
  have hDp : cayleyDenom p ≠ 0 := cayleyDenom_ne_zero p
  have hDq : star (cayleyDenom q) ≠ 0 := star_ne_zero.mpr (cayleyDenom_ne_zero q)
  have hinner : inner ℂ (cayleyAmbient q) (cayleyAmbient p) =
      (4 * inner ℂ q.horiz p.horiz +
        (((1 - ‖p.horiz‖ ^ 2 : ℝ) : ℂ) + Complex.I * (p.vert : ℂ)) *
          star (((1 - ‖q.horiz‖ ^ 2 : ℝ) : ℂ) + Complex.I * (q.vert : ℂ))) /
        (cayleyDenom p * star (cayleyDenom q)) := by
    rw [PiLp.inner_apply, Fin.sum_univ_castSucc, add_div]; congr 1
    · rw [PiLp.inner_apply, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [cayleyAmbient_castSucc, RCLike.inner_apply, map_div₀, map_mul, map_ofNat,
        ← Complex.star_def]
      field_simp [hDp, hDq]; ring
    · simp only [cayleyAmbient_last, RCLike.inner_apply, map_div₀, ← Complex.star_def]
      field_simp [hDp, hDq]
  rw [hinner, one_sub_div (mul_ne_zero hDp hDq)]; congr 1
  have hnorm_diff : ‖(q⁻¹ * p).horiz‖ ^ 2 =
      ‖p.horiz‖ ^ 2 + ‖q.horiz‖ ^ 2 - 2 * (inner ℂ q.horiz p.horiz).re := by
    rw [show (q⁻¹ * p).horiz = p.horiz - q.horiz by simp [sub_eq_add_neg, add_comm],
      norm_sub_sq (𝕜 := ℂ), ← inner_conj_symm q.horiz p.horiz]
    simp only [RCLike.re_to_complex, Complex.conj_re]; ring
  have hvert_diff : (q⁻¹ * p).vert = p.vert - q.vert + 2 * (inner ℂ q.horiz p.horiz).im := by
    simp only [mul_vert, inv_vert, inv_horiz, inner_neg_right, Complex.neg_im]
    rw [← inner_conj_symm q.horiz p.horiz, Complex.conj_im]; ring
  rw [hnorm_diff, hvert_diff]; apply Complex.ext <;> (simp [cayleyDenom, -Complex.ofReal_pow]; ring)

/-- **CR chordal distance identity**:
$$|1 - \langle \mathcal{C}(q), \mathcal{C}(p) \rangle_{\mathbb{C}}|
  = \frac{2\,\|q^{-1} p\|_{\mathrm{K}}^2}{\sqrt{\varrho(p)\,\varrho(q)}}.$$ -/
theorem norm_one_sub_inner_cayleyAmbient (p q : CRHeisenberg n) :
    ‖(1 : ℂ) - inner ℂ (cayleyAmbient q) (cayleyAmbient p)‖ =
      2 * koranyiNorm (q⁻¹ * p) ^ 2 / √(cayleyRho p * cayleyRho q) := by
  rw [one_sub_inner_cayleyAmbient, norm_div, norm_mul, norm_mul,
    show ‖(2 : ℂ)‖ = 2 by norm_num, norm_star, norm_cayleyDenom, norm_cayleyDenom,
    ← Real.sqrt_mul (cayleyRho_pos p).le]
  congr 2; rw [Complex.norm_eq_sqrt_sq_add_sq, koranyiNorm_def, Real.sq_sqrt (Real.sqrt_nonneg _)]
  congr 1; simp [-Complex.ofReal_pow]; ring

/-- The exact surface-measure **CR Cayley Jacobian**
$$J_{\mathcal{C}}(z, t) = \frac{2^{2n + 1}}{\varrho(z, t)^{n + 1}}
  = \frac{2^{2n + 1}}{\bigl((1 + \|z\|^2)^2 + t^2\bigr)^{n + 1}}.$$ -/
noncomputable def cayleyJacobian (p : CRHeisenberg n) : ℝ :=
  (2 : ℝ) ^ (2 * n + 1) / cayleyRho p ^ (n + 1)

theorem cayleyJacobian_def (p : CRHeisenberg n) :
    cayleyJacobian p = (2 : ℝ) ^ (2 * n + 1) / cayleyRho p ^ (n + 1) := rfl

theorem cayleyJacobian_pos (p : CRHeisenberg n) : 0 < cayleyJacobian p := by
  rw [cayleyJacobian]; exact div_pos (by positivity) (pow_pos (cayleyRho_pos p) _)

private theorem differentiable_cayleyAmbient_comp_euclidCoords_symm (n : ℕ) :
    Differentiable ℝ (cayleyAmbient (n := n) ∘ (euclidCoords n).symm) := by
  intro v
  have hcoord : ∀ i : Fin (2 * n + 1),
      DifferentiableAt ℝ (fun u : EuclideanSpace ℝ (Fin (2 * n + 1)) ↦ u i) v := fun i ↦
    (PiLp.hasFDerivAt_apply (𝕜 := ℝ) (p := 2) v i).differentiableAt
  have hz : ∀ j : Fin n, DifferentiableAt ℝ
      (fun u : EuclideanSpace ℝ (Fin (2 * n + 1)) ↦ ((euclidCoords n).symm u).horiz j) v :=
    fun j ↦ by
      rw [show (fun u : EuclideanSpace ℝ (Fin (2 * n + 1)) ↦ ((euclidCoords n).symm u).horiz j) =
          fun u ↦ Complex.ofRealCLM (u (coordIdxEquiv n (Sum.inl (Sum.inl j)))) +
            Complex.ofRealCLM (u (coordIdxEquiv n (Sum.inl (Sum.inr j)))) * Complex.I by
        funext u; apply Complex.ext <;> simp]
      exact (Complex.ofRealCLM.differentiableAt.comp v (hcoord _)).add
        ((Complex.ofRealCLM.differentiableAt.comp v (hcoord _)).mul (differentiableAt_const _))
  have hnormSq : DifferentiableAt ℝ
      (fun u : EuclideanSpace ℝ (Fin (2 * n + 1)) ↦ ‖((euclidCoords n).symm u).horiz‖ ^ 2) v := by
    rw [show (fun u : EuclideanSpace ℝ (Fin (2 * n + 1)) ↦ ‖((euclidCoords n).symm u).horiz‖ ^ 2) =
        fun u ↦ ∑ j : Fin n, (u (coordIdxEquiv n (Sum.inl (Sum.inl j))) ^ 2 +
          u (coordIdxEquiv n (Sum.inl (Sum.inr j))) ^ 2) by
      funext u; rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [pow_two]]
    exact DifferentiableAt.fun_sum fun _ _ ↦ ((hcoord _).pow 2).add ((hcoord _).pow 2)
  have hDinv : DifferentiableAt ℝ
      (fun u : EuclideanSpace ℝ (Fin (2 * n + 1)) ↦ (cayleyDenom ((euclidCoords n).symm u))⁻¹) v :=
    ((differentiableAt_inv (𝕜 := ℂ) (cayleyDenom_ne_zero _)).restrictScalars ℝ).comp v
      ((Complex.ofRealCLM.differentiableAt.comp v ((differentiableAt_const 1).add hnormSq)).sub
        ((differentiableAt_const _).mul (Complex.ofRealCLM.differentiableAt.comp v (hcoord _))))
  have hpi : DifferentiableAt ℝ
      (fun u : EuclideanSpace ℝ (Fin (2 * n + 1)) ↦
        WithLp.ofLp (cayleyAmbient ((euclidCoords n).symm u))) v :=
    differentiableAt_pi.mpr fun i ↦ Fin.lastCases
      (by rw [show (fun u ↦ cayleyAmbient ((euclidCoords n).symm u) (Fin.last n)) =
            fun u ↦ (2 : ℂ) * (cayleyDenom ((euclidCoords n).symm u))⁻¹ - 1 by
            funext u; rw [cayleyAmbient_last_eq, div_eq_mul_inv]]
          exact ((differentiableAt_const _).mul hDinv).sub (differentiableAt_const _))
      (fun j ↦ by
          rw [show (fun u ↦ cayleyAmbient ((euclidCoords n).symm u) j.castSucc) =
            fun u ↦ (2 : ℂ) * ((euclidCoords n).symm u).horiz j *
              (cayleyDenom ((euclidCoords n).symm u))⁻¹ by
            funext u; rw [cayleyAmbient_castSucc, div_eq_mul_inv]]
          exact ((differentiableAt_const _).mul (hz j)).mul hDinv) i
  exact ((PiLp.continuousLinearEquiv 2 ℝ
    (fun _ : Fin (n + 1) ↦ ℂ)).symm.differentiableAt (x := _)).comp v hpi

private theorem fderiv_cayleyAmbient_comp_apply (p : CRHeisenberg n)
    (w : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    let v := euclidCoords n p
    let z := p.horiz
    let D := cayleyDenom p
    let dD : ℂ := ((2 * ∑ j : Fin n,
      ((z j).re * w (coordIdxEquiv n (Sum.inl (Sum.inl j))) +
        (z j).im * w (coordIdxEquiv n (Sum.inl (Sum.inr j)))) : ℝ) : ℂ) -
      Complex.I * (w (coordIdxEquiv n (Sum.inr ())) : ℂ)
    (∀ j : Fin n,
      fderiv ℝ (cayleyAmbient (n := n) ∘ (euclidCoords n).symm) v w j.castSucc =
        (2 * (⟨w (coordIdxEquiv n (Sum.inl (Sum.inl j))),
          w (coordIdxEquiv n (Sum.inl (Sum.inr j)))⟩ : ℂ) * D - 2 * z j * dD) / D ^ 2) ∧
    (fderiv ℝ (cayleyAmbient (n := n) ∘ (euclidCoords n).symm) v w (Fin.last n) =
        -2 * dD / D ^ 2) := by
  intro v z D dD
  set Φ := cayleyAmbient (n := n) ∘ (euclidCoords n).symm
  let γ : ℝ → EuclideanSpace ℝ (Fin (2 * n + 1)) := fun s ↦ v + s • w
  have h0 : v = γ 0 := by simp [γ]
  have hcomp_deriv : HasDerivAt (Φ ∘ γ) (fderiv ℝ Φ v w) 0 :=
    (differentiable_cayleyAmbient_comp_euclidCoords_symm n v).hasFDerivAt.comp_hasDerivAt_of_eq 0
      (by simpa [γ] using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add v) h0
  let dx (j : Fin n) := w (coordIdxEquiv n (Sum.inl (Sum.inl j)))
  let dy (j : Fin n) := w (coordIdxEquiv n (Sum.inl (Sum.inr j)))
  let dt := w (coordIdxEquiv n (Sum.inr ()))
  have hγ_re : ∀ j s, (((euclidCoords n).symm (γ s)).horiz j).re = (z j).re + s * dx j :=
    fun j s ↦ by simp [γ, v, z, dx]
  have hγ_im : ∀ j s, (((euclidCoords n).symm (γ s)).horiz j).im = (z j).im + s * dy j :=
    fun j s ↦ by simp [γ, v, z, dy]
  have hγ_z : ∀ j : Fin n, HasDerivAt
      (fun s : ℝ ↦ ((euclidCoords n).symm (γ s)).horiz j) ⟨dx j, dy j⟩ 0 := fun j ↦ by
    rw [show (fun s : ℝ ↦ ((euclidCoords n).symm (γ s)).horiz j) =
        fun s : ℝ ↦ z j + (s : ℂ) * (⟨dx j, dy j⟩ : ℂ) by
      funext s; apply Complex.ext; · rw [hγ_re]; simp
      · rw [hγ_im]; simp]
    simpa using (Complex.ofRealCLM.hasDerivAt.mul_const (⟨dx j, dy j⟩ : ℂ)).const_add (z j)
  have hγ_D : HasDerivAt (fun s : ℝ ↦ cayleyDenom ((euclidCoords n).symm (γ s))) dD 0 := by
    have hns : HasDerivAt (fun s : ℝ ↦ ‖((euclidCoords n).symm (γ s)).horiz‖ ^ 2)
        (2 * ∑ j : Fin n, ((z j).re * dx j + (z j).im * dy j)) 0 := by
      rw [show (fun s : ℝ ↦ ‖((euclidCoords n).symm (γ s)).horiz‖ ^ 2) =
          fun s ↦ ∑ j : Fin n, (((z j).re + s * dx j) ^ 2 + ((z j).im + s * dy j) ^ 2) by
        funext s; rw [EuclideanSpace.norm_sq_eq]
        exact Finset.sum_congr rfl fun j _ ↦ by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hγ_re, hγ_im]; ring]
      simpa [Finset.mul_sum] using HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦ by
        have h1 : HasDerivAt (fun s : ℝ ↦ (z j).re + s * dx j) (dx j) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (dx j)).const_add (z j).re
        have h2 : HasDerivAt (fun s : ℝ ↦ (z j).im + s * dy j) (dy j) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (dy j)).const_add (z j).im
        convert (h1.pow 2).add (h2.pow 2) using 1; ring
    have hv1 : HasDerivAt (fun s : ℝ ↦ ((euclidCoords n).symm (γ s)).vert) dt 0 := by
      rw [show (fun s : ℝ ↦ ((euclidCoords n).symm (γ s)).vert) = fun s ↦ p.vert + s * dt by
        funext s; simp [γ, v, dt]]
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const dt).const_add p.vert
    exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 (hns.const_add 1)).sub
      ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hv1).const_mul Complex.I)
  have hD0 : cayleyDenom ((euclidCoords n).symm (γ 0)) = D := by simp [γ, v, D]
  have hDp_ne : cayleyDenom ((euclidCoords n).symm (γ 0)) ≠ 0 := hD0 ▸ cayleyDenom_ne_zero p
  refine ⟨fun j ↦ ((PiLp.hasFDerivAt_apply (𝕜 := ℝ) (p := 2) (Φ (γ 0)) j.castSucc).comp_hasDerivAt 0
    hcomp_deriv).unique ?_,
    ((PiLp.hasFDerivAt_apply (𝕜 := ℝ) (p := 2) (Φ (γ 0)) (Fin.last n)).comp_hasDerivAt 0
      hcomp_deriv).unique ?_⟩
  · change HasDerivAt (fun s : ℝ ↦ (Φ (γ s)) j.castSucc) _ 0
    rw [show (fun s : ℝ ↦ (Φ (γ s)) j.castSucc) = fun s ↦
        (2 * ((euclidCoords n).symm (γ s)).horiz j) / cayleyDenom ((euclidCoords n).symm (γ s)) by
      funext s; simp [Φ]]
    convert ((hγ_z j).const_mul 2).div hγ_D hDp_ne using 1
    rw [hD0, ← h0]; simp [v, z, dx, dy]
  · change HasDerivAt (fun s : ℝ ↦ (Φ (γ s)) (Fin.last n)) _ 0
    rw [show (fun s : ℝ ↦ (Φ (γ s)) (Fin.last n)) =
        fun s ↦ (2 : ℂ) / cayleyDenom ((euclidCoords n).symm (γ s)) - 1 by
      funext s; exact cayleyAmbient_last_eq _]
    convert ((hasDerivAt_const (0 : ℝ) (2 : ℂ)).div hγ_D hDp_ne).sub_const 1 using 1; rw [hD0]; ring

/-- **Exact geometric Jacobian of the CR Cayley transform**: in Euclidean coordinates
`euclidCoords n : CRHeisenberg n ≃ₜ EuclideanSpace ℝ (Fin (2 * n + 1))`, the
$(2n+1)$-dimensional Jacobian `normDet` of `cayleyAmbient ∘ (euclidCoords n).symm` at
`euclidCoords n p` is $2^{2n + 1} / \varrho(p)^{n + 1}$. -/
theorem normDet_fderiv_cayleyAmbient_comp_euclidCoords_symm (p : CRHeisenberg n) :
    (fderiv ℝ (cayleyAmbient (n := n) ∘ (euclidCoords n).symm) (euclidCoords n p)).normDet =
      cayleyJacobian p := by
  set Φ := cayleyAmbient (n := n) ∘ (euclidCoords n).symm
  set v := euclidCoords n p; set z := p.horiz; set D := cayleyDenom p; set ϱ := cayleyRho p
  have hD : D ≠ 0 := cayleyDenom_ne_zero p
  have hDstar : star D ≠ 0 := star_ne_zero.mpr hD
  have hϱ_pos : 0 < ϱ := cayleyRho_pos p
  have hϱ_ne : (ϱ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hϱ_pos.ne'
  have hD_mul_star : D * star D = (ϱ : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, normSq_cayleyDenom]
  have hD2 : (D ^ 2 * star D ^ 2 : ℂ) = (ϱ : ℂ) ^ 2 := by rw [← mul_pow, hD_mul_star]
  have hD_add_star : D + star D = ((2 * (1 + ‖z‖ ^ 2) : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [D, z, -Complex.ofReal_pow]; ring
  have hnz_sum : ((‖z‖ ^ 2 : ℝ) : ℂ) = ∑ m : Fin n, z m * star (z m) := by
    rw [EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  set L : EuclideanSpace ℝ (Fin (2 * n + 1)) →ₗ[ℝ] EuclideanSpace ℂ (Fin (n + 1)) :=
    (fderiv ℝ Φ v).toLinearMap
  let bFin := EuclideanSpace.basisFun (Fin (2 * n + 1)) ℝ
  let b : OrthonormalBasis ((Fin n ⊕ Fin n) ⊕ Unit) ℝ (EuclideanSpace ℝ (Fin (2 * n + 1))) :=
    bFin.reindex (coordIdxEquiv n).symm
  have hb_apply : ∀ idx i, b idx i = if i = coordIdxEquiv n idx then 1 else 0 := fun idx i ↦ by
    simp [b, bFin, EuclideanSpace.basisFun_apply, PiLp.single_apply]
  let idxRe (j : Fin n) := coordIdxEquiv n (Sum.inl (Sum.inl j))
  let idxIm (j : Fin n) := coordIdxEquiv n (Sum.inl (Sum.inr j))
  let idxT := coordIdxEquiv n (Sum.inr ())
  have hidxT : idxT = Fin.last (2 * n) := coordIdxEquiv_inr n
  let coordL (i : Fin (2 * n + 1)) : EuclideanSpace ℝ (Fin (2 * n + 1)) →ₗ[ℝ] ℝ :=
    (LinearMap.proj (R := ℝ) (φ := fun _ : Fin (2 * n + 1) ↦ ℝ) i).comp
      (WithLp.linearEquiv 2 ℝ (Fin (2 * n + 1) → ℝ)).toLinearMap
  let A₁ : EuclideanSpace ℝ (Fin (2 * n + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (2 * n + 1)) :=
    LinearMap.id + LinearMap.toSpanSingleton ℝ _ (b (Sum.inr ())) ∘ₗ
      (∑ j : Fin n, ((2 * (z j).im) • coordL (idxRe j) + (-2 * (z j).re) • coordL (idxIm j)))
  let lam : Fin n → ℂ := fun j ↦ -Complex.I * z j / star D
  let corr : EuclideanSpace ℝ (Fin (2 * n + 1)) :=
    ∑ j : Fin n, ((lam j).re • b (Sum.inl (Sum.inl j)) + (lam j).im • b (Sum.inl (Sum.inr j)))
  let A₂ : EuclideanSpace ℝ (Fin (2 * n + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (2 * n + 1)) :=
    LinearMap.id - LinearMap.toSpanSingleton ℝ _ corr ∘ₗ coordL idxT
  have hA₁_re : ∀ j : Fin n, A₁ (b (Sum.inl (Sum.inl j))) =
      b (Sum.inl (Sum.inl j)) + (2 * (z j).im) • b (Sum.inr ()) := fun j ↦ by
    simp only [A₁, coordL, LinearMap.add_apply, LinearMap.id_apply, LinearMap.comp_apply,
      LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
      LinearMap.toSpanSingleton_apply]
    congr 2; rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [idxRe, idxIm, hb_apply, hkj])
      fun hj ↦ absurd (Finset.mem_univ j) hj]
    simp [idxRe, idxIm, hb_apply]
  have hA₁_im : ∀ j : Fin n, A₁ (b (Sum.inl (Sum.inr j))) =
      b (Sum.inl (Sum.inr j)) + (-2 * (z j).re) • b (Sum.inr ()) := fun j ↦ by
    simp only [A₁, coordL, LinearMap.add_apply, LinearMap.id_apply, LinearMap.comp_apply,
      LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
      LinearMap.toSpanSingleton_apply]
    congr 2; rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [idxRe, idxIm, hb_apply, hkj])
      fun hj ↦ absurd (Finset.mem_univ j) hj]
    simp [idxRe, idxIm, hb_apply]
  have hA₁_T : A₁ (b (Sum.inr ())) = b (Sum.inr ()) := by simp [A₁, coordL, idxRe, idxIm, hb_apply]
  have hA₂_re : ∀ j : Fin n, A₂ (b (Sum.inl (Sum.inl j))) = b (Sum.inl (Sum.inl j)) := fun j ↦ by
    simp [A₂, coordL, idxT, hb_apply]
  have hA₂_im : ∀ j : Fin n, A₂ (b (Sum.inl (Sum.inr j))) = b (Sum.inl (Sum.inr j)) := fun j ↦ by
    simp [A₂, coordL, idxT, hb_apply]
  have hA₂_T : A₂ (b (Sum.inr ())) = b (Sum.inr ()) - corr := by simp [A₂, coordL, idxT, hb_apply]
  have hdetA₁ : LinearMap.det A₁ = 1 := by
    rw [← LinearMap.det_toMatrix bFin.toBasis, Matrix.det_of_isLowerTriangular _ fun i j hij ↦ by
      have hij' : i < j := hij; rw [LinearMap.toMatrix_apply]; change (A₁ (bFin j)) i = 0
      have hiT : i ≠ coordIdxEquiv n (Sum.inr ()) := by
        rw [show coordIdxEquiv n (Sum.inr ()) = Fin.last (2 * n) from hidxT]
        exact (hij'.trans_le (Fin.le_last _)).ne
      simp [A₁, coordL, bFin, EuclideanSpace.basisFun_apply, hb_apply, hij'.ne, hiT]]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    rw [LinearMap.toMatrix_apply]; change (A₁ (bFin i)) i = 1
    by_cases hi : i = idxT
    · subst hi; simp [A₁, coordL, bFin, EuclideanSpace.basisFun_apply, idxRe, idxIm, idxT]
    · have hi' : i ≠ coordIdxEquiv n (Sum.inr ()) := hi
      simp [A₁, coordL, bFin, EuclideanSpace.basisFun_apply, hb_apply, hi']
  have hdetA₂ : LinearMap.det A₂ = 1 := by
    rw [← LinearMap.det_toMatrix bFin.toBasis, Matrix.det_of_isUpperTriangular fun i j hij ↦ by
      have hij' : j < i := hij; rw [LinearMap.toMatrix_apply]; change (A₂ (bFin j)) i = 0
      have hjT : j ≠ idxT := by rw [hidxT]; exact (hij'.trans_le (Fin.le_last _)).ne
      simp [A₂, coordL, bFin, EuclideanSpace.basisFun_apply, hij'.ne', hjT]]
    have hcorrT : corr idxT = 0 := by simp [corr, idxT, hb_apply]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    rw [LinearMap.toMatrix_apply]; change (A₂ (bFin i)) i = 1
    by_cases hi : i = idxT
    · subst hi; simp [A₂, coordL, bFin, EuclideanSpace.basisFun_apply, hcorrT]
    · simp [A₂, coordL, bFin, EuclideanSpace.basisFun_apply, hi]
  let W : Fin n → EuclideanSpace ℂ (Fin (n + 1)) := fun j ↦ L (A₁ (b (Sum.inl (Sum.inl j))))
  let TΦ : EuclideanSpace ℂ (Fin (n + 1)) := L (A₁ (b (Sum.inr ())))
  have hW_eval : ∀ j : Fin n,
      (∀ k : Fin n, W j k.castSucc =
        ((if k = j then (2 : ℂ) * D else 0) - 4 * z k * star (z j)) / D ^ 2) ∧
      W j (Fin.last n) = -4 * star (z j) / D ^ 2 := fun j ↦ by
    have hpair := fderiv_cayleyAmbient_comp_apply p (A₁ (b (Sum.inl (Sum.inl j))))
    have hre : ∀ k, A₁ (b (Sum.inl (Sum.inl j))) (idxRe k) = if k = j then 1 else 0 := fun k ↦ by
      rw [hA₁_re]; simp [idxRe, hb_apply]
    have him : ∀ k, A₁ (b (Sum.inl (Sum.inl j))) (idxIm k) = 0 := fun k ↦ by
      rw [hA₁_re]; simp [idxIm, hb_apply]
    have hvt : A₁ (b (Sum.inl (Sum.inl j))) idxT = 2 * (z j).im := by
      rw [hA₁_re]; simp [idxT, hb_apply]
    have hdD : ((2 * ∑ k : Fin n, ((z k).re * A₁ (b (Sum.inl (Sum.inl j))) (idxRe k) +
        (z k).im * A₁ (b (Sum.inl (Sum.inl j))) (idxIm k)) : ℝ) : ℂ) -
        Complex.I * (A₁ (b (Sum.inl (Sum.inl j))) idxT : ℂ) = 2 * star (z j) := by
      simp_rw [hre, him, hvt, mul_zero, add_zero, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      apply Complex.ext <;> simp
    refine ⟨fun k ↦ ?_, ?_⟩
    · have hk := hpair.1 k; dsimp only at hk; change W j k.castSucc = _ at hk
      rw [hk, hdD, hre k, him k]
      by_cases hkj : k = j
      · subst hkj; simp only [ite_true]
        change (2 * (1 : ℂ) * D - 2 * z k * (2 * star (z k))) / D ^ 2 = _; ring
      · simp only [hkj, ite_false]
        change (2 * (0 : ℂ) * D - 2 * z k * (2 * star (z j))) / D ^ 2 = _; ring
    · have hl := hpair.2; dsimp only at hl; change W j (Fin.last n) = _ at hl; rw [hl, hdD]; ring
  have hY_eq : ∀ j : Fin n, L (A₁ (b (Sum.inl (Sum.inr j)))) = Complex.I • W j := fun j ↦ by
    have hpair := fderiv_cayleyAmbient_comp_apply p (A₁ (b (Sum.inl (Sum.inr j))))
    have hre : ∀ k, A₁ (b (Sum.inl (Sum.inr j))) (idxRe k) = 0 := fun k ↦ by
      rw [hA₁_im]; simp [idxRe, hb_apply]
    have him : ∀ k, A₁ (b (Sum.inl (Sum.inr j))) (idxIm k) = if k = j then 1 else 0 := fun k ↦ by
      rw [hA₁_im]; simp [idxIm, hb_apply]
    have hvt : A₁ (b (Sum.inl (Sum.inr j))) idxT = -2 * (z j).re := by
      rw [hA₁_im]; simp [idxT, hb_apply]
    have hdD : ((2 * ∑ k : Fin n, ((z k).re * A₁ (b (Sum.inl (Sum.inr j))) (idxRe k) +
        (z k).im * A₁ (b (Sum.inl (Sum.inr j))) (idxIm k)) : ℝ) : ℂ) -
        Complex.I * (A₁ (b (Sum.inl (Sum.inr j))) idxT : ℂ) = 2 * Complex.I * star (z j) := by
      simp_rw [hre, him, hvt, mul_zero, zero_add, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      apply Complex.ext <;> simp
    ext i; refine Fin.lastCases ?_ (fun k ↦ ?_) i
    · have hl := hpair.2; dsimp only at hl
      change L (A₁ (b (Sum.inl (Sum.inr j)))) (Fin.last n) = _ at hl
      rw [hl, hdD, PiLp.smul_apply, (hW_eval j).2, smul_eq_mul]; ring
    · have hk := hpair.1 k; dsimp only at hk
      change L (A₁ (b (Sum.inl (Sum.inr j)))) k.castSucc = _ at hk
      rw [hk, hdD, hre k, him k, PiLp.smul_apply, (hW_eval j).1 k, smul_eq_mul]
      by_cases hkj : k = j
      · subst hkj; simp only [ite_true]
        change (2 * Complex.I * D - 2 * z k * (2 * Complex.I * star (z k))) / D ^ 2 = _; ring
      · simp only [hkj, ite_false]
        change (2 * (0 : ℂ) * D - 2 * z k * (2 * Complex.I * star (z j))) / D ^ 2 = _; ring
  have hT_eval : (∀ k : Fin n, TΦ k.castSucc = 2 * Complex.I * z k / D ^ 2) ∧
      TΦ (Fin.last n) = 2 * Complex.I / D ^ 2 := by
    have hpair := fderiv_cayleyAmbient_comp_apply p (A₁ (b (Sum.inr ())))
    have hre : ∀ k, A₁ (b (Sum.inr ())) (idxRe k) = 0 := fun k ↦ by
      rw [hA₁_T]; simp [idxRe, hb_apply]
    have him : ∀ k, A₁ (b (Sum.inr ())) (idxIm k) = 0 := fun k ↦ by
      rw [hA₁_T]; simp [idxIm, hb_apply]
    have hvt : A₁ (b (Sum.inr ())) idxT = 1 := by rw [hA₁_T]; simp [idxT, hb_apply]
    have hdD : ((2 * ∑ k : Fin n, ((z k).re * A₁ (b (Sum.inr ())) (idxRe k) +
        (z k).im * A₁ (b (Sum.inr ())) (idxIm k)) : ℝ) : ℂ) -
        Complex.I * (A₁ (b (Sum.inr ())) idxT : ℂ) = -Complex.I := by simp [hre, him, hvt]
    refine ⟨fun k ↦ ?_, ?_⟩
    · have hk := hpair.1 k; dsimp only at hk; change TΦ k.castSucc = _ at hk
      rw [hk, hdD, hre k, him k]; change (2 * (0 : ℂ) * D - 2 * z k * -Complex.I) / D ^ 2 = _; ring
    · have hl := hpair.2; dsimp only at hl; change TΦ (Fin.last n) = _ at hl; rw [hl, hdD]; ring
  have hWW : ∀ j k : Fin n, inner ℂ (W j) (W k) = if k = j then (4 / ϱ : ℝ) else 0 := fun j k ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_castSucc]
    simp_rw [RCLike.inner_apply, (hW_eval j).1, (hW_eval k).1, (hW_eval j).2, (hW_eval k).2]
    have hterm : ∀ m : Fin n,
        (((if m = k then 2 * D else 0) - 4 * z m * star (z k)) / D ^ 2) *
          (starRingEnd ℂ) ((((if m = j then 2 * D else 0) - 4 * z m * star (z j)) / D ^ 2)) =
        (((if m = k then 2 * D else 0) * star (if m = j then 2 * D else 0) -
          (if m = k then 2 * D else 0) * (4 * star (z m) * z j) -
          (4 * z m * star (z k)) * star (if m = j then 2 * D else 0) +
          16 * (z m * star (z m)) * z j * star (z k)) / (ϱ : ℂ) ^ 2) := fun m ↦ by
      rw [← Complex.star_def, star_div₀, star_sub, star_mul', star_mul', star_pow, star_star,
        show star (4 : ℂ) = 4 by norm_num, div_mul_div_comm, hD2]; congr 1; ring
    have hlast : (-4 * star (z k) / D ^ 2) * (starRingEnd ℂ) (-4 * star (z j) / D ^ 2) =
        16 * z j * star (z k) / (ϱ : ℂ) ^ 2 := by
      rw [← Complex.star_def, star_div₀, star_mul', star_neg, star_pow, star_star,
        show star (4 : ℂ) = 4 by norm_num, div_mul_div_comm, hD2]; congr 1; ring
    simp_rw [hterm, hlast, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← add_div]
    have hs1 : ∑ m : Fin n, (if m = k then 2 * D else 0) * star (if m = j then 2 * D else 0) =
        if k = j then 4 * (ϱ : ℂ) else 0 := by
      rw [Finset.sum_eq_single k (fun _ _ h ↦ by simp [h]) fun h ↦ absurd (Finset.mem_univ k) h]
      by_cases hkj : k = j
      · subst hkj; simp only [ite_true, star_mul', show star (2 : ℂ) = 2 by norm_num]
        linear_combination 4 * hD_mul_star
      · simp [hkj]
    have hs2 : ∑ m : Fin n, (if m = k then 2 * D else 0) * (4 * star (z m) * z j) =
        8 * D * z j * star (z k) := by simp [Finset.sum_ite_eq']; ring
    have hs3 : ∑ m : Fin n, (4 * z m * star (z k)) * star (if m = j then 2 * D else 0) =
        8 * star D * z j * star (z k) := by
      rw [Finset.sum_eq_single j (fun _ _ h ↦ by simp [h]) fun h ↦ absurd (Finset.mem_univ j) h]
      simp [star_mul']; ring
    have hs4 : ∑ m : Fin n, 16 * (z m * star (z m)) * z j * star (z k) =
        16 * ((‖z‖ ^ 2 : ℝ) : ℂ) * z j * star (z k) := by
      rw [hnz_sum, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    rw [hs1, hs2, hs3, hs4]
    have hnum : (if k = j then 4 * (ϱ : ℂ) else 0) - 8 * D * z j * star (z k) -
        8 * star D * z j * star (z k) + 16 * ((‖z‖ ^ 2 : ℝ) : ℂ) * z j * star (z k) +
        16 * z j * star (z k) = if k = j then 4 * (ϱ : ℂ) else 0 := by
      have hc : -(8 : ℂ) * (D + star D) * z j * star (z k) +
          16 * ((‖z‖ ^ 2 : ℝ) : ℂ) * z j * star (z k) + 16 * z j * star (z k) = 0 := by
        rw [hD_add_star]; push_cast; ring
      linear_combination hc
    rw [hnum]; by_cases hkj : k = j
    · subst hkj; simp only [ite_true]; push_cast; field_simp [hϱ_ne]
    · simp [hkj]
  have hWT : ∀ j : Fin n, inner ℂ (W j) TΦ = (4 / ϱ : ℝ) * lam j := fun j ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_castSucc]
    simp_rw [RCLike.inner_apply, (hW_eval j).1, (hW_eval j).2, hT_eval.1, hT_eval.2]
    have hterm : ∀ m : Fin n, (2 * Complex.I * z m / D ^ 2) *
        (starRingEnd ℂ) ((((if m = j then 2 * D else 0) - 4 * z m * star (z j)) / D ^ 2)) =
        (2 * Complex.I * z m * star (if m = j then 2 * D else 0) -
          8 * Complex.I * (z m * star (z m)) * z j) / (ϱ : ℂ) ^ 2 := fun m ↦ by
      rw [← Complex.star_def, star_div₀, star_sub, star_mul', star_mul', star_pow, star_star,
        show star (4 : ℂ) = 4 by norm_num, div_mul_div_comm, hD2]; congr 1; ring
    have hlast : (2 * Complex.I / D ^ 2) * (starRingEnd ℂ) (-4 * star (z j) / D ^ 2) =
        -8 * Complex.I * z j / (ϱ : ℂ) ^ 2 := by
      rw [← Complex.star_def, star_div₀, star_mul', star_neg, star_pow, star_star,
        show star (4 : ℂ) = 4 by norm_num, div_mul_div_comm, hD2]; congr 1; ring
    simp_rw [hterm, hlast, ← Finset.sum_div, Finset.sum_sub_distrib, ← add_div]
    have hs1 : ∑ m : Fin n, 2 * Complex.I * z m * star (if m = j then 2 * D else 0) =
        4 * Complex.I * star D * z j := by
      rw [Finset.sum_eq_single j (fun _ _ h ↦ by simp [h]) fun h ↦ absurd (Finset.mem_univ j) h]
      simp [star_mul']; ring
    have hs2 : ∑ m : Fin n, 8 * Complex.I * (z m * star (z m)) * z j =
        8 * Complex.I * ((‖z‖ ^ 2 : ℝ) : ℂ) * z j := by
      rw [hnz_sum, Finset.mul_sum, Finset.sum_mul]
    rw [hs1, hs2]
    have hnum : 4 * Complex.I * star D * z j - 8 * Complex.I * ((‖z‖ ^ 2 : ℝ) : ℂ) * z j +
        -8 * Complex.I * z j = -4 * Complex.I * z j * D := by
      have hd : star D - ((2 * (1 + ‖z‖ ^ 2) : ℝ) : ℂ) = -D := by linear_combination hD_add_star
      calc _ = 4 * Complex.I * z j * (star D - ((2 * (1 + ‖z‖ ^ 2) : ℝ) : ℂ)) := by push_cast; ring
        _ = 4 * Complex.I * z j * (-D) := by rw [hd]
        _ = _ := by ring
    rw [hnum]; dsimp only [lam]; push_cast; rw [← hD_mul_star]; field_simp [hD, hDstar, hϱ_ne]
  have hTT : ‖TΦ‖ ^ 2 = 4 * (‖z‖ ^ 2 + 1) / ϱ ^ 2 := by
    have hD4 : ‖D‖ ^ 4 = ϱ ^ 2 := by
      rw [norm_cayleyDenom, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt hϱ_pos.le]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
    simp_rw [hT_eval.1, hT_eval.2, norm_div, norm_mul, norm_pow, show ‖(2 : ℂ)‖ = 2 by norm_num,
      Complex.norm_I, mul_one, div_pow, mul_pow, ← pow_mul, show 2 * 2 = 4 by rfl, hD4]
    rw [← Finset.sum_div, ← Finset.mul_sum, EuclideanSpace.norm_sq_eq, ← add_div]; ring
  let M : EuclideanSpace ℝ (Fin (2 * n + 1)) →ₗ[ℝ] EuclideanSpace ℂ (Fin (n + 1)) :=
    L ∘ₗ (A₁ ∘ₗ A₂)
  let V₀ : EuclideanSpace ℂ (Fin (n + 1)) := TΦ - ∑ j : Fin n, lam j • W j
  have hM_re : ∀ j : Fin n, M (b (Sum.inl (Sum.inl j))) = W j := fun j ↦ by simp [M, hA₂_re, W]
  have hM_im : ∀ j : Fin n, M (b (Sum.inl (Sum.inr j))) = Complex.I • W j := fun j ↦ by
    simp [M, hA₂_im, hY_eq]
  have hM_vert : M (b (Sum.inr ())) = V₀ := by
    have hsum : ∀ j : Fin n, (lam j).re • W j + (lam j).im • (Complex.I • W j) = lam j • W j :=
      fun j ↦ by
        ext i; simp only [PiLp.add_apply, PiLp.smul_apply, Complex.real_smul, smul_eq_mul]
        calc _ = (((lam j).re : ℂ) + ((lam j).im : ℂ) * Complex.I) * W j i := by ring
          _ = lam j * W j i := by rw [Complex.re_add_im]
    simp only [M, LinearMap.comp_apply, hA₂_T, map_sub, corr, map_sum, map_add, map_smul,
      W, TΦ, hY_eq, hsum, V₀]
  have hV₀_orth : ∀ j : Fin n, inner ℂ (W j) V₀ = 0 := fun j ↦ by
    simp only [V₀, inner_sub_right, inner_sum, inner_smul_right, hWT, hWW]
    rw [Finset.sum_eq_single j (fun _ _ h ↦ by simp [h]) fun h ↦ absurd (Finset.mem_univ j) h]
    simp; ring
  have hV₀_norm_sq : ‖V₀‖ ^ 2 = 4 / ϱ ^ 2 := by
    have hsum_lam : ∑ j : Fin n, ‖lam j‖ ^ 2 = ‖z‖ ^ 2 / ϱ := by
      rw [EuclideanSpace.norm_sq_eq, Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [show lam j = -Complex.I * z j / star D from rfl, norm_div, norm_mul, norm_neg,
          Complex.norm_I, one_mul, norm_star, norm_cayleyDenom, div_pow, Real.sq_sqrt hϱ_pos.le]
    apply Complex.ofReal_injective
    rw [show ((‖V₀‖ ^ 2 : ℝ) : ℂ) = inner ℂ V₀ V₀ by
      rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ) V₀]; push_cast; rfl]
    have h2 : inner ℂ V₀ V₀ = inner ℂ TΦ V₀ := by
      rw [show inner ℂ V₀ V₀ = inner ℂ TΦ V₀ - inner ℂ (∑ j : Fin n, lam j • W j) V₀ from
        inner_sub_left TΦ _ V₀, sum_inner,
        Finset.sum_eq_zero fun j _ ↦ by rw [inner_smul_left, hV₀_orth j, mul_zero], sub_zero]
    rw [h2, show inner ℂ TΦ V₀ = inner ℂ TΦ TΦ - inner ℂ TΦ (∑ j : Fin n, lam j • W j) from
      inner_sub_right TΦ TΦ _, inner_sum,
      show inner ℂ TΦ TΦ = ((‖TΦ‖ ^ 2 : ℝ) : ℂ) by
        rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ) TΦ]; push_cast; rfl, hTT,
      show ∑ j : Fin n, inner ℂ TΦ (lam j • W j) = (((4 / ϱ) * (‖z‖ ^ 2 / ϱ) : ℝ) : ℂ) by
        rw [← hsum_lam, Finset.mul_sum, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [inner_smul_right, ← inner_conj_symm TΦ (W j), hWT j, map_mul, Complex.conj_ofReal,
          Complex.ofReal_mul, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]; ring]
    push_cast; ring
  let diagVal : (Fin n ⊕ Fin n) ⊕ Unit → ℝ := fun idx ↦ match idx with
    | Sum.inl _ => 4 / ϱ
    | Sum.inr () => 4 / ϱ ^ 2
  have hreal_inner : ∀ u₁ u₂ : EuclideanSpace ℂ (Fin (n + 1)),
      inner ℝ u₁ u₂ = (inner ℂ u₁ u₂).re := fun u₁ u₂ ↦ by
    rw [PiLp.inner_apply, PiLp.inner_apply, Complex.re_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ rfl
  have hgram : Matrix.gram ℝ (fun idx ↦ M (b idx)) = Matrix.diagonal diagVal := by
    ext idx₁ idx₂; rw [Matrix.gram_apply, Matrix.diagonal_apply, hreal_inner]
    rcases idx₁ with (j₁ | j₁) | ⟨⟩ <;> rcases idx₂ with (j₂ | j₂) | ⟨⟩
    · rw [hM_re, hM_re, hWW]; by_cases h : j₁ = j₂ <;> simp [diagVal, h, eq_comm]
    · rw [hM_re, hM_im, inner_smul_right, hWW]; by_cases h : j₂ = j₁ <;> simp [diagVal, h]
    · rw [hM_re, hM_vert, hV₀_orth]; simp [diagVal]
    · rw [hM_im, hM_re, inner_smul_left, hWW]; by_cases h : j₂ = j₁ <;> simp [diagVal, h]
    · rw [hM_im, hM_im, inner_smul_left, inner_smul_right, hWW]
      by_cases h : j₁ = j₂ <;> simp [diagVal, h, eq_comm]
    · rw [hM_im, hM_vert, inner_smul_left, hV₀_orth]; simp [diagVal]
    · rw [hM_vert, hM_re, ← inner_conj_symm, hV₀_orth]; simp [diagVal]
    · rw [hM_vert, hM_im, ← inner_conj_symm, inner_smul_left, hV₀_orth]; simp [diagVal]
    · rw [hM_vert, ← hreal_inner, real_inner_self_eq_norm_sq, hV₀_norm_sq]; simp [diagVal]
  have hM_normDet : M.normDet = cayleyJacobian p := by
    refine (sq_eq_sq₀ M.normDet_nonneg (cayleyJacobian_pos p).le).mp ?_
    have h1 := M.normDet_sq_eq_det_gram b
    simp only [RCLike.ofReal_real_eq_id, id, hgram, Matrix.det_diagonal] at h1
    rw [h1, Fintype.prod_sum_type, Fintype.prod_sum_type, Finset.prod_const, Finset.prod_const]
    simp only [Finset.card_univ, Fintype.card_fin, Fintype.card_unit, pow_one, cayleyJacobian,
      show (4 : ℝ) = 2 ^ 2 by norm_num, div_pow, ← pow_mul, show p.cayleyRho = ϱ from rfl]
    field_simp [hϱ_pos.ne']
    rw [← pow_mul, ← pow_add, show (2 * n + 1) * 2 = 2 * n * 2 + 2 by ring,
      show (n + 1) * 2 = n * 2 + 2 by ring]
    ring
  have hcomp := LinearMap.normDet_comp_of_finrank_eq (A₁ ∘ₗ A₂) L rfl
  change M.normDet = L.normDet * (A₁ ∘ₗ A₂).normDet at hcomp
  rw [LinearMap.normDet_eq_abs_det, LinearMap.det_comp, hdetA₁, hdetA₂, mul_one, abs_one,
    mul_one] at hcomp
  exact hcomp.symm.trans hM_normDet

private theorem injective_fderiv_cayleyAmbient_comp_euclidCoords_symm
    (v : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    Function.Injective (fderiv ℝ (cayleyAmbient (n := n) ∘ (euclidCoords n).symm) v) := by
  have hnd : (fderiv ℝ (cayleyAmbient (n := n) ∘ (euclidCoords n).symm) v).normDet ≠ 0 := by
    conv_lhs => rw [← (euclidCoords n).apply_symm_apply v]
    rw [normDet_fderiv_cayleyAmbient_comp_euclidCoords_symm]; exact (cayleyJacobian_pos _).ne'
  change Function.Injective
    (fderiv ℝ (cayleyAmbient (n := n) ∘ (euclidCoords n).symm) v).toLinearMap
  rw [← LinearMap.ker_eq_bot]
  exact not_ne_iff.mp fun h ↦ hnd (LinearMap.normDet_eq_zero_iff_ker_ne_bot.mpr h)

private theorem finrank_real_euclideanSpace_complex (m : ℕ) :
    Module.finrank ℝ (EuclideanSpace ℂ (Fin m)) = 2 * m := by
  have h := Module.finrank_mul_finrank ℝ ℂ (EuclideanSpace ℂ (Fin m))
  rw [Complex.finrank_real_complex, finrank_euclideanSpace_fin] at h; exact h.symm

private theorem sphere_ae_eq_range_cayleyPhi (n : ℕ) :
    (Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 :
      Set (EuclideanSpace ℂ (Fin (n + 1)))) =ᵐ[μHE[2 * n + 1]]
      Set.range (cayleyAmbient (n := n) ∘ (euclidCoords n).symm) := by
  have hnull : μHE[2 * n + 1] ({(southPole n : EuclideanSpace ℂ (Fin (n + 1)))} : Set _) = 0 := by
    rw [Measure.euclideanHausdorffMeasure_def, FunLike.coe_smul, Pi.smul_apply,
      (Measure.nullSingletonClass_hausdorff (EuclideanSpace ℂ (Fin (n + 1)))
        (d := (2 * n + 1 : ℕ)) (by positivity)).measure_singleton, smul_zero]
  rw [Set.range_comp, Homeomorph.range_coe, Set.image_univ, range_cayleyAmbient,
    Filter.eventuallyEqSet_iff]
  have hcompl : ∀ᵐ ξ ∂(μHE[2 * n + 1] : Measure (EuclideanSpace ℂ (Fin (n + 1)))),
      ξ ≠ (southPole n : EuclideanSpace ℂ (Fin (n + 1))) := by rw [ae_iff]; simpa using hnull
  filter_upwards [hcompl] with ξ hξ; simp [hξ]

private theorem continuous_cayleyJacobian (n : ℕ) :
    Continuous (cayleyJacobian (n := n)) :=
  continuous_const.div
    (((((continuous_const.add (continuous_horiz.norm.pow 2)).pow 2).add
      (continuous_vert.pow 2))).pow (n + 1))
    fun p ↦ pow_ne_zero _ (cayleyRho_pos p).ne'

private theorem measurableEmbedding_cayleyTransform (n : ℕ) :
    MeasurableEmbedding (cayleyTransform (n := n)) := by
  have hca_cont : Continuous (cayleyAmbient (n := n)) :=
    ((continuous_iff_continuousAt.mpr fun v ↦
      (differentiable_cayleyAmbient_comp_euclidCoords_symm n v).continuousAt).comp
      (euclidCoords n).continuous).congr fun p ↦ by simp
  have hC_cont : Continuous (cayleyTransform (n := n)) :=
    hca_cont.subtype_mk fun p ↦ mem_sphere_zero_iff_norm.mpr (norm_cayleyAmbient p)
  have h_emb : MeasurableEmbedding (cayleyTransform (n := n) ∘ (euclidCoords n).symm) :=
    (hC_cont.comp (euclidCoords n).symm.continuous).measurableEmbedding
      (cayleyTransform_injective.comp (euclidCoords n).symm.injective)
  rw [show cayleyTransform (n := n) = (cayleyTransform (n := n) ∘ (euclidCoords n).symm) ∘
    euclidCoords n by funext p; simp]
  exact h_emb.comp (euclidCoords n).measurableEmbedding

/-- **Pushforward measure identity for the CR Cayley transform**: pushing forward the
Jacobian-weighted Haar measure `cayleyJacobian · haarMeasure` along `cayleyTransform` equals
Mathlib's surface measure `(volume : Measure (EuclideanSpace ℂ (Fin (n + 1)))).toSphere`. -/
theorem map_cayleyTransform_withDensity_haarMeasure (n : ℕ) :
    Measure.map (cayleyTransform (n := n))
        ((HomogeneousGroup.haarMeasure (CRHeisenberg n)).withDensity
          fun p ↦ ENNReal.ofReal (cayleyJacobian p)) =
      (volume : Measure (EuclideanSpace ℂ (Fin (n + 1)))).toSphere := by
  let E := EuclideanSpace ℂ (Fin (n + 1))
  let Φ : EuclideanSpace ℝ (Fin (2 * n + 1)) → E := cayleyAmbient ∘ (euclidCoords n).symm
  have hΦ_diff := differentiable_cayleyAmbient_comp_euclidCoords_symm n
  have hC_meas : Measurable (cayleyTransform (n := n)) :=
    (measurableEmbedding_cayleyTransform n).measurable
  have hsub := MeasurableEmbedding.subtype_coe
    (isClosed_sphere (x := (0 : E)) (ε := 1)).measurableSet
  have hcomap := TauCeti.euclideanHausdorffMeasure_restrict_sphere (E := E)
  rw [show Module.finrank ℝ E - 1 = 2 * n + 1 by
    rw [finrank_real_euclideanSpace_complex]; omega] at hcomap
  have hnd_eq : ∀ v, (fderiv ℝ Φ v).normDet = cayleyJacobian ((euclidCoords n).symm v) := fun v ↦ by
    conv_lhs => rw [← (euclidCoords n).apply_symm_apply v]
    exact normDet_fderiv_cayleyAmbient_comp_euclidCoords_symm _
  refine Measure.ext fun s hs ↦ ?_
  let sE : Set E := ((↑) : Metric.sphere (0 : E) 1 → E) '' s
  have hhs : MeasurableSet sE := hsub.measurableSet_image.mpr hs
  have hsub_s : sE ⊆ Metric.sphere (0 : E) 1 := by rintro _ ⟨ζ, _, rfl⟩; exact ζ.2
  have h1 : (volume : Measure E).toSphere s = μHE[2 * n + 1] sE := by
    have h := congrArg (fun μ ↦ μ sE) hcomap
    rw [Measure.restrict_apply hhs, Set.inter_eq_left.mpr hsub_s,
      Measure.map_apply hsub.measurable hhs, Set.preimage_image_eq s Subtype.val_injective] at h
    exact h.symm
  have h2 : μHE[2 * n + 1] sE =
      ∫⁻ v in Φ ⁻¹' sE, ENNReal.ofReal (cayleyJacobian ((euclidCoords n).symm v)) := by
    have hae : (sE : Set E) =ᵐ[μHE[2 * n + 1]] Φ '' (Φ ⁻¹' sE) := by
      rw [Set.image_preimage_eq_inter_range, Filter.eventuallyEqSet_iff]
      filter_upwards [Filter.eventuallyEqSet_iff.mp (sphere_ae_eq_range_cayleyPhi n)] with ξ hξ
      exact ⟨fun h ↦ ⟨h, hξ.mp (hsub_s h)⟩, fun ⟨h, _⟩ ↦ h⟩
    rw [measure_congr hae]
    have harea := TauCeti.lintegral_image_eq_lintegral_normDet_fderiv_mul (f := Φ) (s := Φ ⁻¹' sE)
      ((continuous_iff_continuousAt.mpr fun v ↦ (hΦ_diff v).continuousAt).measurable hhs)
      (fun v _ ↦ hΦ_diff v) (fun v _ ↦ injective_fderiv_cayleyAmbient_comp_euclidCoords_symm v)
      (cayleyAmbient_injective.comp (euclidCoords n).symm.injective).injOn (fun _ ↦ 1)
    simp only [finrank_euclideanSpace_fin, setLIntegral_const, one_mul, mul_one, hnd_eq] at harea
    exact harea
  rw [h1, h2, Measure.map_apply hC_meas hs, withDensity_apply _ (hC_meas hs),
    ← map_euclidCoords_symm_volume n,
    Measure.restrict_map (euclidCoords n).symm.measurable (hC_meas hs),
    ((euclidCoords n).symm.measurableEmbedding).lintegral_map]
  rw [show (euclidCoords n).symm ⁻¹' (cayleyTransform (n := n) ⁻¹' s) = Φ ⁻¹' sE by
    ext v; refine ⟨fun hv ↦ ⟨cayleyTransform ((euclidCoords n).symm v), hv, rfl⟩, ?_⟩
    rintro ⟨ζ, hζ, heq⟩; change cayleyTransform ((euclidCoords n).symm v) ∈ s
    have hζ' : cayleyTransform ((euclidCoords n).symm v) = ζ := Subtype.ext heq.symm
    rwa [hζ']]

/-- **Lebesgue integral change-of-variables formula** for the CR Cayley transform from the unit
sphere $S^{2n+1} \subset \mathbb{C}^{n+1}$ (with Mathlib's surface measure
`Measure.toSphere volume`) to `CRHeisenberg n` (with bi-invariant Haar measure):
$$\int_{S^{2n+1}} f(\zeta)\,d\sigma(\zeta)
  = \int_{\mathbb{H}^n} f(\mathcal{C}(p))\,J_{\mathcal{C}}(p)\,d\mu_{\mathbb{H}^n}(p).$$ -/
theorem lintegral_sphere_eq_lintegral_cayley
    (f : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 → ℝ≥0∞) :
    ∫⁻ ζ, f ζ ∂(volume : Measure (EuclideanSpace ℂ (Fin (n + 1)))).toSphere =
      ∫⁻ p, ENNReal.ofReal (cayleyJacobian p) * f (cayleyTransform p)
        ∂HomogeneousGroup.haarMeasure (CRHeisenberg n) := by
  rw [← map_cayleyTransform_withDensity_haarMeasure n,
    (measurableEmbedding_cayleyTransform n).lintegral_map,
    lintegral_withDensity_eq_lintegral_mul_non_measurable₀]
  · rfl
  · exact (ENNReal.measurable_ofReal.comp (continuous_cayleyJacobian n).measurable).aemeasurable
  · exact Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top

/-- **Bochner integrability equivalence** for the CR Cayley transform: a Banach-space-valued
function `f` on $S^{2n+1}$ is integrable for surface measure `Measure.toSphere volume` iff
`p ↦ cayleyJacobian p • f (cayleyTransform p)` is Haar-integrable on `CRHeisenberg n`. -/
theorem integrable_sphere_iff_integrable_cayley {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 → F) :
    Integrable f (volume : Measure (EuclideanSpace ℂ (Fin (n + 1)))).toSphere ↔
      Integrable (fun p ↦ cayleyJacobian p • f (cayleyTransform p))
        (HomogeneousGroup.haarMeasure (CRHeisenberg n)) := by
  rw [← map_cayleyTransform_withDensity_haarMeasure n,
    (measurableEmbedding_cayleyTransform n).integrable_map_iff,
    integrable_withDensity_iff_integrable_smul₀']
  · simp only [ENNReal.toReal_ofReal (cayleyJacobian_pos _).le, Function.comp_apply]
  · exact (ENNReal.measurable_ofReal.comp (continuous_cayleyJacobian n).measurable).aemeasurable
  · exact Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top

/-- **Bochner integral change-of-variables formula** for the CR Cayley transform:
$$\int_{S^{2n+1}} f(\zeta)\,d\sigma(\zeta)
  = \int_{\mathbb{H}^n} J_{\mathcal{C}}(p) \cdot f(\mathcal{C}(p))\,d\mu_{\mathbb{H}^n}(p).$$ -/
theorem integral_sphere_eq_integral_cayley {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 → F) :
    ∫ ζ, f ζ ∂(volume : Measure (EuclideanSpace ℂ (Fin (n + 1)))).toSphere =
      ∫ p, cayleyJacobian p • f (cayleyTransform p)
        ∂HomogeneousGroup.haarMeasure (CRHeisenberg n) := by
  rw [← map_cayleyTransform_withDensity_haarMeasure n,
    (measurableEmbedding_cayleyTransform n).integral_map,
    integral_withDensity_eq_integral_toReal_smul₀]
  · simp only [ENNReal.toReal_ofReal (cayleyJacobian_pos _).le]
  · exact (ENNReal.measurable_ofReal.comp (continuous_cayleyJacobian n).measurable).aemeasurable
  · exact Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top

/-- **Exact total integral of the CR Cayley Jacobian**:
$$\int_{\mathbb{H}^n} \frac{2^{2n + 1}}{((1 + \|z\|^2)^2 + t^2)^{n + 1}}\,d\mu_{\mathbb{H}^n}
  = |S^{2n+1}| = \frac{2\pi^{n + 1}}{n!}.$$ -/
theorem integral_cayleyJacobian_eq_roundSphereVolume (n : ℕ) :
    ∫ p : CRHeisenberg n, cayleyJacobian p ∂HomogeneousGroup.haarMeasure (CRHeisenberg n) =
      TauCeti.roundSphereVolume (2 * n + 1) := by
  have h := integral_sphere_eq_integral_cayley (n := n) (fun _ ↦ (1 : ℝ))
  simp only [smul_eq_mul, mul_one, integral_const] at h
  rw [← h, Measure.real_def, TauCeti.toSphere_volume_apply_univ,
    finrank_real_euclideanSpace_complex, TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma,
    ENNReal.toReal_ofReal (by positivity),
    show ((2 * (n + 1) : ℕ) : ℝ) / 2 = (((2 * n + 1 : ℕ) : ℝ) + 1) / 2 by push_cast; ring]

end CayleyTransform

end CRHeisenberg
