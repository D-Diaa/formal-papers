module

public import PaperLib.Analysis.MvPolynomial.SphericalRieszKernel
public import PaperLib.Geometry.SubRiemannian.SharpHLS.Defs

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Rudin Ball Automorphisms, CR Conformal Invariance, and Hersch–Szegő Centering

This module establishes the $\mathrm{SU}(n + 1, 1)$ conformal automorphism theory on the complex
unit ball $\mathbb{B}^{n + 1}$ and unit sphere $S^{2n + 1} \subset \mathbb{C}^{n + 1}$ for the
Frank–Lieb sharp Hardy–Littlewood–Sobolev (HLS) theorem on `CRHeisenberg n`, proved solely under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.SharpHLS.ballAutomorph`, `PaperLib.SharpHLS.sphereAutomorph`: Rudin's involutive
  biholomorphic automorphism $\Phi_a$ on $\mathbb{B}^{n + 1}$ and its homeomorphism on $S^{2n + 1}$.
- `PaperLib.SharpHLS.sphereAutomorphJacobian`: surface-measure Jacobian
  $J_a(\zeta) = ((1 - \|a\|^2) / |1 - \langle a, \zeta \rangle|^2)^{n + 1}$.
- `PaperLib.SharpHLS.conformalPush`: critical $L^{p_{n, d}}$ conformal pushforward
  $(T_a F)(\zeta) = J_a(\zeta)^{1 / p_{n, d}} F(\Phi_a(\zeta))$.

## Main results

- `PaperLib.SharpHLS.one_sub_inner_ballAutomorph`, `PaperLib.SharpHLS.ballAutomorph_invol`,
  `PaperLib.SharpHLS.one_sub_norm_sq_ballAutomorph`, `PaperLib.SharpHLS.ballAutomorph_unitary`,
  `PaperLib.SharpHLS.sphereAutomorphJacobian_comp_self`: Rudin algebraic identities.
- `PaperLib.SharpHLS.map_sphereAutomorph_withDensity`, `PaperLib.SharpHLS.integral_sphereAutomorph`,
  `PaperLib.SharpHLS.lintegral_sphereAutomorph`: surface-measure pushforward on $S^{2n + 1}$.
- `PaperLib.SharpHLS.eLpNorm_conformalPush`, `PaperLib.SharpHLS.memLp_conformalPush`,
  `PaperLib.SharpHLS.integral_sphericalRieszKernel_conformalPush`: $L^{p_{n, d}}$ isometry and
  spherical Riesz-pairing invariance.
- `PaperLib.SharpHLS.exists_bubble_of_sphereAutomorphJacobian`: CR Cayley pullback of Jacobian
  bubbles to translated and dilated `CRHeisenberg.frankLiebProfile`.
- `PaperLib.SharpHLS.exists_ballAutomorph_centered`: Hersch–Szegő centering on $S^{2n + 1}$ via the
  Douady–Earle variational functional.

## References

- W. Rudin, *Function Theory in the Unit Ball of $\mathbb{C}^n$*, Springer, 1980, Section 2.2.
- R. L. Frank and E. H. Lieb, *Sharp constants in several inequalities on the Heisenberg group*,
  Ann. of Math. (2) **176** (2012), no. 1, 349–381.
- A. Douady and C. J. Earle, *Conformally natural extension of homeomorphisms of the circle*,
  Acta Math. **157** (1986), 23–48.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Pointwise

namespace PaperLib.SharpHLS

local notation "CSp " m:max => Metric.sphere (0 : EuclideanSpace ℂ (Fin m)) 1
local notation "CVol " m:max =>
  Measure.toSphere (volume : Measure (EuclideanSpace ℂ (Fin m)))

/-! ### 1. Rudin Ball Automorphisms and Sphere Jacobians -/

section BallAutomorph

variable {n : ℕ}

/-- Rudin's involutive automorphism $\Phi_a$ of the complex unit ball in $\mathbb{C}^{n + 1}$,
extended to all vectors by setting $\Phi_0(z) = z$. -/
noncomputable def ballAutomorph (a z : EuclideanSpace ℂ (Fin (n + 1))) :
    EuclideanSpace ℂ (Fin (n + 1)) :=
  if a = 0 then z else
    let s := Real.sqrt (1 - ‖a‖ ^ 2)
    let Pa := (inner ℂ a z / ((‖a‖ ^ 2 : ℝ) : ℂ)) • a
    ((1 : ℂ) - inner ℂ a z)⁻¹ • (a - Pa - (s : ℂ) • (z - Pa))

/-- Definitional unfolding of `ballAutomorph`. -/
theorem ballAutomorph_def (a z : EuclideanSpace ℂ (Fin (n + 1))) :
    ballAutomorph a z = if a = 0 then z else
      let s := Real.sqrt (1 - ‖a‖ ^ 2)
      let Pa := (inner ℂ a z / ((‖a‖ ^ 2 : ℝ) : ℂ)) • a
      ((1 : ℂ) - inner ℂ a z)⁻¹ • (a - Pa - (s : ℂ) • (z - Pa)) := by rfl

/-- At the origin $a = 0$, `ballAutomorph 0` is the identity map. -/
@[simp]
theorem ballAutomorph_zero_left (z : EuclideanSpace ℂ (Fin (n + 1))) :
    ballAutomorph 0 z = z := by simp [ballAutomorph]

/-- Nonvanishing of $1 - \langle a, z \rangle$ whenever $\|a\| < 1$ and $\|z\| \le 1$. -/
theorem one_sub_inner_ne_zero {a z : EuclideanSpace ℂ (Fin (n + 1))}
    (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) : (1 : ℂ) - inner ℂ a z ≠ 0 := by
  intro h
  have hlt : ‖inner ℂ a z‖ < 1 :=
    (norm_inner_le_norm a z).trans_lt (by nlinarith [norm_nonneg a, norm_nonneg z])
  rw [(sub_eq_zero.mp h).symm, norm_one] at hlt; exact lt_irrefl 1 hlt

private lemma one_sub_norm_le_norm_one_sub_inner {a z : EuclideanSpace ℂ (Fin (n + 1))}
    (hz : ‖z‖ ≤ 1) : 1 - ‖a‖ ≤ ‖(1 : ℂ) - inner ℂ a z‖ := by
  have hcs : ‖inner ℂ a z‖ ≤ ‖a‖ :=
    (norm_inner_le_norm a z).trans (by nlinarith [norm_nonneg a])
  linarith [norm_sub_norm_le (1 : ℂ) (inner ℂ a z), norm_one (α := ℂ)]

/-- **Exact Rudin inner-product identity**: for $\|a\| < 1$ and $\|z\|, \|w\| \le 1$,
$$1 - \langle \Phi_a(z), \Phi_a(w) \rangle
  = \frac{(1 - \|a\|^2)(1 - \langle z, w \rangle)}
      {(1 - \langle z, a \rangle)(1 - \langle a, w \rangle)}.$$ -/
theorem one_sub_inner_ballAutomorph {a z w : EuclideanSpace ℂ (Fin (n + 1))}
    (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    (1 : ℂ) - inner ℂ (ballAutomorph a z) (ballAutomorph a w) =
      ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) * ((1 : ℂ) - inner ℂ z w) /
        (((1 : ℂ) - inner ℂ z a) * ((1 : ℂ) - inner ℂ a w)) := by
  by_cases ha0 : a = 0
  · subst ha0; simp
  · have hna_ne : ((‖a‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (sq_pos_of_pos (norm_pos_iff.mpr ha0)).ne'
    have hna_ne1 : (‖a‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr ha0).ne'
    have h1a : 0 ≤ 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
    have hdz : (1 : ℂ) - inner ℂ a z ≠ 0 := one_sub_inner_ne_zero ha hz
    have hdw : (1 : ℂ) - inner ℂ a w ≠ 0 := one_sub_inner_ne_zero ha hw
    have hdz' : (1 : ℂ) - inner ℂ z a ≠ 0 := by
      rw [show (1 : ℂ) - inner ℂ z a = star ((1 : ℂ) - inner ℂ a z) by simp [inner_conj_symm]]
      exact star_ne_zero.mpr hdz
    set s : ℝ := Real.sqrt (1 - ‖a‖ ^ 2)
    set Pa_z := (inner ℂ a z / ((‖a‖ ^ 2 : ℝ) : ℂ)) • a; set Qa_z := z - Pa_z
    set Pa_w := (inner ℂ a w / ((‖a‖ ^ 2 : ℝ) : ℂ)) • a; set Qa_w := w - Pa_w
    have haa : inner ℂ a a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
    have haQw : inner ℂ a Qa_w = 0 := by
      simp only [Qa_w, Pa_w, inner_sub_right, inner_smul_right, haa]; field_simp [hna_ne]; ring
    have hQza : inner ℂ Qa_z a = 0 := by
      rw [← inner_conj_symm, show inner ℂ a Qa_z = 0 by
        simp only [Qa_z, Pa_z, inner_sub_right, inner_smul_right, haa]; field_simp [hna_ne]; ring,
        map_zero]
    have hQa_inner : inner ℂ Qa_z Qa_w =
        inner ℂ z w - inner ℂ z a * inner ℂ a w / ((‖a‖ ^ 2 : ℝ) : ℂ) := by
      have hzw : inner ℂ z w = inner ℂ Pa_z Pa_w + inner ℂ Qa_z Qa_w := by
        conv_lhs => rw [show z = Pa_z + Qa_z by simp [Qa_z], show w = Pa_w + Qa_w by simp [Qa_w]]
        simp [inner_add_left, inner_add_right, Pa_z, Pa_w, inner_smul_left, inner_smul_right,
          haQw, hQza]
      have hPa : inner ℂ Pa_z Pa_w = inner ℂ z a * inner ℂ a w / ((‖a‖ ^ 2 : ℝ) : ℂ) := by
        simp only [Pa_z, Pa_w, inner_smul_left, inner_smul_right, haa, map_div₀,
          Complex.conj_ofReal, inner_conj_symm]; field_simp [hna_ne]
      rw [hPa] at hzw; linear_combination -hzw
    have hs2 : ((s : ℂ) * (s : ℂ)) = ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← sq, Real.sq_sqrt h1a]
    have hnum : inner ℂ (a - Pa_z - (s : ℂ) • Qa_z) (a - Pa_w - (s : ℂ) • Qa_w) =
        ((1 : ℂ) - inner ℂ z a) * ((1 : ℂ) - inner ℂ a w) -
          ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) * ((1 : ℂ) - inner ℂ z w) := by
      rw [show a - Pa_z - (s : ℂ) • Qa_z =
            ((1 : ℂ) - inner ℂ a z / ((‖a‖ ^ 2 : ℝ) : ℂ)) • a - (s : ℂ) • Qa_z by
          simp only [Pa_z, sub_smul, one_smul],
        show a - Pa_w - (s : ℂ) • Qa_w =
            ((1 : ℂ) - inner ℂ a w / ((‖a‖ ^ 2 : ℝ) : ℂ)) • a - (s : ℂ) • Qa_w by
          simp only [Pa_w, sub_smul, one_smul], inner_sub_left, inner_sub_right, inner_sub_right]
      simp only [inner_smul_left, inner_smul_right, haa, haQw, hQza, mul_zero, sub_zero,
        zero_sub, map_sub, map_one, map_div₀, Complex.conj_ofReal, inner_conj_symm, hQa_inner]
      rw [← mul_assoc (s : ℂ), hs2]; push_cast; field_simp [hna_ne1]; ring
    simp only [ballAutomorph, ha0, ↓reduceIte, inner_smul_left, inner_smul_right]
    rw [hnum]; simp only [map_inv₀, map_sub, map_one, inner_conj_symm]; field_simp [hdz', hdw]; ring

/-- **Exact norm-squared identity for `ballAutomorph`**: for $\|a\| < 1$ and $\|z\| \le 1$,
$$1 - \|\Phi_a(z)\|^2 = \frac{(1 - \|a\|^2)(1 - \|z\|^2)}{|1 - \langle a, z \rangle|^2}.$$ -/
theorem one_sub_norm_sq_ballAutomorph {a z : EuclideanSpace ℂ (Fin (n + 1))}
    (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) :
    1 - ‖ballAutomorph a z‖ ^ 2 =
      (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) / ‖(1 : ℂ) - inner ℂ a z‖ ^ 2 := by
  apply Complex.ofReal_injective
  have hden : ((1 : ℂ) - inner ℂ z a) * ((1 : ℂ) - inner ℂ a z) =
      ((‖(1 : ℂ) - inner ℂ a z‖ ^ 2 : ℝ) : ℂ) := by
    rw [show (1 : ℂ) - inner ℂ z a = star ((1 : ℂ) - inner ℂ a z) by simp [inner_conj_symm],
      mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [show ((1 - ‖ballAutomorph a z‖ ^ 2 : ℝ) : ℂ) =
        (1 : ℂ) - inner ℂ (ballAutomorph a z) (ballAutomorph a z) by
      rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl,
    one_sub_inner_ballAutomorph ha hz hz,
    show (1 : ℂ) - inner ℂ z z = ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) by
      rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl, hden]; push_cast; rfl

/-- `ballAutomorph a` maps the open unit ball into itself. -/
theorem norm_ballAutomorph_lt_one {a z : EuclideanSpace ℂ (Fin (n + 1))}
    (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) : ‖ballAutomorph a z‖ < 1 := by
  have h1 : 0 < 1 - ‖ballAutomorph a z‖ ^ 2 := by
    rw [one_sub_norm_sq_ballAutomorph ha hz.le]
    exact div_pos (mul_pos (by nlinarith [norm_nonneg a]) (by nlinarith [norm_nonneg z]))
      (sq_pos_of_pos (norm_pos_iff.mpr (one_sub_inner_ne_zero ha hz.le)))
  nlinarith [norm_nonneg (ballAutomorph a z)]

/-- `ballAutomorph a` maps the unit sphere into itself. -/
theorem norm_ballAutomorph_eq_one {a z : EuclideanSpace ℂ (Fin (n + 1))}
    (ha : ‖a‖ < 1) (hz : ‖z‖ = 1) : ‖ballAutomorph a z‖ = 1 := by
  have h1 : 1 - ‖ballAutomorph a z‖ ^ 2 = 0 := by
    rw [one_sub_norm_sq_ballAutomorph ha hz.le, hz]; simp
  nlinarith [norm_nonneg (ballAutomorph a z)]

/-- `ballAutomorph a` sends $0$ to $a$. -/
@[simp]
theorem ballAutomorph_zero (a : EuclideanSpace ℂ (Fin (n + 1))) :
    ballAutomorph a 0 = a := by by_cases ha0 : a = 0 <;> simp [ballAutomorph, ha0]

/-- **Involution property**: $\Phi_a(\Phi_a(z)) = z$ for $\|a\| < 1$ and $\|z\| \le 1$. -/
theorem ballAutomorph_invol {a z : EuclideanSpace ℂ (Fin (n + 1))}
    (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) :
    ballAutomorph a (ballAutomorph a z) = z := by
  by_cases ha0 : a = 0
  · simp [ha0]
  · have hna_ne : ((‖a‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (sq_pos_of_pos (norm_pos_iff.mpr ha0)).ne'
    have h1a : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
    have h1a_ne : ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1a.ne'
    have hdz : (1 : ℂ) - inner ℂ a z ≠ 0 := one_sub_inner_ne_zero ha hz
    set s : ℝ := Real.sqrt (1 - ‖a‖ ^ 2); set Pa := (inner ℂ a z / ((‖a‖ ^ 2 : ℝ) : ℂ)) • a
    set Qa := z - Pa; set w := ballAutomorph a z
    have haa : inner ℂ a a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
    have haQ : inner ℂ a Qa = 0 := by
      simp only [Qa, Pa, inner_sub_right, inner_smul_right, haa]; field_simp [hna_ne]; ring
    have hw_def : w = ((1 : ℂ) - inner ℂ a z)⁻¹ • (a - Pa - (s : ℂ) • Qa) := by
      simp [w, ballAutomorph, ha0, s, Pa, Qa]
    have haw : inner ℂ a w = (((‖a‖ ^ 2 : ℝ) : ℂ) - inner ℂ a z) / ((1 : ℂ) - inner ℂ a z) := by
      rw [hw_def]; simp only [Pa, inner_sub_right, inner_smul_right, haa, haQ, mul_zero, sub_zero]
      field_simp [hna_ne, hdz]
    have h1aw : (1 : ℂ) - inner ℂ a w = ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) / ((1 : ℂ) - inner ℂ a z) := by
      rw [haw]; push_cast; field_simp [hdz]; ring
    have hPaw : (inner ℂ a w / ((‖a‖ ^ 2 : ℝ) : ℂ)) • a =
        ((1 : ℂ) - inner ℂ a z)⁻¹ • (a - Pa) := by
      rw [haw, show (((‖a‖ ^ 2 : ℝ) : ℂ) - inner ℂ a z) / ((1 : ℂ) - inner ℂ a z) /
            ((‖a‖ ^ 2 : ℝ) : ℂ) =
          ((1 : ℂ) - inner ℂ a z)⁻¹ * ((1 : ℂ) - inner ℂ a z / ((‖a‖ ^ 2 : ℝ) : ℂ)) by
        field_simp [hna_ne, hdz], mul_smul, sub_smul, one_smul]
    have hQaw : w - (inner ℂ a w / ((‖a‖ ^ 2 : ℝ) : ℂ)) • a =
        ((1 : ℂ) - inner ℂ a z)⁻¹ • (-(s : ℂ) • Qa) := by
      rw [hPaw, hw_def, ← smul_sub]; congr 1; rw [sub_sub_cancel_left, neg_smul]
    have hs2 : ((s : ℂ) * (s : ℂ)) = ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← sq, Real.sq_sqrt h1a.le]
    have hPa_eq : ((1 : ℂ) - inner ℂ a z) • a - (a - Pa) = ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) • Pa := by
      simp only [Pa, smul_smul, sub_smul, one_smul]
      rw [show a - inner ℂ a z • a - (a - (inner ℂ a z / ((‖a‖ ^ 2 : ℝ) : ℂ)) • a) =
          (-inner ℂ a z + inner ℂ a z / ((‖a‖ ^ 2 : ℝ) : ℂ)) • a by rw [add_smul, neg_smul]; abel]
      congr 1; field_simp [hna_ne]; push_cast; ring
    have hnum : a - (inner ℂ a w / ((‖a‖ ^ 2 : ℝ) : ℂ)) • a -
        (s : ℂ) • (w - (inner ℂ a w / ((‖a‖ ^ 2 : ℝ) : ℂ)) • a) =
        (((1 - ‖a‖ ^ 2 : ℝ) : ℂ) / ((1 : ℂ) - inner ℂ a z)) • z := by
      calc _ = ((1 : ℂ) - inner ℂ a z)⁻¹ • (((1 : ℂ) - inner ℂ a z) • a) -
              ((1 : ℂ) - inner ℂ a z)⁻¹ • (a - Pa) +
              ((1 : ℂ) - inner ℂ a z)⁻¹ • (((1 - ‖a‖ ^ 2 : ℝ) : ℂ) • Qa) := by
            rw [hQaw, hPaw, smul_comm (s : ℂ) ((1 : ℂ) - inner ℂ a z)⁻¹, neg_smul, smul_neg,
              smul_smul, hs2, smul_neg, sub_neg_eq_add]
            conv_rhs => rw [smul_smul, inv_mul_cancel₀ hdz, one_smul]
        _ = ((1 : ℂ) - inner ℂ a z)⁻¹ • (((1 - ‖a‖ ^ 2 : ℝ) : ℂ) • (Pa + Qa)) := by
            rw [← smul_sub, ← smul_add, hPa_eq, ← smul_add]
        _ = _ := by rw [show Pa + Qa = z by simp [Qa], div_eq_inv_mul, mul_smul]
    change ballAutomorph a w = z; simp only [ballAutomorph, ha0, ↓reduceIte]
    rw [hnum, h1aw, smul_smul, inv_mul_cancel₀ (div_ne_zero h1a_ne hdz), one_smul]

/-- `ballAutomorph a` sends $a$ to $0$. -/
@[simp]
theorem ballAutomorph_self {a : EuclideanSpace ℂ (Fin (n + 1))} (ha : ‖a‖ < 1) :
    ballAutomorph a a = 0 := by
  have h := ballAutomorph_invol ha (z := 0) (by simp); rwa [ballAutomorph_zero] at h

/-- **Unitary equivariance** of `ballAutomorph`: $U(\Phi_a(z)) = \Phi_{U a}(U z)$. -/
theorem ballAutomorph_unitary
    (U : EuclideanSpace ℂ (Fin (n + 1)) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (n + 1)))
    (a z : EuclideanSpace ℂ (Fin (n + 1))) :
    U (ballAutomorph a z) = ballAutomorph (U a) (U z) := by
  by_cases ha0 : a = 0
  · subst ha0; simp
  · have hUa0 : U a ≠ 0 := fun h ↦ ha0 (U.injective (h.trans (map_zero U).symm))
    simp only [ballAutomorph, ha0, hUa0, ↓reduceIte, LinearIsometryEquiv.norm_map,
      LinearIsometryEquiv.inner_map_map, map_smul, map_sub]

private lemma continuousOn_ballAutomorph {a : EuclideanSpace ℂ (Fin (n + 1))} (ha : ‖a‖ < 1) :
    ContinuousOn (ballAutomorph a) (Metric.closedBall 0 1) := by
  by_cases ha0 : a = 0
  · subst ha0
    rw [show ballAutomorph (0 : EuclideanSpace ℂ (Fin (n + 1))) = id from
      funext ballAutomorph_zero_left]
    exact continuousOn_id
  · have hfun : ballAutomorph a = fun z ↦
        ((1 : ℂ) - inner ℂ a z)⁻¹ •
          (a - (inner ℂ a z / ((‖a‖ ^ 2 : ℝ) : ℂ)) • a -
            ((Real.sqrt (1 - ‖a‖ ^ 2) : ℝ) : ℂ) •
              (z - (inner ℂ a z / ((‖a‖ ^ 2 : ℝ) : ℂ)) • a)) := by
      funext z; simp [ballAutomorph, ha0]
    rw [hfun]
    have hinner : Continuous (fun z : EuclideanSpace ℂ (Fin (n + 1)) ↦ inner ℂ a z) :=
      continuous_const.inner continuous_id
    have hinv : ContinuousOn (fun z : EuclideanSpace ℂ (Fin (n + 1)) ↦ ((1 : ℂ) - inner ℂ a z)⁻¹)
        (Metric.closedBall 0 1) :=
      (continuous_const.sub hinner).continuousOn.inv₀ fun z hz ↦
        one_sub_inner_ne_zero ha (by simpa [mem_closedBall_zero_iff] using hz)
    have hPa : Continuous (fun z : EuclideanSpace ℂ (Fin (n + 1)) ↦
        (inner ℂ a z / ((‖a‖ ^ 2 : ℝ) : ℂ)) • a) := (hinner.div_const _).smul continuous_const
    exact hinv.smul ((continuous_const.sub hPa).sub
      ((continuous_id.sub hPa).const_smul ((Real.sqrt (1 - ‖a‖ ^ 2) : ℝ) : ℂ))).continuousOn

/-- Restriction of `ballAutomorph a` ($\|a\| < 1$) to an involutive homeomorphism of the complex
unit sphere $S^{2n + 1} \subset \mathbb{C}^{n + 1}$. -/
noncomputable def sphereAutomorph (a : EuclideanSpace ℂ (Fin (n + 1))) (ha : ‖a‖ < 1) :
    CSp (n + 1) ≃ₜ CSp (n + 1) :=
  let f : CSp (n + 1) → CSp (n + 1) := fun ζ ↦ ⟨ballAutomorph a ζ.1, mem_sphere_zero_iff_norm.mpr
    (norm_ballAutomorph_eq_one ha (mem_sphere_zero_iff_norm.mp ζ.2))⟩
  have hf : Continuous f := ((continuousOn_ballAutomorph ha).comp_continuous continuous_subtype_val
    fun ζ ↦ mem_closedBall_zero_iff.mpr (mem_sphere_zero_iff_norm.mp ζ.2).le).subtype_mk _
  { toFun := f, invFun := f, continuous_toFun := hf, continuous_invFun := hf,
    left_inv := fun ζ ↦ Subtype.ext (ballAutomorph_invol ha (mem_sphere_zero_iff_norm.mp ζ.2).le),
    right_inv := fun ζ ↦ Subtype.ext (ballAutomorph_invol ha (mem_sphere_zero_iff_norm.mp ζ.2).le) }

/-- Coercion of `sphereAutomorph a ha ζ` to $\mathbb{C}^{n + 1}$. -/
@[simp]
theorem coe_sphereAutomorph (a : EuclideanSpace ℂ (Fin (n + 1))) (ha : ‖a‖ < 1) (ζ : CSp (n + 1)) :
    ((sphereAutomorph a ha ζ : CSp (n + 1)) : EuclideanSpace ℂ (Fin (n + 1))) =
      ballAutomorph a ζ.1 := by rfl

/-- `sphereAutomorph a ha` is self-inverse (`symm = self`). -/
@[simp]
theorem sphereAutomorph_symm (a : EuclideanSpace ℂ (Fin (n + 1))) (ha : ‖a‖ < 1) :
    (sphereAutomorph a ha).symm = sphereAutomorph a ha := by rfl

/-- Involution property on the sphere: `sphereAutomorph a ha (sphereAutomorph a ha ζ) = ζ`. -/
@[simp]
theorem sphereAutomorph_invol (a : EuclideanSpace ℂ (Fin (n + 1))) (ha : ‖a‖ < 1)
    (ζ : CSp (n + 1)) : sphereAutomorph a ha (sphereAutomorph a ha ζ) = ζ :=
  (sphereAutomorph a ha).left_inv ζ

/-- Surface-measure Jacobian of `sphereAutomorph a ha` at $\zeta \in S^{2n + 1}$:
$$J_a(\zeta) = \left(\frac{1 - \|a\|^2}{|1 - \langle a, \zeta \rangle|^2}\right)^{n + 1}.$$ -/
noncomputable def sphereAutomorphJacobian (a : EuclideanSpace ℂ (Fin (n + 1)))
    (ζ : CSp (n + 1)) : ℝ :=
  ((1 - ‖a‖ ^ 2) / ‖(1 : ℂ) - inner ℂ a ζ.1‖ ^ 2) ^ (n + 1)

/-- Definitional unfolding of `sphereAutomorphJacobian`. -/
theorem sphereAutomorphJacobian_def (a : EuclideanSpace ℂ (Fin (n + 1))) (ζ : CSp (n + 1)) :
    sphereAutomorphJacobian a ζ =
      ((1 - ‖a‖ ^ 2) / ‖(1 : ℂ) - inner ℂ a ζ.1‖ ^ 2) ^ (n + 1) := by rfl

/-- Strict positivity of `sphereAutomorphJacobian a ζ` for $\|a\| < 1$. -/
theorem sphereAutomorphJacobian_pos {a : EuclideanSpace ℂ (Fin (n + 1))} (ha : ‖a‖ < 1)
    (ζ : CSp (n + 1)) : 0 < sphereAutomorphJacobian a ζ :=
  pow_pos (div_pos (by nlinarith [norm_nonneg a]) (sq_pos_of_pos (norm_pos_iff.mpr
    (one_sub_inner_ne_zero ha (mem_sphere_zero_iff_norm.mp ζ.2).le)))) _

private lemma continuous_sphereAutomorphJacobian {a : EuclideanSpace ℂ (Fin (n + 1))}
    (ha : ‖a‖ < 1) : Continuous (sphereAutomorphJacobian a) :=
  (continuous_const.div (((continuous_const.sub (continuous_const.inner
    continuous_subtype_val)).norm).pow 2) fun ζ ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr
      (one_sub_inner_ne_zero ha (mem_sphere_zero_iff_norm.mp ζ.2).le))).pow (n + 1)

private lemma one_sub_inner_left_ballAutomorph {a z : EuclideanSpace ℂ (Fin (n + 1))}
    (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) :
    (1 : ℂ) - inner ℂ a (ballAutomorph a z) =
      ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) / ((1 : ℂ) - inner ℂ a z) := by
  simpa [ballAutomorph_zero] using one_sub_inner_ballAutomorph ha (z := 0) (w := z) (by simp) hz

/-- **Chain rule for `sphereAutomorphJacobian`**:
$J_a(\Phi_a(\zeta)) \cdot J_a(\zeta) = 1$. -/
theorem sphereAutomorphJacobian_comp_self {a : EuclideanSpace ℂ (Fin (n + 1))} (ha : ‖a‖ < 1)
    (ζ : CSp (n + 1)) :
    sphereAutomorphJacobian a (sphereAutomorph a ha ζ) * sphereAutomorphJacobian a ζ = 1 := by
  rw [sphereAutomorphJacobian_def, sphereAutomorphJacobian_def, ← mul_pow, coe_sphereAutomorph,
    one_sub_inner_left_ballAutomorph ha (mem_sphere_zero_iff_norm.mp ζ.2).le]
  have h1a : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have hden : ‖(1 : ℂ) - inner ℂ a ζ.1‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (one_sub_inner_ne_zero ha (mem_sphere_zero_iff_norm.mp ζ.2).le)
  rw [norm_div, Complex.norm_of_nonneg h1a.le, div_pow,
    show (1 - ‖a‖ ^ 2) / ((1 - ‖a‖ ^ 2) ^ 2 / ‖(1 : ℂ) - inner ℂ a ζ.1‖ ^ 2) *
        ((1 - ‖a‖ ^ 2) / ‖(1 : ℂ) - inner ℂ a ζ.1‖ ^ 2) = 1 by field_simp [h1a.ne', hden],
    one_pow]

end BallAutomorph

/-! ### 2. Surface-Measure Pushforward and Change of Variables -/

section SurfaceMeasure

variable {n : ℕ}

private noncomputable def unitaryToRealLie
    (U : EuclideanSpace ℂ (Fin (n + 1)) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (n + 1))) :
    EuclideanSpace ℂ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin (n + 1)) :=
  { U.toLinearEquiv.restrictScalars ℝ with norm_map' := U.norm_map }

private noncomputable def unitarySphereHomeomorph
    (U : EuclideanSpace ℂ (Fin (n + 1)) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (n + 1))) :
    CSp (n + 1) ≃ₜ CSp (n + 1) :=
  (unitaryToRealLie U).unitSphereIsometryEquiv.toHomeomorph

private lemma coe_unitarySphereHomeomorph
    (U : EuclideanSpace ℂ (Fin (n + 1)) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (n + 1))) (ζ : CSp (n + 1)) :
    ((unitarySphereHomeomorph U ζ : CSp (n + 1)) : EuclideanSpace ℂ (Fin (n + 1))) = U ζ.1 :=
  (unitaryToRealLie U).coe_unitSphereIsometryEquiv_apply ζ

private lemma measurePreserving_unitarySphereHomeomorph
    (U : EuclideanSpace ℂ (Fin (n + 1)) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (n + 1))) :
    MeasurePreserving (unitarySphereHomeomorph U) (CVol (n + 1)) (CVol (n + 1)) := by
  let UR := unitaryToRealLie U
  refine ⟨(unitarySphereHomeomorph U).continuous.measurable, ?_⟩
  rw [show ⇑(unitarySphereHomeomorph U) = Subtype.map UR (fun x hx ↦ by
      rw [mem_sphere_zero_iff_norm] at hx ⊢; rw [UR.norm_map, hx]) by
    ext ζ r; simp [unitarySphereHomeomorph, UR], UR.map_toSphere, UR.measurePreserving.map_eq]

private noncomputable def northPoleVec (n : ℕ) : EuclideanSpace ℂ (Fin (n + 1)) :=
  EuclideanSpace.single (Fin.last n) (1 : ℂ)

private lemma norm_northPoleVec (n : ℕ) : ‖northPoleVec n‖ = 1 := by simp [northPoleVec]

private lemma exists_unitary_northPoleVec (ζ : CSp (n + 1)) :
    ∃ U : EuclideanSpace ℂ (Fin (n + 1)) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (n + 1)),
      U (northPoleVec n) = ζ.1 := by
  have horth : Orthonormal ℂ
      (({Fin.last n} : Set (Fin (n + 1))).domRestrict (fun _ ↦ ζ.1)) := by
    rw [orthonormal_iff_ite]; rintro ⟨i, hi⟩ ⟨j, hj⟩
    rw [show (⟨i, hi⟩ : ({Fin.last n} : Set (Fin (n + 1)))) = ⟨j, hj⟩ from
      Subtype.ext ((Set.mem_singleton_iff.mp hi).trans (Set.mem_singleton_iff.mp hj).symm)]
    simp [inner_self_eq_norm_sq_to_K, mem_sphere_zero_iff_norm.mp ζ.2]
  obtain ⟨b, hb⟩ := horth.exists_orthonormalBasis_extension_of_card_eq finrank_euclideanSpace
  refine ⟨(EuclideanSpace.basisFun (Fin (n + 1)) ℂ).equiv b (Equiv.refl (Fin (n + 1))), ?_⟩
  rw [show northPoleVec n = EuclideanSpace.basisFun (Fin (n + 1)) ℂ (Fin.last n) by
    ext r; simp [northPoleVec, EuclideanSpace.basisFun_apply, EuclideanSpace.single],
    OrthonormalBasis.equiv_apply_basis, Equiv.refl_apply, hb (Fin.last n) rfl]

private lemma inner_radial_northPole (r : ℝ) (w : EuclideanSpace ℂ (Fin (n + 1))) :
    inner ℂ ((r : ℂ) • northPoleVec n) w = (r : ℂ) * w (Fin.last n) := by
  rw [PiLp.inner_apply, Finset.sum_eq_single (Fin.last n)]
  · simp [northPoleVec, RCLike.inner_apply, mul_comm]
  · intro i _ hi; simp [northPoleVec, EuclideanSpace.single, hi]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma one_sub_radial_cayleyAmbient_last {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (p : CRHeisenberg n) :
    (1 : ℂ) - (r : ℂ) * CRHeisenberg.cayleyAmbient p (Fin.last n) =
      (((1 - r : ℝ) : ℂ) *
        CRHeisenberg.cayleyDenom (CRHeisenberg.dilation (Real.sqrt ((1 + r) / (1 - r))) p)) /
        CRHeisenberg.cayleyDenom p := by
  set lam := Real.sqrt ((1 + r) / (1 - r))
  have h1mr : 0 < 1 - r := sub_pos.mpr hr1
  have hlam2 : lam ^ 2 = (1 + r) / (1 - r) := Real.sq_sqrt (div_pos (by linarith) h1mr).le
  have hDp : CRHeisenberg.cayleyDenom p ≠ 0 := CRHeisenberg.cayleyDenom_ne_zero p
  have hDlam : CRHeisenberg.cayleyDenom (CRHeisenberg.dilation lam p) =
      1 + ((lam ^ 2 : ℝ) : ℂ) * (CRHeisenberg.cayleyDenom p - 1) := by
    have hnorm : ‖lam • p.horiz‖ ^ 2 = lam ^ 2 * ‖p.horiz‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    apply Complex.ext
    · simp [CRHeisenberg.cayleyDenom_def, CRHeisenberg.dilation_horiz, hnorm, -Complex.ofReal_pow]
    · simp [CRHeisenberg.cayleyDenom_def, CRHeisenberg.dilation_vert, -Complex.ofReal_pow]
  have h1mr_c : (1 : ℂ) - (r : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub]; exact Complex.ofReal_ne_zero.mpr h1mr.ne'
  rw [CRHeisenberg.cayleyAmbient_last_eq, hDlam, hlam2]; push_cast
  field_simp [hDp, h1mr_c]; ring

private lemma neg_ballAutomorph_radial_cayleyAmbient {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (p : CRHeisenberg n) :
    -ballAutomorph ((r : ℂ) • northPoleVec n) (CRHeisenberg.cayleyAmbient p) =
      CRHeisenberg.cayleyAmbient (CRHeisenberg.dilation (Real.sqrt ((1 + r) / (1 - r))) p) := by
  set a : EuclideanSpace ℂ (Fin (n + 1)) := (r : ℂ) • northPoleVec n
  set w := CRHeisenberg.cayleyAmbient p; set lam := Real.sqrt ((1 + r) / (1 - r))
  have h1mr : 0 < 1 - r := sub_pos.mpr hr1
  have ha_norm : ‖a‖ = r := by simp [a, norm_smul, norm_northPoleVec, abs_of_pos hr0]
  have ha0 : a ≠ 0 := fun h ↦ by rw [h, norm_zero] at ha_norm; linarith
  have hinner : inner ℂ a w = (r : ℂ) * w (Fin.last n) := inner_radial_northPole r w
  have hdenom : (1 : ℂ) - (r : ℂ) * w (Fin.last n) =
      (((1 - r : ℝ) : ℂ) * CRHeisenberg.cayleyDenom (CRHeisenberg.dilation lam p)) /
        CRHeisenberg.cayleyDenom p := one_sub_radial_cayleyAmbient_last hr0 hr1 p
  have hDp := CRHeisenberg.cayleyDenom_ne_zero p
  have hDlam := CRHeisenberg.cayleyDenom_ne_zero (CRHeisenberg.dilation lam p)
  have h1mr_c : ((1 - r : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1mr.ne'
  have hden_ne : (1 : ℂ) - (r : ℂ) * w (Fin.last n) ≠ 0 := by
    rw [hdenom]; exact div_ne_zero (mul_ne_zero h1mr_c hDlam) hDp
  have hs_eq : Real.sqrt (1 - r ^ 2) / (1 - r) = lam := by
    rw [show 1 - r ^ 2 = (1 - r) * (1 + r) by ring, Real.sqrt_mul h1mr.le,
      show lam = Real.sqrt (1 + r) / Real.sqrt (1 - r) by
        dsimp [lam]; rw [Real.sqrt_div (by linarith)]]
    field_simp [h1mr.ne', (Real.sqrt_pos.mpr h1mr).ne']; nlinarith [Real.sq_sqrt h1mr.le]
  ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp only [PiLp.neg_apply, ballAutomorph, ha0, ↓reduceIte, ha_norm, hinner,
      PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    rw [show a (Fin.last n) = (r : ℂ) by simp [a, northPoleVec],
      show (r : ℂ) * w (Fin.last n) / ((r ^ 2 : ℝ) : ℂ) * (r : ℂ) = w (Fin.last n) by
        push_cast; field_simp [Complex.ofReal_ne_zero.mpr hr0.ne'],
      sub_self, mul_zero, sub_zero]
    conv_rhs => rw [CRHeisenberg.cayleyAmbient_last_eq]
    have hstep : -(((1 : ℂ) - (r : ℂ) * w (Fin.last n))⁻¹ * ((r : ℂ) - w (Fin.last n))) =
        ((1 - r : ℝ) : ℂ) * (w (Fin.last n) + 1) / ((1 : ℂ) - (r : ℂ) * w (Fin.last n)) - 1 := by
      have hden_ne' : (1 : ℂ) - w (Fin.last n) * (r : ℂ) ≠ 0 := by rwa [mul_comm]
      push_cast; field_simp [hden_ne, hden_ne']; ring
    rw [hstep, hdenom, show w (Fin.last n) + 1 = 2 / CRHeisenberg.cayleyDenom p by
      rw [CRHeisenberg.cayleyAmbient_last_eq p]; ring]; field_simp [hDp, hDlam, h1mr_c]
  · simp only [PiLp.neg_apply, ballAutomorph, ha0, ↓reduceIte, ha_norm, hinner,
      PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    rw [show a j.castSucc = 0 by simp [a, northPoleVec, EuclideanSpace.single,
        Fin.castSucc_ne_last j], mul_zero, sub_zero, sub_zero, zero_sub, mul_neg, neg_neg,
      CRHeisenberg.cayleyAmbient_castSucc (CRHeisenberg.dilation lam p) j,
      CRHeisenberg.dilation_horiz, PiLp.smul_apply, Complex.real_smul,
      show w j.castSucc = 2 * p.horiz j / CRHeisenberg.cayleyDenom p from
        CRHeisenberg.cayleyAmbient_castSucc p j,
      hdenom, show ((Real.sqrt (1 - r ^ 2) : ℝ) : ℂ) = ((1 - r : ℝ) : ℂ) * (lam : ℂ) by
        rw [← Complex.ofReal_mul, ← hs_eq, mul_div_cancel₀ _ h1mr.ne']]
    field_simp [hDp, hDlam, h1mr_c]

private lemma cayleyJacobian_mul_sphereAutomorphJacobian_radial {r : ℝ} (hr0 : 0 < r)
    (hr1 : r < 1) (p : CRHeisenberg n) :
    CRHeisenberg.cayleyJacobian p *
        sphereAutomorphJacobian ((r : ℂ) • northPoleVec n) (CRHeisenberg.cayleyTransform p) =
      Real.sqrt ((1 + r) / (1 - r)) ^ CRHeisenberg.homogDim n *
        CRHeisenberg.cayleyJacobian (CRHeisenberg.dilation (Real.sqrt ((1 + r) / (1 - r))) p) := by
  set lam := Real.sqrt ((1 + r) / (1 - r)); have h1mr : 0 < 1 - r := sub_pos.mpr hr1
  have hlam2 : lam ^ 2 = (1 + r) / (1 - r) := Real.sq_sqrt (div_pos (by linarith) h1mr).le
  set a : EuclideanSpace ℂ (Fin (n + 1)) := (r : ℂ) • northPoleVec n
  have ha_norm : ‖a‖ = r := by simp [a, norm_smul, norm_northPoleVec, abs_of_pos hr0]
  have hnorm_sq : ‖(1 : ℂ) - inner ℂ a (CRHeisenberg.cayleyAmbient p)‖ ^ 2 =
      (1 - r) ^ 2 * CRHeisenberg.cayleyRho (CRHeisenberg.dilation lam p) /
        CRHeisenberg.cayleyRho p := by
    rw [inner_radial_northPole, one_sub_radial_cayleyAmbient_last hr0 hr1 p, norm_div, norm_mul,
      Complex.norm_of_nonneg h1mr.le, CRHeisenberg.norm_cayleyDenom, CRHeisenberg.norm_cayleyDenom,
      div_pow, mul_pow, Real.sq_sqrt (CRHeisenberg.cayleyRho_pos _).le,
      Real.sq_sqrt (CRHeisenberg.cayleyRho_pos _).le]
  have hρ1 := (CRHeisenberg.cayleyRho_pos p).ne'
  have hρ2 := (CRHeisenberg.cayleyRho_pos (CRHeisenberg.dilation lam p)).ne'
  rw [sphereAutomorphJacobian_def, CRHeisenberg.coe_cayleyTransform, ha_norm,
    show (1 - r ^ 2) / ‖(1 : ℂ) - inner ℂ a (CRHeisenberg.cayleyAmbient p)‖ ^ 2 =
        lam ^ 2 * (CRHeisenberg.cayleyRho p /
          CRHeisenberg.cayleyRho (CRHeisenberg.dilation lam p)) by
      rw [hnorm_sq, hlam2]; field_simp [h1mr.ne', hρ1, hρ2]; ring,
    mul_pow, div_pow, CRHeisenberg.cayleyJacobian_def, CRHeisenberg.cayleyJacobian_def,
    CRHeisenberg.homogDim_def, show 2 * n + 2 = 2 * (n + 1) by omega, pow_mul]
  field_simp [pow_ne_zero (n + 1) hρ1, pow_ne_zero (n + 1) hρ2]

private lemma lintegral_sphereAutomorph_radial {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (f : CSp (n + 1) → ℝ≥0∞) :
    let a := (r : ℂ) • northPoleVec n
    have ha : ‖a‖ < 1 := by simpa [a, norm_smul, norm_northPoleVec, abs_of_pos hr0] using hr1
    ∫⁻ ζ, f (sphereAutomorph a ha ζ) * ENNReal.ofReal (sphereAutomorphJacobian a ζ)
        ∂CVol (n + 1) =
      ∫⁻ ζ, f ζ ∂CVol (n + 1) := by
  intro a ha; set lam := Real.sqrt ((1 + r) / (1 - r))
  have hlam : 0 < lam := Real.sqrt_pos.mpr (div_pos (by linarith) (sub_pos.mpr hr1))
  let negU : EuclideanSpace ℂ (Fin (n + 1)) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (n + 1)) :=
    { toFun := fun x ↦ -x, invFun := fun x ↦ -x, left_inv := neg_neg, right_inv := neg_neg,
      map_add' := neg_add, map_smul' := fun _ _ ↦ by simp, norm_map' := norm_neg }
  let negS := unitarySphereHomeomorph negU; let g : CSp (n + 1) → ℝ≥0∞ := fun ζ ↦ f (negS ζ)
  let μ := HomogeneousGroup.haarMeasure (CRHeisenberg n)
  let D := HomogeneousGroup.dilationHomeomorph (G := CRHeisenberg n) lam hlam
  rw [CRHeisenberg.lintegral_sphere_eq_lintegral_cayley]
  have hpt : ∀ p : CRHeisenberg n,
      ENNReal.ofReal (CRHeisenberg.cayleyJacobian p) *
          (f (sphereAutomorph a ha (CRHeisenberg.cayleyTransform p)) *
            ENNReal.ofReal (sphereAutomorphJacobian a (CRHeisenberg.cayleyTransform p))) =
        ENNReal.ofReal (lam ^ CRHeisenberg.homogDim n) *
          (ENNReal.ofReal (CRHeisenberg.cayleyJacobian (D p)) *
            g (CRHeisenberg.cayleyTransform (D p))) := by
    intro p
    have hD : D p = CRHeisenberg.dilation lam p :=
      CRHeisenberg.homogeneousGroup_dilation_eq hlam.le p
    have hcomp : sphereAutomorph a ha (CRHeisenberg.cayleyTransform p) =
        negS (CRHeisenberg.cayleyTransform (CRHeisenberg.dilation lam p)) := Subtype.ext <| by
      rw [coe_sphereAutomorph, coe_unitarySphereHomeomorph, CRHeisenberg.coe_cayleyTransform,
        CRHeisenberg.coe_cayleyTransform]
      change ballAutomorph a (CRHeisenberg.cayleyAmbient p) =
        -CRHeisenberg.cayleyAmbient (CRHeisenberg.dilation lam p)
      rw [← neg_ballAutomorph_radial_cayleyAmbient hr0 hr1 p, neg_neg]
    rw [hD, hcomp, show f (negS (CRHeisenberg.cayleyTransform _)) =
        g (CRHeisenberg.cayleyTransform _) from rfl]
    have h1 : ENNReal.ofReal (CRHeisenberg.cayleyJacobian p) *
        ENNReal.ofReal (sphereAutomorphJacobian a (CRHeisenberg.cayleyTransform p)) =
      ENNReal.ofReal (lam ^ CRHeisenberg.homogDim n) *
        ENNReal.ofReal (CRHeisenberg.cayleyJacobian (CRHeisenberg.dilation lam p)) := by
      rw [← ENNReal.ofReal_mul (CRHeisenberg.cayleyJacobian_pos p).le,
        cayleyJacobian_mul_sphereAutomorphJacobian_radial hr0 hr1 p,
        ENNReal.ofReal_mul (pow_nonneg hlam.le _)]
    calc _ = (ENNReal.ofReal (CRHeisenberg.cayleyJacobian p) *
            ENNReal.ofReal (sphereAutomorphJacobian a (CRHeisenberg.cayleyTransform p))) *
            g (CRHeisenberg.cayleyTransform (CRHeisenberg.dilation lam p)) := by ring
      _ = _ := by rw [h1]; ring
  simp_rw [hpt]; rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hmap : ∫⁻ p, ENNReal.ofReal (CRHeisenberg.cayleyJacobian (D p)) *
        g (CRHeisenberg.cayleyTransform (D p)) ∂μ =
      ENNReal.ofReal (lam ^ (-(CRHeisenberg.homogDim n : ℝ))) *
        ∫⁻ x, ENNReal.ofReal (CRHeisenberg.cayleyJacobian x) *
          g (CRHeisenberg.cayleyTransform x) ∂μ := by
    change ∫⁻ p, ENNReal.ofReal (CRHeisenberg.cayleyJacobian (D.toMeasurableEquiv p)) *
      g (CRHeisenberg.cayleyTransform (D.toMeasurableEquiv p)) ∂μ = _
    rw [← lintegral_map_equiv (fun x ↦ ENNReal.ofReal (CRHeisenberg.cayleyJacobian x) *
        g (CRHeisenberg.cayleyTransform x)) D.toMeasurableEquiv,
      show (D.toMeasurableEquiv : CRHeisenberg n → CRHeisenberg n) =
        HomogeneousGroup.dilation lam from rfl,
      HomogeneousGroup.map_dilation_haarMeasure hlam, CRHeisenberg.homDim_eq,
      lintegral_smul_measure, smul_eq_mul]
  rw [hmap, ← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hlam.le _), ← Real.rpow_natCast lam,
    ← Real.rpow_add hlam, add_neg_cancel, Real.rpow_zero, ENNReal.ofReal_one, one_mul,
    ← CRHeisenberg.lintegral_sphere_eq_lintegral_cayley]
  exact (measurePreserving_unitarySphereHomeomorph negU).lintegral_comp_emb
    negS.measurableEmbedding f

/-- **Lebesgue integral change-of-variables formula** for `sphereAutomorph a ha` on $S^{2n + 1}$:
$$\int_{S^{2n + 1}} f(\Phi_a(\zeta))\,J_a(\zeta)\,d\sigma(\zeta)
  = \int_{S^{2n + 1}} f(\zeta)\,d\sigma(\zeta).$$ -/
theorem lintegral_sphereAutomorph {a : EuclideanSpace ℂ (Fin (n + 1))} (ha : ‖a‖ < 1)
    (f : CSp (n + 1) → ℝ≥0∞) :
    ∫⁻ ζ, f (sphereAutomorph a ha ζ) * ENNReal.ofReal (sphereAutomorphJacobian a ζ)
        ∂CVol (n + 1) =
      ∫⁻ ζ, f ζ ∂CVol (n + 1) := by
  by_cases ha0 : a = 0
  · subst ha0
    simp_rw [show ∀ ζ : CSp (n + 1), sphereAutomorph 0 ha ζ = ζ from fun ζ ↦
      Subtype.ext (ballAutomorph_zero_left ζ.1),
      show ∀ ζ : CSp (n + 1), sphereAutomorphJacobian 0 ζ = 1 from fun ζ ↦ by
        simp [sphereAutomorphJacobian], ENNReal.ofReal_one, mul_one]
  · set r : ℝ := ‖a‖
    have hr0 : 0 < r := norm_pos_iff.mpr ha0
    let ζa : CSp (n + 1) := ⟨((r⁻¹ : ℝ) : ℂ) • a, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Complex.norm_of_nonneg (inv_pos.mpr hr0).le]
      exact inv_mul_cancel₀ hr0.ne'⟩
    obtain ⟨U, hU⟩ := exists_unitary_northPoleVec ζa
    set ar : EuclideanSpace ℂ (Fin (n + 1)) := (r : ℂ) • northPoleVec n
    have har : ‖ar‖ < 1 := by simpa [ar, norm_smul, norm_northPoleVec, abs_of_pos hr0] using ha
    have hUar : U ar = a := by
      simp only [ar, map_smul, hU, ζa, smul_smul, ← Complex.ofReal_mul,
        mul_inv_cancel₀ hr0.ne', Complex.ofReal_one, one_smul]
    let US := unitarySphereHomeomorph U
    have hMP := measurePreserving_unitarySphereHomeomorph U
    have hcomm : ∀ ζ, sphereAutomorph a ha (US ζ) = US (sphereAutomorph ar har ζ) := fun ζ ↦
      Subtype.ext <| by rw [coe_sphereAutomorph, coe_unitarySphereHomeomorph,
        coe_unitarySphereHomeomorph, coe_sphereAutomorph, ballAutomorph_unitary, hUar]
    have hjac : ∀ ζ, sphereAutomorphJacobian a (US ζ) = sphereAutomorphJacobian ar ζ := fun ζ ↦ by
      rw [sphereAutomorphJacobian_def, sphereAutomorphJacobian_def, coe_unitarySphereHomeomorph,
        ← hUar, U.norm_map, U.inner_map_map]
    calc _ = ∫⁻ ζ, f (sphereAutomorph a ha (US ζ)) *
            ENNReal.ofReal (sphereAutomorphJacobian a (US ζ)) ∂CVol (n + 1) :=
          (hMP.lintegral_comp_emb US.measurableEmbedding _).symm
      _ = ∫⁻ ζ, (f ∘ US) (sphereAutomorph ar har ζ) *
            ENNReal.ofReal (sphereAutomorphJacobian ar ζ) ∂CVol (n + 1) := by
          simp_rw [hcomm, hjac, Function.comp_apply]
      _ = ∫⁻ ζ, (f ∘ US) ζ ∂CVol (n + 1) := lintegral_sphereAutomorph_radial hr0 ha (f ∘ US)
      _ = ∫⁻ ζ, f ζ ∂CVol (n + 1) := hMP.lintegral_comp_emb US.measurableEmbedding f

/-- **Pushforward measure identity** for `sphereAutomorph a ha`: pushing forward the
Jacobian-weighted surface measure `J_a · CVol (n + 1)` along `sphereAutomorph a ha` equals
`CVol (n + 1)`. -/
theorem map_sphereAutomorph_withDensity {a : EuclideanSpace ℂ (Fin (n + 1))} (ha : ‖a‖ < 1) :
    Measure.map (sphereAutomorph a ha)
        ((CVol (n + 1)).withDensity fun ζ ↦ ENNReal.ofReal (sphereAutomorphJacobian a ζ)) =
      CVol (n + 1) := by
  refine Measure.ext fun s hs ↦ ?_
  have hmeas : Measurable (sphereAutomorph a ha) := (sphereAutomorph a ha).continuous.measurable
  rw [Measure.map_apply hmeas hs, withDensity_apply _ (hmeas hs), ← lintegral_indicator (hmeas hs)]
  simp_rw [show ∀ ζ : CSp (n + 1), (sphereAutomorph a ha ⁻¹' s).indicator
        (fun ζ ↦ ENNReal.ofReal (sphereAutomorphJacobian a ζ)) ζ =
      s.indicator 1 (sphereAutomorph a ha ζ) * ENNReal.ofReal (sphereAutomorphJacobian a ζ) from
    fun ζ ↦ by by_cases hζ : sphereAutomorph a ha ζ ∈ s <;> simp [hζ]]
  rw [lintegral_sphereAutomorph ha (s.indicator 1), lintegral_indicator_one hs]

/-- **Bochner integrability equivalence** under `sphereAutomorph a ha`. -/
theorem integrable_sphereAutomorph_iff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a : EuclideanSpace ℂ (Fin (n + 1))} (ha : ‖a‖ < 1) (f : CSp (n + 1) → F) :
    Integrable f (CVol (n + 1)) ↔
      Integrable (fun ζ ↦ sphereAutomorphJacobian a ζ • f (sphereAutomorph a ha ζ))
        (CVol (n + 1)) := by
  conv_lhs => rw [← map_sphereAutomorph_withDensity ha]
  rw [(sphereAutomorph a ha).measurableEmbedding.integrable_map_iff,
    integrable_withDensity_iff_integrable_smul₀'
      (continuous_sphereAutomorphJacobian ha).measurable.ennreal_ofReal.aemeasurable
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (sphereAutomorphJacobian_pos ha _).le, Function.comp_apply]

/-- **Bochner integral change-of-variables formula** for `sphereAutomorph a ha` on $S^{2n + 1}$:
$$\int_{S^{2n + 1}} J_a(\zeta) \cdot f(\Phi_a(\zeta))\,d\sigma(\zeta)
  = \int_{S^{2n + 1}} f(\zeta)\,d\sigma(\zeta).$$ -/
theorem integral_sphereAutomorph {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a : EuclideanSpace ℂ (Fin (n + 1))} (ha : ‖a‖ < 1) (f : CSp (n + 1) → F) :
    ∫ ζ, sphereAutomorphJacobian a ζ • f (sphereAutomorph a ha ζ) ∂CVol (n + 1) =
      ∫ ζ, f ζ ∂CVol (n + 1) := by
  symm; conv_lhs => rw [← map_sphereAutomorph_withDensity ha]
  rw [(sphereAutomorph a ha).measurableEmbedding.integral_map,
    integral_withDensity_eq_integral_toReal_smul₀
      (continuous_sphereAutomorphJacobian ha).measurable.ennreal_ofReal.aemeasurable
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (sphereAutomorphJacobian_pos ha _).le]

end SurfaceMeasure

/-! ### 3. Conformal $L^p$ Isometry and Spherical Riesz-Pairing Invariance -/

section ConformalPush

/-- Conformal $L^{p_{n, d}}$ pushforward on $S^{2n + 1}$:
$(T_a F)(\zeta) = J_a(\zeta)^{1 / p_{n, d}}\,F(\Phi_a(\zeta))$. -/
noncomputable def conformalPush (n : ℕ) (d : ℝ) (a : EuclideanSpace ℂ (Fin (n + 1)))
    (ha : ‖a‖ < 1) (F : CSp (n + 1) → ℝ) (ζ : CSp (n + 1)) : ℝ :=
  sphereAutomorphJacobian a ζ ^ (1 / CRHeisenberg.hlsExp n d) * F (sphereAutomorph a ha ζ)

/-- Definitional unfolding of `conformalPush`. -/
theorem conformalPush_def (n : ℕ) (d : ℝ) (a : EuclideanSpace ℂ (Fin (n + 1))) (ha : ‖a‖ < 1)
    (F : CSp (n + 1) → ℝ) (ζ : CSp (n + 1)) :
    conformalPush n d a ha F ζ =
      sphereAutomorphJacobian a ζ ^ (1 / CRHeisenberg.hlsExp n d) *
        F (sphereAutomorph a ha ζ) := by rfl

private lemma aestronglyMeasurable_comp_sphereAutomorph_iff {n : ℕ}
    {a : EuclideanSpace ℂ (Fin (n + 1))} (ha : ‖a‖ < 1) (F : CSp (n + 1) → ℝ) :
    AEStronglyMeasurable (F ∘ sphereAutomorph a ha) (CVol (n + 1)) ↔
      AEStronglyMeasurable F (CVol (n + 1)) := by
  let w : CSp (n + 1) → ℝ≥0∞ := fun ζ ↦ ENNReal.ofReal (sphereAutomorphJacobian a ζ)
  have hw_meas : Measurable w := (continuous_sphereAutomorphJacobian ha).measurable.ennreal_ofReal
  have h1 : AEStronglyMeasurable F (CVol (n + 1)) ↔
      AEStronglyMeasurable (F ∘ sphereAutomorph a ha) ((CVol (n + 1)).withDensity w) := by
    conv_lhs => rw [← map_sphereAutomorph_withDensity ha]
    exact (sphereAutomorph a ha).measurableEmbedding.aestronglyMeasurable_map_iff
  have hinv : ((CVol (n + 1)).withDensity w).withDensity w⁻¹ = CVol (n + 1) := by
    rw [← withDensity_mul _ hw_meas hw_meas.inv,
      show w * w⁻¹ = 1 from funext fun ζ ↦ ENNReal.mul_inv_cancel
        (ENNReal.ofReal_pos.mpr (sphereAutomorphJacobian_pos ha ζ)).ne' ENNReal.ofReal_ne_top,
      withDensity_one]
  exact (h1.trans ⟨fun h ↦ hinv ▸ h.mono_ac (withDensity_absolutelyContinuous _ _),
    fun h ↦ h.mono_ac (withDensity_absolutelyContinuous _ _)⟩).symm

/-- **Conformal $L^p$ isometry**: `conformalPush n d a ha` preserves the critical
$L^{p_{n, d}}(S^{2n + 1})$ seminorm `eLpNorm`. -/
theorem eLpNorm_conformalPush {n : ℕ} {d : ℝ} (hdQ : d < (CRHeisenberg.homogDim n : ℝ))
    {a : EuclideanSpace ℂ (Fin (n + 1))} (ha : ‖a‖ < 1) (F : CSp (n + 1) → ℝ) :
    eLpNorm (conformalPush n d a ha F) (ENNReal.ofReal (CRHeisenberg.hlsExp n d)) (CVol (n + 1)) =
      eLpNorm F (ENNReal.ofReal (CRHeisenberg.hlsExp n d)) (CVol (n + 1)) := by
  set p : ℝ := CRHeisenberg.hlsExp n d; have hp : 0 < p := CRHeisenberg.hlsExp_pos hdQ
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hJ_cont : Continuous (fun ζ : CSp (n + 1) ↦ sphereAutomorphJacobian a ζ ^ (1 / p)) :=
    (continuous_sphereAutomorphJacobian ha).rpow_const fun ζ ↦
      Or.inl (sphereAutomorphJacobian_pos ha ζ).ne'
  have hmeas_iff : AEStronglyMeasurable (conformalPush n d a ha F) (CVol (n + 1)) ↔
      AEStronglyMeasurable F (CVol (n + 1)) := by
    rw [← aestronglyMeasurable_comp_sphereAutomorph_iff ha F]
    refine ⟨fun h ↦ ((hJ_cont.inv₀ fun ζ ↦ (Real.rpow_pos_of_pos
        (sphereAutomorphJacobian_pos ha ζ) _).ne').aestronglyMeasurable.mul h).congr
        (.of_forall fun ζ ↦ ?_), fun h ↦ hJ_cont.aestronglyMeasurable.mul h⟩
    simp only [Pi.mul_apply, conformalPush, Function.comp_apply]
    change (sphereAutomorphJacobian a ζ ^ (1 / p))⁻¹ *
      (sphereAutomorphJacobian a ζ ^ (1 / p) * F (sphereAutomorph a ha ζ)) = _
    exact inv_mul_cancel_left₀ (Real.rpow_pos_of_pos (sphereAutomorphJacobian_pos ha ζ) _).ne' _
  by_cases hF : AEStronglyMeasurable F (CVol (n + 1))
  · rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 ENNReal.ofReal_ne_top (hmeas_iff.mpr hF),
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 ENNReal.ofReal_ne_top hF,
      ENNReal.toReal_ofReal hp.le]; congr 1
    simp_rw [show ∀ ζ : CSp (n + 1), ‖conformalPush n d a ha F ζ‖ₑ ^ p =
        ‖F (sphereAutomorph a ha ζ)‖ₑ ^ p * ENNReal.ofReal (sphereAutomorphJacobian a ζ) from
      fun ζ ↦ by
        have hJpos := sphereAutomorphJacobian_pos ha ζ
        rw [conformalPush_def, ← ofReal_norm, norm_mul,
          Real.norm_of_nonneg (Real.rpow_pos_of_pos hJpos _).le,
          ENNReal.ofReal_mul (Real.rpow_pos_of_pos hJpos _).le,
          ENNReal.mul_rpow_of_nonneg _ _ hp.le,
          ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hJpos _),
          ← Real.rpow_mul hJpos.le, one_div_mul_cancel hp.ne', Real.rpow_one, ofReal_norm,
          mul_comm]]
    exact lintegral_sphereAutomorph ha (fun ζ ↦ ‖F ζ‖ₑ ^ p)
  · rw [eLpNorm_of_not_aestronglyMeasurable (fun h ↦ hF (hmeas_iff.mp h)),
      eLpNorm_of_not_aestronglyMeasurable hF]

/-- Preservation of $L^{p_{n, d}}(S^{2n + 1})$ membership under `conformalPush`. -/
theorem memLp_conformalPush {n : ℕ} {d : ℝ} (hdQ : d < (CRHeisenberg.homogDim n : ℝ))
    {a : EuclideanSpace ℂ (Fin (n + 1))} (ha : ‖a‖ < 1) (F : CSp (n + 1) → ℝ) :
    MemLp F (ENNReal.ofReal (CRHeisenberg.hlsExp n d)) (CVol (n + 1)) ↔
      MemLp (conformalPush n d a ha F)
        (ENNReal.ofReal (CRHeisenberg.hlsExp n d)) (CVol (n + 1)) := by
  rw [memLp_iff, memLp_iff, eLpNorm_conformalPush hdQ ha F]

/-- **Conformal invariance of the spherical Riesz bilinear pairing**: for $0 < d$ and
$\|a\| < 1$, `conformalPush n d a ha` preserves the iterated spherical Riesz integral. -/
theorem integral_sphericalRieszKernel_conformalPush {n : ℕ} {d : ℝ} (hd0 : 0 < d)
    {a : EuclideanSpace ℂ (Fin (n + 1))} (ha : ‖a‖ < 1) (F G : CSp (n + 1) → ℝ) :
    ∫ ζ, (∫ ζ', MvPolynomial.sphericalRieszKernel n (((CRHeisenberg.homogDim n : ℝ) - d) / 2)
          ζ ζ' * conformalPush n d a ha F ζ * conformalPush n d a ha G ζ' ∂CVol (n + 1))
        ∂CVol (n + 1) =
      ∫ ζ, (∫ ζ', MvPolynomial.sphericalRieszKernel n (((CRHeisenberg.homogDim n : ℝ) - d) / 2)
          ζ ζ' * F ζ * G ζ' ∂CVol (n + 1)) ∂CVol (n + 1) := by
  set γ : ℝ := ((CRHeisenberg.homogDim n : ℝ) - d) / 2
  set p : ℝ := CRHeisenberg.hlsExp n d
  set Φ := sphereAutomorph a ha
  have hQ_eq : (CRHeisenberg.homogDim n : ℝ) = 2 * ((n : ℝ) + 1) := by
    rw [CRHeisenberg.homogDim_def]; push_cast; ring
  have hγ_sub : γ - ((n : ℝ) + 1) = -d / 2 := by dsimp [γ]; rw [hQ_eq]; ring
  have h1a : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have hp_sub : 1 - 1 / p = d / (4 * ((n : ℝ) + 1)) := by
    dsimp [p]; rw [CRHeisenberg.hlsExp_def, hQ_eq]
    field_simp [show (n : ℝ) + 1 ≠ 0 by positivity]; ring
  have hker : ∀ ζ ζ' : CSp (n + 1),
      MvPolynomial.sphericalRieszKernel n γ ζ ζ' *
          sphereAutomorphJacobian a ζ ^ (1 / p) * sphereAutomorphJacobian a ζ' ^ (1 / p) =
        sphereAutomorphJacobian a ζ * (sphereAutomorphJacobian a ζ' *
          MvPolynomial.sphericalRieszKernel n γ (Φ ζ) (Φ ζ')) := by
    intro ζ ζ'
    have hdz : 0 < ‖(1 : ℂ) - inner ℂ a ζ.1‖ :=
      norm_pos_iff.mpr (one_sub_inner_ne_zero ha (mem_sphere_zero_iff_norm.mp ζ.2).le)
    have hdz' : 0 < ‖(1 : ℂ) - inner ℂ a ζ'.1‖ :=
      norm_pos_iff.mpr (one_sub_inner_ne_zero ha (mem_sphere_zero_iff_norm.mp ζ'.2).le)
    have hnorm : ‖(1 : ℂ) - inner ℂ (Φ ζ).1 (Φ ζ').1‖ =
        (1 - ‖a‖ ^ 2) / (‖(1 : ℂ) - inner ℂ a ζ.1‖ * ‖(1 : ℂ) - inner ℂ a ζ'.1‖) *
          ‖(1 : ℂ) - inner ℂ ζ.1 ζ'.1‖ := by
      rw [coe_sphereAutomorph, coe_sphereAutomorph,
        one_sub_inner_ballAutomorph ha (mem_sphere_zero_iff_norm.mp ζ.2).le
          (mem_sphere_zero_iff_norm.mp ζ'.2).le, norm_div, norm_mul, norm_mul,
        Complex.norm_of_nonneg h1a.le,
        show ‖(1 : ℂ) - inner ℂ ζ.1 a‖ = ‖(1 : ℂ) - inner ℂ a ζ.1‖ by
          rw [show (1 : ℂ) - inner ℂ ζ.1 a = star ((1 : ℂ) - inner ℂ a ζ.1) by
            simp [inner_conj_symm], norm_star]]; ring
    have hf_pos : 0 < (1 - ‖a‖ ^ 2) /
        (‖(1 : ℂ) - inner ℂ a ζ.1‖ * ‖(1 : ℂ) - inner ℂ a ζ'.1‖) := by positivity
    have hpow : MvPolynomial.sphericalRieszKernel n γ (Φ ζ) (Φ ζ') =
        ((1 - ‖a‖ ^ 2) / (‖(1 : ℂ) - inner ℂ a ζ.1‖ * ‖(1 : ℂ) - inner ℂ a ζ'.1‖)) ^ (-d / 2) *
          MvPolynomial.sphericalRieszKernel n γ ζ ζ' := by
      rw [MvPolynomial.sphericalRieszKernel_def, MvPolynomial.sphericalRieszKernel_def, hγ_sub,
        hnorm]
      rcases (norm_nonneg ((1 : ℂ) - inner ℂ ζ.1 ζ'.1)).eq_or_lt with h0 | hpos
      · rw [← h0, mul_zero, Real.zero_rpow (by linarith), mul_zero]
      · exact Real.mul_rpow hf_pos.le hpos.le
    have hJ_split : ∀ x : CSp (n + 1), sphereAutomorphJacobian a x ^ (1 - 1 / p) =
        ((1 - ‖a‖ ^ 2) / ‖(1 : ℂ) - inner ℂ a x.1‖ ^ 2) ^ (d / 4) := fun x ↦ by
      rw [sphereAutomorphJacobian_def, ← Real.rpow_natCast,
        ← Real.rpow_mul (div_nonneg h1a.le (sq_nonneg _)), hp_sub]
      congr 1; push_cast; field_simp [show (n : ℝ) + 1 ≠ 0 by positivity]
    have hcancel : sphereAutomorphJacobian a ζ ^ (1 - 1 / p) *
          sphereAutomorphJacobian a ζ' ^ (1 - 1 / p) *
          ((1 - ‖a‖ ^ 2) / (‖(1 : ℂ) - inner ℂ a ζ.1‖ * ‖(1 : ℂ) - inner ℂ a ζ'.1‖)) ^ (-d / 2) =
        1 := by
      rw [hJ_split ζ, hJ_split ζ',
        ← Real.mul_rpow (div_nonneg h1a.le (sq_nonneg _)) (div_nonneg h1a.le (sq_nonneg _)),
        show (1 - ‖a‖ ^ 2) / ‖(1 : ℂ) - inner ℂ a ζ.1‖ ^ 2 *
            ((1 - ‖a‖ ^ 2) / ‖(1 : ℂ) - inner ℂ a ζ'.1‖ ^ 2) =
          ((1 - ‖a‖ ^ 2) / (‖(1 : ℂ) - inner ℂ a ζ.1‖ * ‖(1 : ℂ) - inner ℂ a ζ'.1‖)) ^ 2 by ring,
        ← Real.rpow_natCast, ← Real.rpow_mul hf_pos.le, ← Real.rpow_add hf_pos,
        show ((2 : ℕ) : ℝ) * (d / 4) + -d / 2 = 0 by push_cast; ring, Real.rpow_zero]
    have hJp : ∀ x : CSp (n + 1), sphereAutomorphJacobian a x =
        sphereAutomorphJacobian a x ^ (1 / p) * sphereAutomorphJacobian a x ^ (1 - 1 / p) :=
      fun x ↦ by rw [← Real.rpow_add (sphereAutomorphJacobian_pos ha x), add_sub_cancel,
        Real.rpow_one]
    rw [hpow]; conv_rhs => rw [hJp ζ, hJp ζ']
    linear_combination -(sphereAutomorphJacobian a ζ ^ (1 / p) *
      sphereAutomorphJacobian a ζ' ^ (1 / p) * MvPolynomial.sphericalRieszKernel n γ ζ ζ') * hcancel
  have hpt : ∀ ζ ζ' : CSp (n + 1),
      MvPolynomial.sphericalRieszKernel n γ ζ ζ' * conformalPush n d a ha F ζ *
          conformalPush n d a ha G ζ' =
        sphereAutomorphJacobian a ζ * (sphereAutomorphJacobian a ζ' *
          (MvPolynomial.sphericalRieszKernel n γ (Φ ζ) (Φ ζ') * F (Φ ζ) * G (Φ ζ'))) :=
    fun ζ ζ' ↦ by
      dsimp only [conformalPush]
      linear_combination (F (Φ ζ) * G (Φ ζ')) * hker ζ ζ'
  simp_rw [hpt, integral_const_mul, show ∀ ζ : CSp (n + 1),
      ∫ ζ', sphereAutomorphJacobian a ζ' *
          (MvPolynomial.sphericalRieszKernel n γ (Φ ζ) (Φ ζ') * F (Φ ζ) * G (Φ ζ'))
        ∂CVol (n + 1) =
      ∫ ζ', MvPolynomial.sphericalRieszKernel n γ (Φ ζ) ζ' * F (Φ ζ) * G ζ' ∂CVol (n + 1) from
    fun ζ ↦ integral_sphereAutomorph ha
      (fun ζ' ↦ MvPolynomial.sphericalRieszKernel n γ (Φ ζ) ζ' * F (Φ ζ) * G ζ')]
  exact integral_sphereAutomorph ha
    (fun ζ ↦ ∫ ζ', MvPolynomial.sphericalRieszKernel n γ ζ ζ' * F ζ * G ζ' ∂CVol (n + 1))

end ConformalPush

/-! ### 4. Pullback of Conformal Bubbles to `CRHeisenberg.frankLiebProfile` -/

section BubblePullback

/-- **Pullback of conformal bubbles to Frank–Lieb bubbles**: pulling back a constant multiple of
`sphereAutomorphJacobian a ^ (1 / p)` along the CR Cayley transform yields a translated and
Carnot-dilated `CRHeisenberg.frankLiebProfile`. -/
theorem exists_bubble_of_sphereAutomorphJacobian {n : ℕ} (d : ℝ)
    {a : EuclideanSpace ℂ (Fin (n + 1))} (ha : ‖a‖ < 1) (c : ℝ) :
    ∃ (c' δ : ℝ) (b : CRHeisenberg n), 0 < δ ∧
      ∀ η : CRHeisenberg n,
        CRHeisenberg.cayleyJacobian η ^ (1 / CRHeisenberg.hlsExp n d) *
            (c * sphereAutomorphJacobian a (CRHeisenberg.cayleyTransform η) ^
              (1 / CRHeisenberg.hlsExp n d)) =
          c' * CRHeisenberg.frankLiebProfile n d (CRHeisenberg.dilation δ (b⁻¹ * η)) := by
  let a' : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 fun j : Fin n ↦ a j.castSucc
  let aL : ℂ := a (Fin.last n)
  have hnorm_a : ‖a‖ ^ 2 = ‖a'‖ ^ 2 + ‖aL‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc, EuclideanSpace.norm_sq_eq]
  have h1a : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have haL_lt : ‖aL‖ < 1 := by
    have : ‖aL‖ ^ 2 < 1 := by nlinarith [sq_nonneg ‖a'‖]
    nlinarith [norm_nonneg aL]
  have h1aL : (1 : ℂ) + aL ≠ 0 := fun h ↦ by
    have heq : aL = -1 := by linear_combination h
    rw [heq, norm_neg, norm_one] at haL_lt; exact lt_irrefl 1 haL_lt
  have h1aL_star : (1 : ℂ) + star aL ≠ 0 := by
    rw [show (1 : ℂ) + star aL = star ((1 : ℂ) + aL) by simp]; exact star_ne_zero.mpr h1aL
  let z0 : EuclideanSpace ℂ (Fin n) := ((1 : ℂ) + aL)⁻¹ • a'
  let t0 : ℝ := (((1 : ℂ) - star aL) / ((1 : ℂ) + star aL)).im
  let b : CRHeisenberg n := ⟨z0, t0⟩
  let δ : ℝ := ‖(1 : ℂ) + aL‖ / Real.sqrt (1 - ‖a‖ ^ 2)
  have hδ : 0 < δ := div_pos (norm_pos_iff.mpr h1aL) (Real.sqrt_pos.mpr h1a)
  have hδ_sq : δ ^ 2 = ‖(1 : ℂ) + aL‖ ^ 2 / (1 - ‖a‖ ^ 2) := by
    dsimp [δ]; rw [div_pow, Real.sq_sqrt h1a.le]
  let p : ℝ := CRHeisenberg.hlsExp n d
  let c' : ℝ := c * ((2 : ℝ) ^ (2 * n + 1)) ^ (1 / p) * δ ^ ((CRHeisenberg.homogDim n : ℝ) / p)
  refine ⟨c', δ, b, hδ, fun η ↦ ?_⟩
  have hconst : ((1 : ℂ) - star aL) / ((1 : ℂ) + star aL) -
      ((‖z0‖ ^ 2 : ℝ) : ℂ) - Complex.I * (t0 : ℂ) = ((δ⁻¹ ^ 2 : ℝ) : ℂ) := by
    have hre : (((1 : ℂ) - star aL) / ((1 : ℂ) + star aL)).re =
        (1 - ‖aL‖ ^ 2) / ‖(1 : ℂ) + aL‖ ^ 2 := by
      have hns : Complex.normSq ((1 : ℂ) + star aL) = ‖(1 : ℂ) + aL‖ ^ 2 := by
        rw [Complex.normSq_eq_norm_sq, show (1 : ℂ) + star aL = star ((1 : ℂ) + aL) by simp,
          norm_star]
      rw [Complex.div_re, hns, ← Complex.normSq_eq_norm_sq (z := aL), Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.one_re, Complex.add_re, Complex.sub_im, Complex.one_im,
        Complex.add_im, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
    have hz0_sq : ‖z0‖ ^ 2 = ‖a'‖ ^ 2 / ‖(1 : ℂ) + aL‖ ^ 2 := by
      dsimp [z0]; rw [norm_smul, norm_inv, mul_pow, inv_pow, div_eq_inv_mul]
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, zero_mul, mul_zero, sub_zero, hre, hz0_sq, inv_pow, hδ_sq, inv_div]
      rw [hnorm_a]; ring
    · simp [t0, -Complex.ofReal_pow]
  have hD_rel : CRHeisenberg.cayleyDenom η * (1 - inner ℂ a (CRHeisenberg.cayleyAmbient η)) =
      ((1 : ℂ) + star aL) * ((δ⁻¹ ^ 2 : ℝ) : ℂ) *
        CRHeisenberg.cayleyDenom (CRHeisenberg.dilation δ (b⁻¹ * η)) := by
    have hinner : inner ℂ a (CRHeisenberg.cayleyAmbient η) =
        2 * inner ℂ a' η.horiz / CRHeisenberg.cayleyDenom η +
          (2 / CRHeisenberg.cayleyDenom η - 1) * star aL := by
      rw [PiLp.inner_apply, Fin.sum_univ_castSucc]; congr 1
      · rw [PiLp.inner_apply, Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [CRHeisenberg.cayleyAmbient_castSucc, RCLike.inner_apply, a', ← Complex.star_def]
        ring
      · rw [CRHeisenberg.cayleyAmbient_last_eq, RCLike.inner_apply, ← Complex.star_def]
    have hinner_z0 : inner ℂ z0 η.horiz = inner ℂ a' η.horiz / ((1 : ℂ) + star aL) := by
      simp only [z0, inner_smul_left, map_inv₀, map_add, map_one, ← Complex.star_def,
        div_eq_inv_mul]
    have hnorm_diff : ‖(b⁻¹ * η).horiz‖ ^ 2 =
        ‖η.horiz‖ ^ 2 + ‖z0‖ ^ 2 - 2 * (inner ℂ z0 η.horiz).re := by
      rw [show (b⁻¹ * η).horiz = η.horiz - z0 by simp [b, sub_eq_add_neg, add_comm],
        norm_sub_sq (𝕜 := ℂ), ← inner_conj_symm z0 η.horiz]
      simp only [RCLike.re_to_complex, Complex.conj_re]; ring
    have hvert_diff : (b⁻¹ * η).vert = η.vert - t0 + 2 * (inner ℂ z0 η.horiz).im := by
      simp only [CRHeisenberg.mul_vert, CRHeisenberg.inv_vert, CRHeisenberg.inv_horiz, b,
        inner_neg_right, Complex.neg_im]
      rw [← inner_conj_symm z0 η.horiz, Complex.conj_im]; ring
    have hD_dil : ((δ⁻¹ ^ 2 : ℝ) : ℂ) *
          CRHeisenberg.cayleyDenom (CRHeisenberg.dilation δ (b⁻¹ * η)) =
        ((δ⁻¹ ^ 2 : ℝ) : ℂ) + ((‖(b⁻¹ * η).horiz‖ ^ 2 : ℝ) : ℂ) -
          Complex.I * ((b⁻¹ * η).vert : ℂ) := by
      have hnh : ‖(CRHeisenberg.dilation δ (b⁻¹ * η)).horiz‖ ^ 2 =
          δ ^ 2 * ‖(b⁻¹ * η).horiz‖ ^ 2 := by
        rw [CRHeisenberg.dilation_horiz, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      rw [CRHeisenberg.cayleyDenom_def, hnh, CRHeisenberg.dilation_vert]; apply Complex.ext
      · simp [-Complex.ofReal_pow, inv_pow]; field_simp [hδ.ne']
      · simp [-Complex.ofReal_pow, inv_pow]; field_simp [hδ.ne']; ring
    have h2inner : (2 : ℂ) * ((inner ℂ z0 η.horiz).re : ℂ) +
        Complex.I * (2 * ((inner ℂ z0 η.horiz).im : ℂ)) = 2 * inner ℂ z0 η.horiz := by
      apply Complex.ext <;> simp
    have hD_rhs : ((δ⁻¹ ^ 2 : ℝ) : ℂ) + ((‖(b⁻¹ * η).horiz‖ ^ 2 : ℝ) : ℂ) -
          Complex.I * ((b⁻¹ * η).vert : ℂ) =
        ((1 : ℂ) - star aL) / ((1 : ℂ) + star aL) + ((‖η.horiz‖ ^ 2 : ℝ) : ℂ) -
          2 * inner ℂ z0 η.horiz - Complex.I * (η.vert : ℂ) := by
      rw [← hconst, hnorm_diff, hvert_diff]; push_cast; linear_combination -h2inner
    rw [mul_assoc, hD_dil, hD_rhs, hinner_z0, hinner]
    field_simp [CRHeisenberg.cayleyDenom_ne_zero η, h1aL_star]
    rw [CRHeisenberg.cayleyDenom_def]; push_cast; ring
  have hrho_rel : CRHeisenberg.cayleyRho η *
        (‖(1 : ℂ) - inner ℂ a (CRHeisenberg.cayleyAmbient η)‖ ^ 2 / (1 - ‖a‖ ^ 2)) =
      δ⁻¹ ^ 2 * CRHeisenberg.cayleyRho (CRHeisenberg.dilation δ (b⁻¹ * η)) := by
    have hns := congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) hD_rel
    simp only [norm_mul, mul_pow, CRHeisenberg.norm_cayleyDenom,
      Real.sq_sqrt (CRHeisenberg.cayleyRho_pos _).le,
      show ‖(1 : ℂ) + star aL‖ = ‖(1 : ℂ) + aL‖ by
        rw [show (1 : ℂ) + star aL = star ((1 : ℂ) + aL) by simp, norm_star],
      Complex.norm_of_nonneg (sq_nonneg δ⁻¹)] at hns
    rw [← mul_div_assoc, show CRHeisenberg.cayleyRho η *
          ‖(1 : ℂ) - inner ℂ a (CRHeisenberg.cayleyAmbient η)‖ ^ 2 =
        ‖(1 : ℂ) + aL‖ ^ 2 * (δ⁻¹ ^ 2) ^ 2 *
          CRHeisenberg.cayleyRho (CRHeisenberg.dilation δ (b⁻¹ * η)) by linarith,
      show (δ⁻¹ ^ 2) ^ 2 = (δ ^ 2)⁻¹ * δ⁻¹ ^ 2 by ring, hδ_sq]
    field_simp [h1a.ne', hδ.ne', norm_ne_zero_iff.mpr h1aL]
  have hQ_eq : (CRHeisenberg.homogDim n : ℝ) = 2 * ((n + 1 : ℕ) : ℝ) := by
    rw [CRHeisenberg.homogDim_def]; push_cast; ring
  have hexp : -(((n + 1 : ℕ) : ℝ) * (1 / p)) = -(2 * (CRHeisenberg.homogDim n : ℝ) - d) / 4 := by
    dsimp [p]; rw [CRHeisenberg.hlsExp_def, CRHeisenberg.homogDim_def]
    push_cast; field_simp [show (0 : ℝ) < 2 * (2 * (n : ℝ) + 2) by positivity |>.ne']; ring
  have hjac_comb : CRHeisenberg.cayleyJacobian η ^ (1 / p) *
        sphereAutomorphJacobian a (CRHeisenberg.cayleyTransform η) ^ (1 / p) =
      ((2 : ℝ) ^ (2 * n + 1)) ^ (1 / p) * δ ^ ((CRHeisenberg.homogDim n : ℝ) / p) *
        CRHeisenberg.frankLiebProfile n d (CRHeisenberg.dilation δ (b⁻¹ * η)) := by
    rw [CRHeisenberg.cayleyJacobian_def, sphereAutomorphJacobian_def,
      CRHeisenberg.coe_cayleyTransform,
      ← Real.mul_rpow (div_nonneg (by positivity) (pow_nonneg (CRHeisenberg.cayleyRho_pos η).le _))
        (pow_nonneg (div_nonneg h1a.le (sq_nonneg _)) _)]
    have hinside : (2 : ℝ) ^ (2 * n + 1) / CRHeisenberg.cayleyRho η ^ (n + 1) *
          ((1 - ‖a‖ ^ 2) / ‖(1 : ℂ) - inner ℂ a (CRHeisenberg.cayleyAmbient η)‖ ^ 2) ^ (n + 1) =
        (2 : ℝ) ^ (2 * n + 1) * ((δ ^ 2) ^ (n + 1) *
          (CRHeisenberg.cayleyRho (CRHeisenberg.dilation δ (b⁻¹ * η)))⁻¹ ^ (n + 1)) := by
      have h1 : (δ⁻¹ ^ 2 * CRHeisenberg.cayleyRho (CRHeisenberg.dilation δ (b⁻¹ * η)))⁻¹ ^ (n + 1) =
          (δ ^ 2) ^ (n + 1) *
            (CRHeisenberg.cayleyRho (CRHeisenberg.dilation δ (b⁻¹ * η)))⁻¹ ^ (n + 1) := by
        rw [mul_inv, inv_pow, inv_inv, mul_pow]
      rw [← h1, ← hrho_rel, mul_inv, inv_div, mul_pow, div_pow, div_eq_mul_inv, div_eq_mul_inv,
        inv_pow]; ring
    have hnn1 : 0 ≤ (δ ^ 2) ^ (n + 1) := by positivity
    have hnn2 : 0 ≤ (CRHeisenberg.cayleyRho (CRHeisenberg.dilation δ (b⁻¹ * η)))⁻¹ ^ (n + 1) :=
      pow_nonneg (inv_nonneg.mpr (CRHeisenberg.cayleyRho_pos _).le) _
    have hρpos := CRHeisenberg.cayleyRho_pos (CRHeisenberg.dilation δ (b⁻¹ * η))
    rw [hinside, Real.mul_rpow (by positivity) (mul_nonneg hnn1 hnn2), Real.mul_rpow hnn1 hnn2,
      ← pow_mul, ← Real.rpow_natCast δ, ← Real.rpow_mul hδ.le,
      show ((2 * (n + 1) : ℕ) : ℝ) * (1 / p) = (CRHeisenberg.homogDim n : ℝ) / p by
        rw [hQ_eq]; push_cast; ring,
      inv_pow, ← Real.rpow_natCast (CRHeisenberg.cayleyRho _), ← Real.rpow_neg hρpos.le,
      ← Real.rpow_mul hρpos.le, neg_mul, hexp, CRHeisenberg.frankLiebProfile_eq_cayleyRho_rpow,
      mul_assoc]
  calc _ = c * (CRHeisenberg.cayleyJacobian η ^ (1 / p) *
            sphereAutomorphJacobian a (CRHeisenberg.cayleyTransform η) ^ (1 / p)) := by ring
    _ = c' * CRHeisenberg.frankLiebProfile n d (CRHeisenberg.dilation δ (b⁻¹ * η)) := by
        rw [hjac_comb]; dsimp [c']; ring

end BubblePullback

/-! ### 5. Hersch–Szegő Centering Theorem via the Douady–Earle Variational Functional -/

section Centering

variable {n : ℕ}

private lemma toSphere_singleton_eq_zero (x : CSp (n + 1)) : (CVol (n + 1)) {x} = 0 := by
  rw [Measure.toSphere_apply' _ (measurableSet_singleton x)]
  let S := Submodule.span ℝ ({x.1} : Set (EuclideanSpace ℂ (Fin (n + 1))))
  have hne_top : S ≠ ⊤ := fun htop ↦ by
    have hfr := congrArg (fun M : Submodule ℝ (EuclideanSpace ℂ (Fin (n + 1))) ↦
      Module.finrank ℝ M) htop
    have hle : Module.finrank ℝ S ≤ 1 := finrank_span_le_card _ |>.trans (by simp)
    have hfull : Module.finrank ℝ (EuclideanSpace ℂ (Fin (n + 1))) = 2 * (n + 1) := by
      have hm := Module.finrank_mul_finrank ℝ ℂ (EuclideanSpace ℂ (Fin (n + 1)))
      rw [Complex.finrank_real_complex, finrank_euclideanSpace_fin] at hm; exact hm.symm
    rw [finrank_top, hfull] at hfr; omega
  have hsub : Set.Ioo (0 : ℝ) 1 • ((Subtype.val : CSp (n + 1) → _) '' {x}) ⊆ (S : Set _) := by
    rintro _ ⟨r, _, _, ⟨y, hy, rfl⟩, rfl⟩
    rw [Set.mem_singleton_iff.mp hy]; exact Submodule.smul_mem S r (Submodule.subset_span rfl)
  rw [measure_mono_null hsub (Measure.addHaar_submodule volume S hne_top), mul_zero]

private lemma one_sub_inner_sphere_ne_zero_of_ne {e ζ : CSp (n + 1)} (hne : ζ ≠ e) :
    (1 : ℂ) - inner ℂ e.1 ζ.1 ≠ 0 := by
  intro h0
  have hdist : ‖e.1 - ζ.1‖ ^ 2 = 0 := by
    rw [norm_sub_sq (𝕜 := ℂ), mem_sphere_zero_iff_norm.mp e.2,
      mem_sphere_zero_iff_norm.mp ζ.2, (sub_eq_zero.mp h0).symm]
    norm_num
  exact hne (Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdist))).symm)

private noncomputable def douadyEarle (w : CSp (n + 1) → ℝ)
    (a : EuclideanSpace ℂ (Fin (n + 1))) : ℝ :=
  ∫ ζ, Real.log (‖(1 : ℂ) - inner ℂ a ζ.1‖ ^ 2 / (1 - ‖a‖ ^ 2)) * w ζ ∂CVol (n + 1)

private lemma log_factor_bound {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R < 1)
    {a : EuclideanSpace ℂ (Fin (n + 1))} (ha : ‖a‖ ≤ R) (ζ : CSp (n + 1)) :
    |Real.log (‖(1 : ℂ) - inner ℂ a ζ.1‖ ^ 2 / (1 - ‖a‖ ^ 2))| ≤
      max |Real.log ((1 - R) ^ 2)| |Real.log (4 / (1 - R ^ 2))| := by
  have hζ : ‖ζ.1‖ ≤ 1 := (mem_sphere_zero_iff_norm.mp ζ.2).le
  have hlow_n : 1 - R ≤ ‖(1 : ℂ) - inner ℂ a ζ.1‖ := by
    linarith [one_sub_norm_le_norm_one_sub_inner (a := a) hζ]
  have hhi_n : ‖(1 : ℂ) - inner ℂ a ζ.1‖ ≤ 2 := by
    have hcs : ‖inner ℂ a ζ.1‖ ≤ 1 :=
      (norm_inner_le_norm a ζ.1).trans (by nlinarith [norm_nonneg a])
    linarith [norm_sub_le (1 : ℂ) (inner ℂ a ζ.1), norm_one (α := ℂ)]
  have h1R : 0 < 1 - R := sub_pos.mpr hR1; have h1R2 : 0 < 1 - R ^ 2 := by nlinarith
  have h1a2 : 1 - R ^ 2 ≤ 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have hquot_lo : (1 - R) ^ 2 ≤ ‖(1 : ℂ) - inner ℂ a ζ.1‖ ^ 2 / (1 - ‖a‖ ^ 2) := by
    calc (1 - R) ^ 2 = (1 - R) ^ 2 / 1 := (div_one _).symm
      _ ≤ _ := div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ h1R.le hlow_n 2)
          (lt_of_lt_of_le h1R2 h1a2) (by nlinarith [sq_nonneg ‖a‖])
  have hquot_hi : ‖(1 : ℂ) - inner ℂ a ζ.1‖ ^ 2 / (1 - ‖a‖ ^ 2) ≤ 4 / (1 - R ^ 2) := by
    calc _ ≤ 2 ^ 2 / (1 - R ^ 2) :=
          div_le_div₀ (by positivity) (pow_le_pow_left₀ (norm_nonneg _) hhi_n 2) h1R2 h1a2
      _ = _ := by norm_num
  have hlog_lo := Real.log_le_log (sq_pos_of_pos h1R) hquot_lo
  have hlog_hi := Real.log_le_log (lt_of_lt_of_le (sq_pos_of_pos h1R) hquot_lo) hquot_hi
  rw [abs_le]
  exact ⟨by linarith [neg_le_neg (le_max_left |Real.log ((1 - R) ^ 2)|
      |Real.log (4 / (1 - R ^ 2))|), neg_abs_le (Real.log ((1 - R) ^ 2))],
    hlog_hi.trans ((le_abs_self _).trans (le_max_right _ _))⟩

private lemma integrable_douadyEarle_integrand {w : CSp (n + 1) → ℝ} (hw_nn : ∀ ζ, 0 ≤ w ζ)
    (hw_int : Integrable w (CVol (n + 1))) {a : EuclideanSpace ℂ (Fin (n + 1))} (ha : ‖a‖ < 1) :
    Integrable (fun ζ : CSp (n + 1) ↦
      Real.log (‖(1 : ℂ) - inner ℂ a ζ.1‖ ^ 2 / (1 - ‖a‖ ^ 2)) * w ζ) (CVol (n + 1)) := by
  let M : ℝ := max |Real.log ((1 - ‖a‖) ^ 2)| |Real.log (4 / (1 - ‖a‖ ^ 2))|
  have hcont : Continuous (fun ζ : CSp (n + 1) ↦
      Real.log (‖(1 : ℂ) - inner ℂ a ζ.1‖ ^ 2 / (1 - ‖a‖ ^ 2))) :=
    ((((continuous_const.sub (continuous_const.inner continuous_subtype_val)).norm).pow 2).div_const
      _).log fun ζ ↦ (div_pos (sq_pos_of_pos (norm_pos_iff.mpr
        (one_sub_inner_ne_zero ha (mem_sphere_zero_iff_norm.mp ζ.2).le)))
        (by nlinarith [norm_nonneg a])).ne'
  refine (hw_int.const_mul M).mono' (hcont.aestronglyMeasurable.mul hw_int.aestronglyMeasurable)
    (.of_forall fun ζ ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn ζ)]
  exact mul_le_mul_of_nonneg_right (log_factor_bound (norm_nonneg a) ha le_rfl ζ) (hw_nn ζ)

private lemma continuousOn_douadyEarle {w : CSp (n + 1) → ℝ} (hw_nn : ∀ ζ, 0 ≤ w ζ)
    (hw_int : Integrable w (CVol (n + 1))) :
    ContinuousOn (douadyEarle w) (Metric.ball 0 1) := by
  intro a₀ ha₀; rw [Metric.mem_ball, dist_zero_right] at ha₀
  let R : ℝ := (‖a₀‖ + 1) / 2
  have hR0 : 0 ≤ R := by dsimp [R]; linarith [norm_nonneg a₀]
  have hR1 : R < 1 := by dsimp [R]; linarith
  have ha₀R : ‖a₀‖ < R := by dsimp [R]; linarith
  let M : ℝ := max |Real.log ((1 - R) ^ 2)| |Real.log (4 / (1 - R ^ 2))|
  have hnhds : Metric.ball (0 : EuclideanSpace ℂ (Fin (n + 1))) R ∈ 𝓝 a₀ :=
    Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr ha₀R)
  refine (MeasureTheory.continuousAt_of_dominated (μ := CVol (n + 1))
    (F := fun a (ζ : CSp (n + 1)) ↦
      Real.log (‖(1 : ℂ) - inner ℂ a ζ.1‖ ^ 2 / (1 - ‖a‖ ^ 2)) * w ζ)
    (bound := fun ζ ↦ M * w ζ)
    (Filter.eventually_of_mem hnhds fun a ha ↦
      (integrable_douadyEarle_integrand hw_nn hw_int ((mem_ball_zero_iff.mp ha).trans hR1)).1)
    (Filter.eventually_of_mem hnhds fun a ha ↦ .of_forall fun ζ ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn ζ)]
      exact mul_le_mul_of_nonneg_right
        (log_factor_bound hR0 hR1 (mem_ball_zero_iff.mp ha).le ζ) (hw_nn ζ))
    (hw_int.const_mul M) (.of_forall fun ζ ↦ ?_)).continuousWithinAt
  have hnum : ContinuousAt (fun a : EuclideanSpace ℂ (Fin (n + 1)) ↦
      ‖(1 : ℂ) - inner ℂ a ζ.1‖ ^ 2) a₀ :=
    (((continuous_const.sub (continuous_id.inner continuous_const)).norm).pow 2).continuousAt
  have hden : ContinuousAt (fun a : EuclideanSpace ℂ (Fin (n + 1)) ↦ 1 - ‖a‖ ^ 2) a₀ :=
    (continuous_const.sub (continuous_norm.pow 2)).continuousAt
  have hq_pos : 0 < ‖(1 : ℂ) - inner ℂ a₀ ζ.1‖ ^ 2 / (1 - ‖a₀‖ ^ 2) :=
    div_pos (sq_pos_of_pos (norm_pos_iff.mpr
      (one_sub_inner_ne_zero ha₀ (mem_sphere_zero_iff_norm.mp ζ.2).le)))
      (by nlinarith [norm_nonneg a₀])
  exact ((hnum.div hden (by nlinarith [norm_nonneg a₀])).log hq_pos.ne').mul continuousAt_const

private lemma exists_small_cap_mass {w : CSp (n + 1) → ℝ} (hw_nn : ∀ ζ, 0 ≤ w ζ)
    (hw_int : Integrable w (CVol (n + 1))) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ e : CSp (n + 1),
      ∫ ζ in {ζ : CSp (n + 1) | ‖(1 : ℂ) - inner ℂ e.1 ζ.1‖ < δ}, w ζ ∂CVol (n + 1) ≤ 1 / 4 := by
  by_contra h; push Not at h
  choose e he using fun k : ℕ ↦ h (1 / ((k : ℝ) + 1)) (by positivity)
  obtain ⟨e₀, -, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_univ : IsCompact (Set.univ : Set (CSp (n + 1)))).tendsto_subseq
      (fun k ↦ Set.mem_univ (e k))
  let S : ℕ → Set (CSp (n + 1)) := fun k ↦
    {ζ : CSp (n + 1) | ‖(1 : ℂ) - inner ℂ (e (φ k)).1 ζ.1‖ < 1 / ((φ k : ℝ) + 1)}
  have hS_meas : ∀ k, MeasurableSet (S k) := fun k ↦
    (isOpen_lt ((continuous_const.sub (continuous_const.inner continuous_subtype_val)).norm)
      continuous_const).measurableSet
  let f : ℕ → CSp (n + 1) → ℝ := fun k ↦ (S k).indicator w
  have hf_lim : ∀ᵐ ζ ∂CVol (n + 1), Tendsto (fun k ↦ f k ζ) atTop (𝓝 0) := by
    have hae_ne : ∀ᵐ ζ ∂CVol (n + 1), ζ ≠ e₀ := by
      rw [ae_iff]; simpa using toSphere_singleton_eq_zero e₀
    filter_upwards [hae_ne] with ζ hζ
    set c : ℝ := ‖(1 : ℂ) - inner ℂ e₀.1 ζ.1‖
    have hc : 0 < c := norm_pos_iff.mpr (one_sub_inner_sphere_ne_zero_of_ne hζ)
    have hcont : Continuous (fun x : CSp (n + 1) ↦ ‖(1 : ℂ) - inner ℂ x.1 ζ.1‖) :=
      (continuous_const.sub (continuous_subtype_val.inner continuous_const)).norm
    have hlim1 : Tendsto (fun k ↦ ‖(1 : ℂ) - inner ℂ (e (φ k)).1 ζ.1‖) atTop (𝓝 c) :=
      (hcont.tendsto e₀).comp hφ_lim
    have hlim2 : Tendsto (fun k ↦ 1 / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hlim1.eventually (Ioi_mem_nhds (by linarith : c / 2 < c)),
      hlim2.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < c / 2))] with k hk1 hk2
    have hnot : ζ ∉ S k := by
      change ¬ ‖(1 : ℂ) - inner ℂ (e (φ k)).1 ζ.1‖ < 1 / ((φ k : ℝ) + 1); linarith
    simp [f, hnot]
  have hint_lim := MeasureTheory.tendsto_integral_of_dominated_convergence w
    (fun k ↦ hw_int.aestronglyMeasurable.indicator (hS_meas k)) hw_int
    (fun k ↦ .of_forall fun ζ ↦ by
      by_cases hζ : ζ ∈ S k <;> simp [hζ, abs_of_nonneg (hw_nn ζ), hw_nn ζ]) hf_lim
  simp only [integral_zero] at hint_lim
  rcases (hint_lim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))).exists with ⟨k, hk⟩
  linarith [show 1 / 4 < ∫ ζ, f k ζ ∂CVol (n + 1) by
    rw [integral_indicator (hS_meas k)]; exact he (φ k)]

private lemma exists_douadyEarle_global_min {w : CSp (n + 1) → ℝ} (hw_nn : ∀ ζ, 0 ≤ w ζ)
    (hw_int : Integrable w (CVol (n + 1))) (hw_one : ∫ ζ, w ζ ∂CVol (n + 1) = 1) :
    ∃ a₀ : EuclideanSpace ℂ (Fin (n + 1)), ‖a₀‖ < 1 ∧
      ∀ a : EuclideanSpace ℂ (Fin (n + 1)), ‖a‖ < 1 → douadyEarle w a₀ ≤ douadyEarle w a := by
  obtain ⟨δ, hδ, hcap⟩ := exists_small_cap_mass hw_nn hw_int
  let C : ℝ := |Real.log (δ ^ 2 / 4)| + Real.log 4 + 1
  have hC_pos : 0 < C := by
    dsimp [C]; linarith [abs_nonneg (Real.log (δ ^ 2 / 4)),
      Real.log_pos (by norm_num : (1 : ℝ) < 4)]
  let ε : ℝ := min (1 / 2) (Real.exp (-2 * C))
  have hε_pos : 0 < ε := lt_min (by norm_num) (Real.exp_pos _)
  let R : ℝ := max (max (1 / 2) (1 - δ / 2)) (Real.sqrt (1 - ε))
  have hR_lt1 : R < 1 := max_lt (max_lt (by norm_num) (by linarith))
    (by rw [Real.sqrt_lt' zero_lt_one]; linarith)
  have hR_nn : 0 ≤ R := le_trans (by norm_num) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hΨ0 : douadyEarle w 0 = 0 := by simp [douadyEarle]
  have hcoerc : ∀ a : EuclideanSpace ℂ (Fin (n + 1)), R ≤ ‖a‖ → ‖a‖ < 1 → 0 < douadyEarle w a := by
    intro a haR ha1
    have ha_pos : 0 < ‖a‖ := by
      have : (1 / 2 : ℝ) ≤ R := le_trans (le_max_left _ _) (le_max_left _ _); linarith
    have ha_ge : 1 - δ / 2 ≤ ‖a‖ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) haR
    let e : CSp (n + 1) := ⟨(‖a‖⁻¹ : ℝ) • a, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_pos.mpr ha_pos).le]
      exact inv_mul_cancel₀ ha_pos.ne'⟩
    let S : Set (CSp (n + 1)) := {ζ : CSp (n + 1) | ‖(1 : ℂ) - inner ℂ e.1 ζ.1‖ < δ}
    have hS_meas : MeasurableSet S :=
      (isOpen_lt ((continuous_const.sub (continuous_const.inner continuous_subtype_val)).norm)
        continuous_const).measurableSet
    have h1a : 0 < 1 - ‖a‖ := sub_pos.mpr ha1; have h1a2 : 0 < 1 - ‖a‖ ^ 2 := by nlinarith
    have hint := integrable_douadyEarle_integrand hw_nn hw_int ha1
    let g : CSp (n + 1) → ℝ := fun ζ ↦
      Real.log (‖(1 : ℂ) - inner ℂ a ζ.1‖ ^ 2 / (1 - ‖a‖ ^ 2)) * w ζ
    have hsplit : douadyEarle w a = (∫ ζ in S, g ζ ∂CVol (n + 1)) + ∫ ζ in Sᶜ, g ζ ∂CVol (n + 1) :=
      (integral_add_compl hS_meas hint).symm
    have hS_low : (Real.log (1 - ‖a‖ ^ 2) - Real.log 4) * (∫ ζ in S, w ζ ∂CVol (n + 1)) ≤
        ∫ ζ in S, g ζ ∂CVol (n + 1) := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on (hw_int.integrableOn.const_mul _) hint.integrableOn hS_meas
        fun ζ _ ↦ mul_le_mul_of_nonneg_right ?_ (hw_nn ζ)
      have hsq : (1 - ‖a‖) ^ 2 ≤ ‖(1 : ℂ) - inner ℂ a ζ.1‖ ^ 2 := pow_le_pow_left₀ h1a.le
        (one_sub_norm_le_norm_one_sub_inner (a := a) (mem_sphere_zero_iff_norm.mp ζ.2).le) 2
      rw [← Real.log_div h1a2.ne' (by norm_num)]
      refine Real.log_le_log (by positivity) ?_; rw [div_le_div_iff₀ (by norm_num) h1a2]
      nlinarith [sq_nonneg (1 - ‖a‖)]
    have hSc_low : (Real.log (δ ^ 2 / 4) - Real.log (1 - ‖a‖ ^ 2)) *
          (∫ ζ in Sᶜ, w ζ ∂CVol (n + 1)) ≤ ∫ ζ in Sᶜ, g ζ ∂CVol (n + 1) := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on (hw_int.integrableOn.const_mul _) hint.integrableOn hS_meas.compl
        fun ζ hζ ↦ mul_le_mul_of_nonneg_right ?_ (hw_nn ζ)
      have hge : δ ≤ ‖(1 : ℂ) - inner ℂ e.1 ζ.1‖ := not_lt.mp hζ
      have hdiff : ‖((1 : ℂ) - inner ℂ e.1 ζ.1) - ((1 : ℂ) - inner ℂ a ζ.1)‖ ≤ 1 - ‖a‖ := by
        rw [show ((1 : ℂ) - inner ℂ e.1 ζ.1) - ((1 : ℂ) - inner ℂ a ζ.1) =
            inner ℂ (a - e.1) ζ.1 by simp [inner_sub_left]]
        calc _ ≤ ‖a - e.1‖ * ‖ζ.1‖ := norm_inner_le_norm _ _
          _ = ‖((‖a‖ - 1 : ℝ)) • e.1‖ := by
              rw [mem_sphere_zero_iff_norm.mp ζ.2, mul_one]; congr 1; dsimp [e]
              rw [smul_smul, show (‖a‖ - 1) * ‖a‖⁻¹ = 1 - ‖a‖⁻¹ by field_simp [ha_pos.ne'],
                sub_smul, one_smul]
          _ = 1 - ‖a‖ := by
              rw [norm_smul, mem_sphere_zero_iff_norm.mp e.2, mul_one, Real.norm_eq_abs,
                abs_of_nonpos (by linarith)]; ring
      have hlo : δ / 2 ≤ ‖(1 : ℂ) - inner ℂ a ζ.1‖ := by
        linarith [norm_sub_norm_le ((1 : ℂ) - inner ℂ e.1 ζ.1) ((1 : ℂ) - inner ℂ a ζ.1)]
      rw [← Real.log_div (by positivity) h1a2.ne']
      refine Real.log_le_log (by positivity) (div_le_div_of_nonneg_right ?_ h1a2.le)
      linarith [pow_le_pow_left₀ (by positivity : 0 ≤ δ / 2) hlo 2]
    set mS := ∫ ζ in S, w ζ ∂CVol (n + 1); set mSc := ∫ ζ in Sᶜ, w ζ ∂CVol (n + 1)
    have hm_sum : mS + mSc = 1 := (integral_add_compl hS_meas hw_int).trans hw_one
    have hmS_nn : 0 ≤ mS := setIntegral_nonneg hS_meas fun ζ _ ↦ hw_nn ζ
    have hmSc_nn : 0 ≤ mSc := setIntegral_nonneg hS_meas.compl fun ζ _ ↦ hw_nn ζ
    have hmS_le : mS ≤ 1 / 4 := hcap e
    have hlog_neg : 2 * C ≤ -Real.log (1 - ‖a‖ ^ 2) := by
      have h1a2_le : 1 - ‖a‖ ^ 2 ≤ ε := by
        have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_trans (le_max_right _ _) haR) 2
        rw [Real.sq_sqrt (by linarith [min_le_left (1 / 2 : ℝ) (Real.exp (-2 * C))])] at hsq
        linarith
      linarith [show Real.log (1 - ‖a‖ ^ 2) ≤ -2 * C by
        simpa [Real.log_exp] using Real.log_le_log h1a2 (h1a2_le.trans (min_le_right _ _))]
    have hterm1 : -|Real.log (δ ^ 2 / 4)| ≤ Real.log (δ ^ 2 / 4) * mSc := by
      nlinarith [neg_abs_le (Real.log (δ ^ 2 / 4)), abs_nonneg (Real.log (δ ^ 2 / 4))]
    have hterm2 : -Real.log 4 ≤ -(Real.log 4 * mS) := by
      nlinarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]
    have hmain : C ≤ (mSc - mS) * (-Real.log (1 - ‖a‖ ^ 2)) := by nlinarith
    dsimp [C] at hmain hC_pos ⊢; linarith
  have hsub : Metric.closedBall (0 : EuclideanSpace ℂ (Fin (n + 1))) R ⊆ Metric.ball 0 1 :=
    fun a ha ↦ mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp ha).trans_lt hR_lt1)
  obtain ⟨a₀, ha₀_mem, ha₀_min⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℂ (Fin (n + 1))) R).exists_isMinOn
      ⟨0, by simp [hR_nn]⟩ ((continuousOn_douadyEarle hw_nn hw_int).mono hsub)
  have ha₀_le0 : douadyEarle w a₀ ≤ 0 := by rw [← hΨ0]; exact ha₀_min (by simp [hR_nn])
  refine ⟨a₀, mem_ball_zero_iff.mp (hsub ha₀_mem), fun a ha ↦ ?_⟩
  by_cases haR : ‖a‖ ≤ R
  · exact ha₀_min (mem_closedBall_zero_iff.mpr haR)
  · exact ha₀_le0.trans (hcoerc a (not_le.mp haR).le ha).le

private lemma douadyEarle_comp_ballAutomorph {w : CSp (n + 1) → ℝ} (hw_nn : ∀ ζ, 0 ≤ w ζ)
    (hw_int : Integrable w (CVol (n + 1))) {a₀ b : EuclideanSpace ℂ (Fin (n + 1))}
    (ha₀ : ‖a₀‖ < 1) (hb : ‖b‖ < 1) :
    let w₀ : CSp (n + 1) → ℝ := fun ζ ↦
      sphereAutomorphJacobian a₀ ζ * w (sphereAutomorph a₀ ha₀ ζ)
    douadyEarle w₀ b + douadyEarle w a₀ = douadyEarle w (ballAutomorph a₀ b) := by
  intro w₀
  have h1a₀ : 0 < 1 - ‖a₀‖ ^ 2 := by nlinarith [norm_nonneg a₀]
  have h1b : 0 < 1 - ‖b‖ ^ 2 := by nlinarith [norm_nonneg b]
  have hcocycle : ∀ ζ : CSp (n + 1),
      ‖(1 : ℂ) - inner ℂ (ballAutomorph a₀ b) ζ.1‖ ^ 2 / (1 - ‖ballAutomorph a₀ b‖ ^ 2) =
        (‖(1 : ℂ) - inner ℂ b (sphereAutomorph a₀ ha₀ ζ).1‖ ^ 2 / (1 - ‖b‖ ^ 2)) *
          (‖(1 : ℂ) - inner ℂ a₀ ζ.1‖ ^ 2 / (1 - ‖a₀‖ ^ 2)) := by
    intro ζ; have hζ_le : ‖ζ.1‖ ≤ 1 := (mem_sphere_zero_iff_norm.mp ζ.2).le
    have hid := one_sub_inner_ballAutomorph ha₀ hb.le
      (mem_sphere_zero_iff_norm.mp (sphereAutomorph a₀ ha₀ ζ).2).le
    rw [coe_sphereAutomorph, ballAutomorph_invol ha₀ hζ_le,
      one_sub_inner_left_ballAutomorph ha₀ hζ_le] at hid
    have hba₀ : (1 : ℂ) - inner ℂ b a₀ ≠ 0 := by
      rw [show (1 : ℂ) - inner ℂ b a₀ = star ((1 : ℂ) - inner ℂ a₀ b) by simp [inner_conj_symm]]
      exact star_ne_zero.mpr (one_sub_inner_ne_zero ha₀ hb.le)
    have hsimpl : (1 : ℂ) - inner ℂ (ballAutomorph a₀ b) ζ.1 =
        ((1 : ℂ) - inner ℂ b (ballAutomorph a₀ ζ.1)) * ((1 : ℂ) - inner ℂ a₀ ζ.1) /
          ((1 : ℂ) - inner ℂ b a₀) := by
      rw [hid]
      field_simp [Complex.ofReal_ne_zero.mpr h1a₀.ne', one_sub_inner_ne_zero ha₀ hζ_le, hba₀]
      exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr h1a₀.ne')
    rw [hsimpl, one_sub_norm_sq_ballAutomorph ha₀ hb.le, norm_div, norm_mul, div_pow, mul_pow,
      show ‖(1 : ℂ) - inner ℂ b a₀‖ = ‖(1 : ℂ) - inner ℂ a₀ b‖ by
        rw [show (1 : ℂ) - inner ℂ b a₀ = star ((1 : ℂ) - inner ℂ a₀ b) by simp [inner_conj_symm],
          norm_star], coe_sphereAutomorph]
    field_simp [h1a₀.ne', h1b.ne', norm_ne_zero_iff.mpr (one_sub_inner_ne_zero ha₀ hb.le)]
  have hw₀_nn : ∀ ζ, 0 ≤ w₀ ζ := fun ζ ↦ mul_nonneg (sphereAutomorphJacobian_pos ha₀ ζ).le (hw_nn _)
  have hw₀_int : Integrable w₀ (CVol (n + 1)) := (integrable_sphereAutomorph_iff ha₀ w).mp hw_int
  have hshift : douadyEarle w₀ b =
      ∫ ζ, Real.log (‖(1 : ℂ) - inner ℂ b (sphereAutomorph a₀ ha₀ ζ).1‖ ^ 2 / (1 - ‖b‖ ^ 2)) *
        w ζ ∂CVol (n + 1) := by
    rw [← integral_sphereAutomorph ha₀ (fun ζ ↦
      Real.log (‖(1 : ℂ) - inner ℂ b (sphereAutomorph a₀ ha₀ ζ).1‖ ^ 2 / (1 - ‖b‖ ^ 2)) * w ζ)]
    exact integral_congr_ae (.of_forall fun ζ ↦ by
      simp only [smul_eq_mul, sphereAutomorph_invol, w₀]; ring)
  have hint1 : Integrable (fun ζ : CSp (n + 1) ↦
      Real.log (‖(1 : ℂ) - inner ℂ b (sphereAutomorph a₀ ha₀ ζ).1‖ ^ 2 / (1 - ‖b‖ ^ 2)) *
        w ζ) (CVol (n + 1)) := by
    rw [integrable_sphereAutomorph_iff ha₀]
    exact (integrable_douadyEarle_integrand hw₀_nn hw₀_int hb).congr (.of_forall fun ζ ↦ by
      simp only [smul_eq_mul, sphereAutomorph_invol, w₀]; ring)
  rw [hshift, douadyEarle, ← integral_add hint1 (integrable_douadyEarle_integrand hw_nn hw_int ha₀),
    douadyEarle]
  refine integral_congr_ae (.of_forall fun ζ ↦ ?_); dsimp only
  have hp1 : 0 < ‖(1 : ℂ) - inner ℂ b (sphereAutomorph a₀ ha₀ ζ).1‖ ^ 2 / (1 - ‖b‖ ^ 2) :=
    div_pos (sq_pos_of_pos (norm_pos_iff.mpr
      (one_sub_inner_ne_zero hb (mem_sphere_zero_iff_norm.mp (sphereAutomorph a₀ ha₀ ζ).2).le))) h1b
  have hp2 : 0 < ‖(1 : ℂ) - inner ℂ a₀ ζ.1‖ ^ 2 / (1 - ‖a₀‖ ^ 2) :=
    div_pos (sq_pos_of_pos (norm_pos_iff.mpr
      (one_sub_inner_ne_zero ha₀ (mem_sphere_zero_iff_norm.mp ζ.2).le))) h1a₀
  rw [hcocycle ζ, Real.log_mul hp1.ne' hp2.ne', add_mul]

private lemma integral_inner_re_eq_zero_of_douadyEarle_min {w₀ : CSp (n + 1) → ℝ}
    (hw₀_nn : ∀ ζ, 0 ≤ w₀ ζ) (hw₀_int : Integrable w₀ (CVol (n + 1)))
    (hmin : ∀ b : EuclideanSpace ℂ (Fin (n + 1)), ‖b‖ < 1 → 0 ≤ douadyEarle w₀ b)
    {v : EuclideanSpace ℂ (Fin (n + 1))} (hv : ‖v‖ = 1) :
    ∫ ζ, (inner ℂ v ζ.1).re * w₀ ζ ∂CVol (n + 1) = 0 := by
  let φ : ℝ → ℝ := fun t ↦ douadyEarle w₀ ((t : ℂ) • v)
  have hnorm_tv : ∀ t : ℝ, ‖(t : ℂ) • v‖ = |t| := fun t ↦ by
    rw [norm_smul, hv, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hloc : IsLocalMin φ 0 :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2))
      fun t ht ↦ by
        have ht_lt : |t| < 1 / 2 := by simpa [Real.dist_eq] using ht
        change douadyEarle w₀ ((0 : ℂ) • v) ≤ douadyEarle w₀ ((t : ℂ) • v)
        rw [zero_smul, show douadyEarle w₀ 0 = 0 by simp [douadyEarle]]
        exact hmin _ (by rw [hnorm_tv]; linarith)
  let F : ℝ → CSp (n + 1) → ℝ := fun t ζ ↦
    Real.log (‖(1 : ℂ) - inner ℂ ((t : ℂ) • v) ζ.1‖ ^ 2 / (1 - ‖(t : ℂ) • v‖ ^ 2)) * w₀ ζ
  let F' : ℝ → CSp (n + 1) → ℝ := fun t ζ ↦
    ((-2 * (inner ℂ v ζ.1).re + 2 * ‖inner ℂ v ζ.1‖ ^ 2 * t) /
      ‖(1 : ℂ) - inner ℂ ((t : ℂ) • v) ζ.1‖ ^ 2 + 2 * t / (1 - t ^ 2)) * w₀ ζ
  have hF_deriv : ∀ ζ : CSp (n + 1), ∀ t ∈ Metric.ball (0 : ℝ) (1 / 2),
      HasDerivAt (fun s ↦ F s ζ) (F' t ζ) t := by
    intro ζ t ht; have ht_lt : |t| < 1 / 2 := by simpa [Real.dist_eq] using ht
    set α : ℝ := (inner ℂ v ζ.1).re
    have hP_eq : ∀ s : ℝ, ‖(1 : ℂ) - inner ℂ ((s : ℂ) • v) ζ.1‖ ^ 2 =
        1 - 2 * α * s + ‖inner ℂ v ζ.1‖ ^ 2 * s ^ 2 := fun s ↦ by
      have hab : α ^ 2 + (inner ℂ v ζ.1).im ^ 2 = ‖inner ℂ v ζ.1‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, inner_smul_left, Complex.conj_ofReal]
      simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, Complex.sub_im, Complex.one_im, Complex.mul_im,
        add_zero, zero_sub]; dsimp [α] at hab ⊢; nlinarith [hab]
    have hQ_eq : ∀ s : ℝ, 1 - ‖(s : ℂ) • v‖ ^ 2 = 1 - s ^ 2 := fun s ↦ by rw [hnorm_tv, sq_abs]
    have hP_pos : 0 < ‖(1 : ℂ) - inner ℂ ((t : ℂ) • v) ζ.1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr
      (one_sub_inner_ne_zero (by rw [hnorm_tv]; linarith) (mem_sphere_zero_iff_norm.mp ζ.2).le))
    have hQ_pos : 0 < 1 - t ^ 2 := by nlinarith [sq_abs t, abs_nonneg t]
    have hP_d : HasDerivAt (fun s : ℝ ↦ ‖(1 : ℂ) - inner ℂ ((s : ℂ) • v) ζ.1‖ ^ 2)
        (-2 * α + 2 * ‖inner ℂ v ζ.1‖ ^ 2 * t) t := by
      simp_rw [hP_eq]
      have hd1 : HasDerivAt (fun s : ℝ ↦ 1 - 2 * α * s) (-2 * α) t := by
        have h := ((hasDerivAt_id t).const_mul (2 * α)).const_sub 1
        simp only [id_eq, mul_one] at h; rwa [← neg_mul] at h
      have hd2 : HasDerivAt (fun s : ℝ ↦ ‖inner ℂ v ζ.1‖ ^ 2 * s ^ 2)
          (2 * ‖inner ℂ v ζ.1‖ ^ 2 * t) t := by
        convert ((hasDerivAt_pow 2 t).const_mul (‖inner ℂ v ζ.1‖ ^ 2)) using 1; ring
      exact hd1.add hd2
    have hQ_d : HasDerivAt (fun s : ℝ ↦ 1 - ‖(s : ℂ) • v‖ ^ 2) (-2 * t) t := by
      simp_rw [hQ_eq]; convert (hasDerivAt_pow 2 t).const_sub 1 using 1; ring
    have hlog_eq : ∀ᶠ s in 𝓝 t, F s ζ = (Real.log (‖(1 : ℂ) - inner ℂ ((s : ℂ) • v) ζ.1‖ ^ 2) -
          Real.log (1 - ‖(s : ℂ) • v‖ ^ 2)) * w₀ ζ :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds ht) fun s hs ↦ by
        have hs_lt : |s| < 1 / 2 := by simpa [Real.dist_eq] using hs
        have hPs : 0 < ‖(1 : ℂ) - inner ℂ ((s : ℂ) • v) ζ.1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr
          (one_sub_inner_ne_zero (by rw [hnorm_tv]; linarith) (mem_sphere_zero_iff_norm.mp ζ.2).le))
        have hQs : 0 < 1 - ‖(s : ℂ) • v‖ ^ 2 := by rw [hQ_eq]; nlinarith [sq_abs s, abs_nonneg s]
        dsimp only [F]; rw [Real.log_div hPs.ne' hQs.ne']
    exact (show HasDerivAt (fun s : ℝ ↦ (Real.log (‖(1 : ℂ) - inner ℂ ((s : ℂ) • v) ζ.1‖ ^ 2) -
          Real.log (1 - ‖(s : ℂ) • v‖ ^ 2)) * w₀ ζ) (F' t ζ) t by
      convert ((hP_d.log hP_pos.ne').sub (hQ_d.log (by rw [hQ_eq]; exact hQ_pos.ne'))).mul_const
        (w₀ ζ) using 1
      dsimp only [F', α]; rw [hQ_eq]; ring).congr_of_eventuallyEq hlog_eq
  have hderiv_bound : ∀ ζ : CSp (n + 1), ∀ t ∈ Metric.ball (0 : ℝ) (1 / 2),
      ‖F' t ζ‖ ≤ 14 * w₀ ζ := by
    intro ζ t ht; have ht_lt : |t| < 1 / 2 := by simpa [Real.dist_eq] using ht
    have hcs : ‖inner ℂ v ζ.1‖ ≤ 1 :=
      (norm_inner_le_norm v ζ.1).trans (by rw [hv, mem_sphere_zero_iff_norm.mp ζ.2, mul_one])
    have hre_le : |(inner ℂ v ζ.1).re| ≤ 1 := (Complex.abs_re_le_norm _).trans hcs
    have hP_ge : (1 / 4 : ℝ) ≤ ‖(1 : ℂ) - inner ℂ ((t : ℂ) • v) ζ.1‖ ^ 2 := by
      have hlo := one_sub_norm_le_norm_one_sub_inner (a := (t : ℂ) • v)
        (mem_sphere_zero_iff_norm.mp ζ.2).le
      rw [hnorm_tv] at hlo; nlinarith
    have hQ_ge : (3 / 4 : ℝ) ≤ 1 - t ^ 2 := by nlinarith [sq_abs t, abs_nonneg t]
    have hnum1 : |-2 * (inner ℂ v ζ.1).re + 2 * ‖inner ℂ v ζ.1‖ ^ 2 * t| ≤ 3 := by
      have h1 : |-2 * (inner ℂ v ζ.1).re| = 2 * |(inner ℂ v ζ.1).re| := by
        rw [abs_mul, abs_neg, abs_of_pos zero_lt_two]
      have h2 : |2 * ‖inner ℂ v ζ.1‖ ^ 2 * t| = 2 * ‖inner ℂ v ζ.1‖ ^ 2 * |t| := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
      have hsq : ‖inner ℂ v ζ.1‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (inner ℂ v ζ.1)]
      linarith [abs_add_le (-2 * (inner ℂ v ζ.1).re) (2 * ‖inner ℂ v ζ.1‖ ^ 2 * t),
        mul_le_mul_of_nonneg_left hre_le zero_le_two,
        show 2 * ‖inner ℂ v ζ.1‖ ^ 2 * |t| ≤ 1 by nlinarith [abs_nonneg t]]
    have hterm1 : |(-2 * (inner ℂ v ζ.1).re + 2 * ‖inner ℂ v ζ.1‖ ^ 2 * t) /
        ‖(1 : ℂ) - inner ℂ ((t : ℂ) • v) ζ.1‖ ^ 2| ≤ 12 := by
      rw [abs_div, abs_of_pos (show 0 < ‖(1 : ℂ) - inner ℂ ((t : ℂ) • v) ζ.1‖ ^ 2 by linarith),
        div_le_iff₀ (show 0 < ‖(1 : ℂ) - inner ℂ ((t : ℂ) • v) ζ.1‖ ^ 2 by linarith)]; linarith
    have hterm2 : |2 * t / (1 - t ^ 2)| ≤ 2 := by
      rw [abs_div, abs_mul, abs_of_pos zero_lt_two, abs_of_pos (show 0 < 1 - t ^ 2 by linarith),
        div_le_iff₀ (show 0 < 1 - t ^ 2 by linarith)]; linarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw₀_nn ζ)]
    exact mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (by linarith)) (hw₀_nn ζ)
  have hF_meas : ∀ᶠ t in 𝓝 (0 : ℝ), AEStronglyMeasurable (F t) (CVol (n + 1)) :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2))
      fun t ht ↦ (integrable_douadyEarle_integrand hw₀_nn hw₀_int (by
        have ht_lt : |t| < 1 / 2 := by simpa [Real.dist_eq] using ht
        rw [hnorm_tv]; linarith)).1
  have hF'_meas : AEStronglyMeasurable (F' 0) (CVol (n + 1)) := by
    rw [show F' 0 = fun ζ ↦ (-2 * (inner ℂ v ζ.1).re) * w₀ ζ from funext fun ζ ↦ by simp [F']]
    exact ((continuous_const.mul (Complex.continuous_re.comp
      (continuous_const.inner continuous_subtype_val))).aestronglyMeasurable).mul
      hw₀_int.aestronglyMeasurable
  have hzero := hloc.hasDerivAt_eq_zero
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds (0 : ℝ) (by norm_num))
      hF_meas (by simp [F]) hF'_meas (.of_forall fun ζ t ht ↦ hderiv_bound ζ t ht)
      (hw₀_int.const_mul 14) (.of_forall fun ζ t ht ↦ hF_deriv ζ t ht)).2
  simp_rw [show ∀ ζ : CSp (n + 1), F' 0 ζ = -2 * ((inner ℂ v ζ.1).re * w₀ ζ) from fun ζ ↦ by
    simp [F']; ring, integral_const_mul] at hzero; linarith

/-- **Hersch–Szegő centering theorem on $S^{2n + 1}$**: for every $d < Q_n$ and nonnegative
$F \in L^{p_{n, d}}(S^{2n + 1})$ with $\int F^{p_{n, d}}\,d\sigma > 0$, there exists a Rudin ball
automorphism $\Phi_a$ ($\|a\| < 1$) whose conformal pushforward $T_a F$ has vanishing center of
mass $\int_{S^{2n + 1}} \zeta\,(T_a F(\zeta))^{p_{n, d}}\,d\sigma(\zeta) = 0$. -/
theorem exists_ballAutomorph_centered {n : ℕ} {d : ℝ} (hdQ : d < (CRHeisenberg.homogDim n : ℝ))
    {F : CSp (n + 1) → ℝ} (hF_nn : ∀ ζ, 0 ≤ F ζ)
    (hF_mem : MemLp F (ENNReal.ofReal (CRHeisenberg.hlsExp n d)) (CVol (n + 1)))
    (hF_pos : 0 < ∫ ζ, F ζ ^ CRHeisenberg.hlsExp n d ∂CVol (n + 1)) :
    ∃ (a : EuclideanSpace ℂ (Fin (n + 1))) (ha : ‖a‖ < 1),
      ∀ m : Fin (n + 1),
        (∫ ζ, (ζ.1 m).re * (conformalPush n d a ha F ζ) ^ CRHeisenberg.hlsExp n d
            ∂CVol (n + 1) = 0) ∧
        (∫ ζ, (ζ.1 m).im * (conformalPush n d a ha F ζ) ^ CRHeisenberg.hlsExp n d
            ∂CVol (n + 1) = 0) := by
  set p : ℝ := CRHeisenberg.hlsExp n d; have hp : 0 < p := CRHeisenberg.hlsExp_pos hdQ
  set I : ℝ := ∫ ζ, F ζ ^ p ∂CVol (n + 1)
  have hFp_int : Integrable (fun ζ ↦ F ζ ^ p) (CVol (n + 1)) := by
    have hnorm := hF_mem.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hp.le] at hnorm
    exact hnorm.congr (.of_forall fun ζ ↦ by dsimp only; rw [Real.norm_of_nonneg (hF_nn ζ)])
  let w : CSp (n + 1) → ℝ := fun ζ ↦ I⁻¹ * F ζ ^ p
  have hw_nn : ∀ ζ, 0 ≤ w ζ := fun ζ ↦
    mul_nonneg (inv_pos.mpr hF_pos).le (Real.rpow_nonneg (hF_nn ζ) p)
  have hw_int : Integrable w (CVol (n + 1)) := hFp_int.const_mul I⁻¹
  have hw_one : ∫ ζ, w ζ ∂CVol (n + 1) = 1 := by
    dsimp [w]; rw [integral_const_mul]; exact inv_mul_cancel₀ hF_pos.ne'
  obtain ⟨a₀, ha₀, hmin⟩ := exists_douadyEarle_global_min hw_nn hw_int hw_one
  let w₀ : CSp (n + 1) → ℝ := fun ζ ↦
    sphereAutomorphJacobian a₀ ζ * w (sphereAutomorph a₀ ha₀ ζ)
  have hw₀_nn : ∀ ζ, 0 ≤ w₀ ζ := fun ζ ↦ mul_nonneg (sphereAutomorphJacobian_pos ha₀ ζ).le (hw_nn _)
  have hw₀_int : Integrable w₀ (CVol (n + 1)) := (integrable_sphereAutomorph_iff ha₀ w).mp hw_int
  have hw₀_min : ∀ b : EuclideanSpace ℂ (Fin (n + 1)), ‖b‖ < 1 → 0 ≤ douadyEarle w₀ b := by
    intro b hb; linarith [douadyEarle_comp_ballAutomorph hw_nn hw_int ha₀ hb,
      hmin (ballAutomorph a₀ b) (norm_ballAutomorph_lt_one ha₀ hb)]
  have hpush_pow : ∀ ζ : CSp (n + 1), (conformalPush n d a₀ ha₀ F ζ) ^ p = I * w₀ ζ := fun ζ ↦ by
    have hJ := sphereAutomorphJacobian_pos ha₀ ζ
    rw [conformalPush_def, Real.mul_rpow (Real.rpow_pos_of_pos hJ _).le (hF_nn _),
      ← Real.rpow_mul hJ.le, one_div_mul_cancel hp.ne', Real.rpow_one]
    dsimp [w₀, w]; field_simp [hF_pos.ne']
  have hsingle : ∀ (m : Fin (n + 1)) (c : ℂ) (ζ : CSp (n + 1)),
      inner ℂ (EuclideanSpace.single m c) ζ.1 = star c * ζ.1 m := fun m c ζ ↦ by
    rw [PiLp.inner_apply, Finset.sum_eq_single m]
    · simp [RCLike.inner_apply, mul_comm]
    · intro i _ hi; simp [EuclideanSpace.single, hi]
    · intro h; exact absurd (Finset.mem_univ _) h
  refine ⟨a₀, ha₀, fun m ↦ ⟨?_, ?_⟩⟩
  · have h0 := integral_inner_re_eq_zero_of_douadyEarle_min hw₀_nn hw₀_int hw₀_min
      (v := EuclideanSpace.single m (1 : ℂ)) (by simp)
    simp_rw [hsingle, star_one, one_mul] at h0
    simp_rw [show ∀ ζ : CSp (n + 1), (ζ.1 m).re * conformalPush n d a₀ ha₀ F ζ ^ p =
        I * ((ζ.1 m).re * w₀ ζ) from fun ζ ↦ by rw [hpush_pow ζ]; ring,
      integral_const_mul, h0, mul_zero]
  · have h0 := integral_inner_re_eq_zero_of_douadyEarle_min hw₀_nn hw₀_int hw₀_min
      (v := EuclideanSpace.single m Complex.I) (by simp)
    simp_rw [hsingle, show ∀ z : ℂ, (star Complex.I * z).re = z.im from fun z ↦ by simp] at h0
    simp_rw [show ∀ ζ : CSp (n + 1), (ζ.1 m).im * conformalPush n d a₀ ha₀ F ζ ^ p =
        I * ((ζ.1 m).im * w₀ ζ) from fun ζ ↦ by rw [hpush_pow ζ]; ring,
      integral_const_mul, h0, mul_zero]
end Centering
end PaperLib.SharpHLS
