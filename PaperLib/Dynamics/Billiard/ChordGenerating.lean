module

public import PaperLib.Geometry.Convex.PlanarSupport

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Planar Billiard Chord-Length Generating Function and Specular Reflection

This module develops the foundational support-function geometry and variational calculus for
strictly convex planar billiards governed by $C^2$ support functions:

- **Support-curve injectivity and strict supporting half-spaces**: for any
  `ConvexBody.IsPlanarSupportFun p`, $\langle x_p(\theta), e(\eta) \rangle < p(\eta)$ whenever
  $\theta - \eta \notin 2\pi\mathbb{Z}$, and $x_p(\theta_1) = x_p(\theta_2)$ if and only if
  $\theta_1 - \theta_2 \in 2\pi\mathbb{Z}$.
- **Chord-length generating function and partial derivatives**: the chord length
  `Dynamics.billiardChordLen p t₁ t₂ = ‖x_p(t₁) - x_p(t₂)‖` with exact trigonometric expansion,
  first partials `Dynamics.billiardChordPartial₁` and `Dynamics.billiardChordPartial₂`, inner
  product formulas along `ConvexBody.planarTangentVec`, and trigonometric product identities.
- **Specular billiard reflection and geometric caustics**: elastic reflection
  `Dynamics.IsElasticBilliardStep`, its variational characterization
  `billiardChordPartial₁ p tCur tNext + billiardChordPartial₂ p tPrev tCur = 0`, bi-infinite orbits
  `Dynamics.IsElasticBilliardOrbit`, chord tangency `Dynamics.IsChordTangentTo`, geometric caustics
  `Dynamics.IsGeometricCaustic`, and the degenerate center caustic `{0}` of concentric discs.

## Main declarations

- `Dynamics.inner_planarSupportCurve_lt`, `Dynamics.planarSupportCurve_eq_iff_exists_int`
- `Dynamics.billiardChordLen`, `Dynamics.billiardChordPartial₁`, `Dynamics.billiardChordPartial₂`,
  `Dynamics.billiardChordLen_sq_eq`, `Dynamics.billiardChordLen_eq_sqrt`,
  `Dynamics.hasDerivAt_billiardChordLen_fst`, `Dynamics.hasDerivAt_billiardChordLen_snd`,
  `Dynamics.billiardChordPartial₁_eq_inner`, `Dynamics.billiardChordPartial₂_eq_inner`,
  `Dynamics.two_mul_billiardChordLen_mul_billiardChordPartial₁`,
  `Dynamics.two_mul_billiardChordLen_mul_billiardChordPartial₂`
- `Dynamics.IsElasticBilliardStep`, `Dynamics.isElasticBilliardStep_iff_partial_add_eq_zero`,
  `Dynamics.IsElasticBilliardOrbit`, `Dynamics.IsChordTangentTo`, `Dynamics.IsGeometricCaustic`,
  `Dynamics.isGeometricCaustic_singleton_zero_const`
-/

public section

open Set Real
open scoped RealInnerProductSpace Topology

namespace Dynamics

/-! ### Support-curve injectivity and strict supporting half-spaces -/

private lemma inner_euclideanFinTwo (x y : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ x y = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp only [RCLike.inner_apply, conj_trivial]; ring

private lemma norm_sq_euclideanFinTwo (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_euclideanFinTwo]; ring

/-- Angle representation for any unit vector in $\mathbb{R}^2$ via `ConvexBody.planarUnitVec`. -/
theorem exists_planarUnitVec_of_norm_eq_one {v : EuclideanSpace ℝ (Fin 2)} (hv : ‖v‖ = 1) :
    ∃ θ : ℝ, ConvexBody.planarUnitVec θ = v := by
  have hsq : v 0 ^ 2 + v 1 ^ 2 = 1 := by rw [← norm_sq_euclideanFinTwo, hv, one_pow]
  set z : ℂ := ⟨v 0, v 1⟩
  have hznorm : ‖z‖ = 1 := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]; change √(v 0 ^ 2 + v 1 ^ 2) = 1; rw [hsq, Real.sqrt_one]
  have hz_ne : z ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hznorm; norm_num at hznorm
  refine ⟨z.arg, ?_⟩
  ext i; fin_cases i
  · change ConvexBody.planarUnitVec z.arg 0 = v 0
    rw [ConvexBody.planarUnitVec_zero_coord, Complex.cos_arg hz_ne, hznorm, div_one]
  · change ConvexBody.planarUnitVec z.arg 1 = v 1
    rw [ConvexBody.planarUnitVec_one_coord, Complex.sin_arg, hznorm, div_one]

private lemma periodic_deriv {f : ℝ → ℝ} {T : ℝ} (hf : Function.Periodic f T) :
    Function.Periodic (deriv f) T := fun x ↦ by
  have hfun : (fun t ↦ f (t + T)) = f := funext hf
  have hshift : deriv (fun t ↦ f (t + T)) x = deriv f (x + T) := by
    simpa using deriv_comp_add_const f T x
  rw [← hshift, hfun]

/-- $2\pi$-periodicity of `ConvexBody.planarSupportCurve p` for a $2\pi$-periodic function $p$. -/
theorem periodic_planarSupportCurve {p : ℝ → ℝ} (hp : Function.Periodic p (2 * Real.pi)) :
    Function.Periodic (ConvexBody.planarSupportCurve p) (2 * Real.pi) := fun θ ↦ by
  rw [ConvexBody.planarSupportCurve_def, ConvexBody.planarSupportCurve_def, hp θ,
    periodic_deriv hp θ, ConvexBody.planarUnitVec_add_two_pi,
    ConvexBody.planarTangentVec_add_two_pi]

/-- Any real angle $\theta$ differs from a point in $[a, a + 2\pi]$ by an integer multiple of
$2\pi$. -/
theorem exists_shift_two_pi (a θ : ℝ) :
    ∃ k : ℤ, θ - k * (2 * Real.pi) ∈ Icc a (a + 2 * Real.pi) :=
  ⟨⌊(θ - a) / (2 * Real.pi)⌋,
    by linarith [(le_div_iff₀ Real.two_pi_pos).mp (Int.floor_le ((θ - a) / (2 * Real.pi)))],
    by linarith [(div_lt_iff₀ Real.two_pi_pos).mp (Int.lt_floor_add_one ((θ - a) / (2 * Real.pi)))]⟩

/-- Evaluation shift identity for a $2\pi$-periodic map. -/
theorem periodic_shift_eq {α : Type*} {f : ℝ → α} (hf : Function.Periodic f (2 * Real.pi))
    (k : ℤ) (θ : ℝ) : f θ = f (θ - k * (2 * Real.pi)) := by
  rw [show θ = (θ - k * (2 * Real.pi)) + k * (2 * Real.pi) by ring]
  simpa [mul_comm] using hf.int_mul k (θ - k * (2 * Real.pi))

/-- Inner product between `ConvexBody.planarUnitVec θ` and `ConvexBody.planarTangentVec η`. -/
theorem inner_planarUnitVec_planarTangentVec_diff (θ η : ℝ) :
    inner ℝ (ConvexBody.planarUnitVec θ) (ConvexBody.planarTangentVec η) = Real.sin (θ - η) := by
  rw [real_inner_comm, ConvexBody.inner_planarTangentVec_planarUnitVec]

/-- Orthonormal frame decomposition of a planar vector along `(e(θ), e'(θ))`. -/
theorem decomp_planarFrame (v : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    v = inner ℝ v (ConvexBody.planarUnitVec θ) • ConvexBody.planarUnitVec θ +
      inner ℝ v (ConvexBody.planarTangentVec θ) • ConvexBody.planarTangentVec θ := by
  have hcs := Real.cos_sq_add_sin_sq θ
  ext i; fin_cases i
  · change v 0 = inner ℝ v (ConvexBody.planarUnitVec θ) * ConvexBody.planarUnitVec θ 0 +
      inner ℝ v (ConvexBody.planarTangentVec θ) * ConvexBody.planarTangentVec θ 0
    rw [inner_euclideanFinTwo, inner_euclideanFinTwo, ConvexBody.planarUnitVec_zero_coord,
      ConvexBody.planarUnitVec_one_coord, ConvexBody.planarTangentVec_zero_coord,
      ConvexBody.planarTangentVec_one_coord]
    calc v 0 = v 0 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by rw [hcs, mul_one]
      _ = _ := by ring
  · change v 1 = inner ℝ v (ConvexBody.planarUnitVec θ) * ConvexBody.planarUnitVec θ 1 +
      inner ℝ v (ConvexBody.planarTangentVec θ) * ConvexBody.planarTangentVec θ 1
    rw [inner_euclideanFinTwo, inner_euclideanFinTwo, ConvexBody.planarUnitVec_zero_coord,
      ConvexBody.planarUnitVec_one_coord, ConvexBody.planarTangentVec_zero_coord,
      ConvexBody.planarTangentVec_one_coord]
    calc v 1 = v 1 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by rw [hcs, mul_one]
      _ = _ := by ring

private lemma norm_sq_planarFrame (v : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    ‖v‖ ^ 2 = inner ℝ v (ConvexBody.planarUnitVec θ) ^ 2 +
      inner ℝ v (ConvexBody.planarTangentVec θ) ^ 2 := by
  conv_lhs => rw [decomp_planarFrame v θ]
  rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ConvexBody.norm_planarUnitVec,
    ConvexBody.norm_planarTangentVec, ConvexBody.inner_planarUnitVec_planarTangentVec,
    ConvexBody.inner_planarTangentVec_planarUnitVec, sub_self, Real.sin_zero]
  ring

/-- Strict supporting-halfspace inequality: for a $C^2$ strictly positive planar support function
$p$, $\langle x_p(\theta), e(\eta) \rangle < p(\eta)$ whenever
$\theta - \eta \notin 2\pi\mathbb{Z}$. -/
theorem inner_planarSupportCurve_lt {p : ℝ → ℝ} (hp : ConvexBody.IsPlanarSupportFun p)
    {θ η : ℝ} (h : ∀ k : ℤ, θ - η ≠ k * (2 * Real.pi)) :
    inner ℝ (ConvexBody.planarSupportCurve p θ) (ConvexBody.planarUnitVec η) < p η := by
  rw [ConvexBody.isPlanarSupportFun_def] at hp
  rcases hp with ⟨_, hper, hc2, hcurv⟩
  set f : ℝ → ℝ := fun s ↦ inner ℝ (ConvexBody.planarSupportCurve p s) (ConvexBody.planarUnitVec η)
  have hf_deriv : ∀ s, HasDerivAt f ((deriv (deriv p) s + p s) * Real.sin (η - s)) s := fun s ↦ by
    let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (ConvexBody.planarUnitVec η)
    have hd := L.hasFDerivAt.comp_hasDerivAt s (ConvexBody.hasDerivAt_planarSupportCurve hc2 s)
    have hL : ∀ v, L v = inner ℝ v (ConvexBody.planarUnitVec η) := fun v ↦ by
      simp [L, InnerProductSpace.toDual_apply_apply, real_inner_comm]
    simpa [f, Function.comp_def, hL, real_inner_smul_left,
      ConvexBody.inner_planarTangentVec_planarUnitVec] using hd
  have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun s ↦ (hf_deriv s).continuousAt
  have hf_mono : StrictMonoOn f (Icc (η - Real.pi) η) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) hf_cont.continuousOn fun s hs ↦ by
      rw [interior_Icc] at hs; rw [(hf_deriv s).deriv]
      exact mul_pos (hcurv s)
        (Real.sin_pos_of_pos_of_lt_pi (by linarith [hs.2]) (by linarith [hs.1]))
  have hf_anti : StrictAntiOn f (Icc η (η + Real.pi)) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _) hf_cont.continuousOn fun s hs ↦ by
      rw [interior_Icc] at hs; rw [(hf_deriv s).deriv]
      have hsin : Real.sin (η - s) < 0 := by
        rw [show η - s = -(s - η) by ring, Real.sin_neg]
        linarith [Real.sin_pos_of_pos_of_lt_pi (show 0 < s - η by linarith [hs.1])
          (show s - η < Real.pi by linarith [hs.2])]
      exact mul_neg_of_pos_of_neg (hcurv s) hsin
  have hf_per : Function.Periodic f (2 * Real.pi) := fun s ↦ by
    simp only [f, periodic_planarSupportCurve hper s]
  obtain ⟨k, hs_lo, hs_hi⟩ := exists_shift_two_pi (η - Real.pi) θ
  set s : ℝ := θ - k * (2 * Real.pi)
  have hs_ne : s ≠ η := fun hse ↦ h k (by dsimp [s] at hse; linarith)
  have hη : f η = p η := ConvexBody.inner_planarSupportCurve_planarUnitVec p η
  change f θ < p η
  rw [periodic_shift_eq hf_per k θ, ← hη]
  rcases lt_or_gt_of_ne hs_ne with hs_lt | hs_gt
  · exact hf_mono ⟨hs_lo, hs_lt.le⟩ ⟨by linarith [Real.pi_pos], le_rfl⟩ hs_lt
  · exact hf_anti ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨hs_gt.le, by linarith⟩ hs_gt

/-- Two points on `ConvexBody.planarSupportCurve p` coincide if and only if their angles differ by
an integer multiple of $2\pi$. -/
theorem planarSupportCurve_eq_iff_exists_int {p : ℝ → ℝ} (hp : ConvexBody.IsPlanarSupportFun p)
    {θ₁ θ₂ : ℝ} :
    ConvexBody.planarSupportCurve p θ₁ = ConvexBody.planarSupportCurve p θ₂ ↔
      ∃ k : ℤ, θ₁ - θ₂ = k * (2 * Real.pi) := by
  refine ⟨fun heq ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
  · by_contra hno; push Not at hno
    have hlt := inner_planarSupportCurve_lt hp hno
    rw [heq, ConvexBody.inner_planarSupportCurve_planarUnitVec] at hlt
    exact lt_irrefl _ hlt
  · rw [ConvexBody.isPlanarSupportFun_def] at hp
    rw [show θ₁ = θ₂ + k * (2 * Real.pi) by linarith]
    simpa [mul_comm] using (periodic_planarSupportCurve hp.2.1).int_mul k θ₂

/-! ### Chord-length generating function and partial derivatives -/

/-- The billiard chord-length generating function $L_p(t_1, t_2) = \|x_p(t_1) - x_p(t_2)\|$. -/
noncomputable def billiardChordLen (p : ℝ → ℝ) (t₁ t₂ : ℝ) : ℝ :=
  ‖ConvexBody.planarSupportCurve p t₁ - ConvexBody.planarSupportCurve p t₂‖

/-- Definitional unfolding of `Dynamics.billiardChordLen`. -/
theorem billiardChordLen_def (p : ℝ → ℝ) (t₁ t₂ : ℝ) :
    billiardChordLen p t₁ t₂ =
      ‖ConvexBody.planarSupportCurve p t₁ - ConvexBody.planarSupportCurve p t₂‖ := (rfl)

/-- The billiard chord length vanishes along the diagonal $t_1 = t_2$. -/
@[simp, grind =]
theorem billiardChordLen_self (p : ℝ → ℝ) (t : ℝ) : billiardChordLen p t t = 0 := by
  rw [billiardChordLen_def, sub_self, norm_zero]

/-- Symmetry of the billiard chord-length generating function. -/
theorem billiardChordLen_comm (p : ℝ → ℝ) (t₁ t₂ : ℝ) :
    billiardChordLen p t₁ t₂ = billiardChordLen p t₂ t₁ := by
  rw [billiardChordLen_def, billiardChordLen_def, norm_sub_rev]

/-- Nonnegativity of `Dynamics.billiardChordLen`. -/
theorem billiardChordLen_nonneg (p : ℝ → ℝ) (t₁ t₂ : ℝ) : 0 ≤ billiardChordLen p t₁ t₂ :=
  norm_nonneg _

/-- $2\pi$-periodicity of `billiardChordLen` in its first argument when $p$ is $2\pi$-periodic. -/
theorem billiardChordLen_add_two_pi_left {p : ℝ → ℝ} (hp : Function.Periodic p (2 * Real.pi))
    (t₁ t₂ : ℝ) : billiardChordLen p (t₁ + 2 * Real.pi) t₂ = billiardChordLen p t₁ t₂ := by
  rw [billiardChordLen_def, billiardChordLen_def, periodic_planarSupportCurve hp t₁]

/-- $2\pi$-periodicity of `billiardChordLen` in its second argument when $p$ is $2\pi$-periodic. -/
theorem billiardChordLen_add_two_pi_right {p : ℝ → ℝ} (hp : Function.Periodic p (2 * Real.pi))
    (t₁ t₂ : ℝ) : billiardChordLen p t₁ (t₂ + 2 * Real.pi) = billiardChordLen p t₁ t₂ := by
  rw [billiardChordLen_def, billiardChordLen_def, periodic_planarSupportCurve hp t₂]

/-- For `ConvexBody.IsPlanarSupportFun p`, `0 < billiardChordLen p t₁ t₂` iff
$t_1 - t_2 \notin 2\pi\mathbb{Z}$. -/
theorem billiardChordLen_pos_iff {p : ℝ → ℝ} (hp : ConvexBody.IsPlanarSupportFun p)
    {t₁ t₂ : ℝ} :
    0 < billiardChordLen p t₁ t₂ ↔ ∀ k : ℤ, t₁ - t₂ ≠ k * (2 * Real.pi) := by
  rw [billiardChordLen_def, norm_sub_pos_iff, ne_eq, planarSupportCurve_eq_iff_exists_int hp]
  push Not; rfl

/-- Tangential inner product of `ConvexBody.planarSupportCurve p θ` against
`ConvexBody.planarTangentVec η`. -/
theorem inner_planarSupportCurve_planarTangentVec (p : ℝ → ℝ) (θ η : ℝ) :
    inner ℝ (ConvexBody.planarSupportCurve p θ) (ConvexBody.planarTangentVec η) =
      p θ * Real.sin (θ - η) + deriv p θ * Real.cos (θ - η) := by
  rw [ConvexBody.planarSupportCurve_def, inner_add_left, real_inner_smul_left,
    real_inner_smul_left, inner_planarUnitVec_planarTangentVec_diff,
    ConvexBody.inner_planarTangentVec_planarTangentVec]

/-- Tangential inner product of the chord difference $x_p(t_1) - x_p(t_2)$ against $e'(t_1)$. -/
theorem inner_sub_planarSupportCurve_planarTangentVec (p : ℝ → ℝ) (t₁ t₂ : ℝ) :
    inner ℝ (ConvexBody.planarSupportCurve p t₁ - ConvexBody.planarSupportCurve p t₂)
        (ConvexBody.planarTangentVec t₁) =
      deriv p t₁ - deriv p t₂ * Real.cos (t₁ - t₂) + p t₂ * Real.sin (t₁ - t₂) := by
  rw [inner_sub_left, inner_planarSupportCurve_planarTangentVec,
    inner_planarSupportCurve_planarTangentVec, sub_self, Real.sin_zero, Real.cos_zero,
    show t₂ - t₁ = -(t₁ - t₂) by ring, Real.sin_neg, Real.cos_neg]; ring

/-- Trigonometric expansion for the squared chord length `billiardChordLen p t₁ t₂ ^ 2`. -/
theorem billiardChordLen_sq_eq (p : ℝ → ℝ) (t₁ t₂ : ℝ) :
    billiardChordLen p t₁ t₂ ^ 2 =
      p t₁ ^ 2 + deriv p t₁ ^ 2 + p t₂ ^ 2 + deriv p t₂ ^ 2 -
        2 * p t₁ * p t₂ * Real.cos (t₁ - t₂) -
        2 * p t₁ * deriv p t₂ * Real.sin (t₁ - t₂) +
        2 * deriv p t₁ * p t₂ * Real.sin (t₁ - t₂) -
        2 * deriv p t₁ * deriv p t₂ * Real.cos (t₁ - t₂) := by
  have hinner : inner ℝ (ConvexBody.planarSupportCurve p t₁) (ConvexBody.planarSupportCurve p t₂) =
      p t₁ * p t₂ * Real.cos (t₁ - t₂) + p t₁ * deriv p t₂ * Real.sin (t₁ - t₂) -
        deriv p t₁ * p t₂ * Real.sin (t₁ - t₂) + deriv p t₁ * deriv p t₂ * Real.cos (t₁ - t₂) := by
    rw [ConvexBody.planarSupportCurve_def p t₁, ConvexBody.planarSupportCurve_def p t₂,
      inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      ConvexBody.inner_planarUnitVec_planarUnitVec, ConvexBody.inner_planarTangentVec_planarUnitVec,
      inner_planarUnitVec_planarTangentVec_diff,
      ConvexBody.inner_planarTangentVec_planarTangentVec,
      show t₂ - t₁ = -(t₁ - t₂) by ring, Real.sin_neg]; ring
  rw [billiardChordLen_def, norm_sub_sq_real, ConvexBody.norm_sq_planarSupportCurve,
    ConvexBody.norm_sq_planarSupportCurve, hinner]; ring

/-- Square-root trigonometric formula for `Dynamics.billiardChordLen`. -/
theorem billiardChordLen_eq_sqrt (p : ℝ → ℝ) (t₁ t₂ : ℝ) :
    billiardChordLen p t₁ t₂ =
      Real.sqrt (p t₁ ^ 2 + deriv p t₁ ^ 2 + p t₂ ^ 2 + deriv p t₂ ^ 2 -
        2 * p t₁ * p t₂ * Real.cos (t₁ - t₂) -
        2 * p t₁ * deriv p t₂ * Real.sin (t₁ - t₂) +
        2 * deriv p t₁ * p t₂ * Real.sin (t₁ - t₂) -
        2 * deriv p t₁ * deriv p t₂ * Real.cos (t₁ - t₂)) := by
  rw [← billiardChordLen_sq_eq, Real.sqrt_sq (billiardChordLen_nonneg p t₁ t₂)]

/-- First partial derivative $\partial_1 L_p(t_1, t_2)$ of `billiardChordLen`. -/
noncomputable def billiardChordPartial₁ (p : ℝ → ℝ) (t₁ t₂ : ℝ) : ℝ :=
  deriv (fun s ↦ billiardChordLen p s t₂) t₁

/-- Definitional unfolding of `Dynamics.billiardChordPartial₁`. -/
theorem billiardChordPartial₁_def (p : ℝ → ℝ) (t₁ t₂ : ℝ) :
    billiardChordPartial₁ p t₁ t₂ = deriv (fun s ↦ billiardChordLen p s t₂) t₁ := (rfl)

/-- Second partial derivative $\partial_2 L_p(t_1, t_2)$ of `billiardChordLen`. -/
noncomputable def billiardChordPartial₂ (p : ℝ → ℝ) (t₁ t₂ : ℝ) : ℝ :=
  deriv (fun s ↦ billiardChordLen p t₁ s) t₂

/-- Definitional unfolding of `Dynamics.billiardChordPartial₂`. -/
theorem billiardChordPartial₂_def (p : ℝ → ℝ) (t₁ t₂ : ℝ) :
    billiardChordPartial₂ p t₁ t₂ = deriv (fun s ↦ billiardChordLen p t₁ s) t₂ := (rfl)

/-- Exchange symmetry between the second and first partials of `billiardChordLen`. -/
theorem billiardChordPartial₂_eq_swap (p : ℝ → ℝ) (t₁ t₂ : ℝ) :
    billiardChordPartial₂ p t₁ t₂ = billiardChordPartial₁ p t₂ t₁ := by
  rw [billiardChordPartial₂_def, billiardChordPartial₁_def]
  congr 1; ext s; exact billiardChordLen_comm p t₁ s

private lemma hasDerivAt_norm_of_ne_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : ℝ → E} {f' : E} {t : ℝ} (hf : HasDerivAt f f' t) (hne : f t ≠ 0) :
    HasDerivAt (fun u ↦ ‖f u‖) (inner ℝ (f t) f' / ‖f t‖) t := by
  have hn : 0 < ‖f t‖ := norm_pos_iff.mpr hne
  have hcomp := (Real.hasStrictDerivAt_sqrt (pow_pos hn 2).ne').hasDerivAt.comp t hf.norm_sq
  have heq : ((fun x : ℝ ↦ √x) ∘ fun u ↦ ‖f u‖ ^ 2) = fun u ↦ ‖f u‖ := by
    ext u; exact Real.sqrt_sq (norm_nonneg _)
  rw [heq] at hcomp
  refine hcomp.congr_deriv ?_
  rw [Real.sqrt_sq hn.le]; field_simp [hn.ne']

/-- First-argument `HasDerivAt` formula for `billiardChordLen` at distinct boundary points. -/
theorem hasDerivAt_billiardChordLen_fst {p : ℝ → ℝ} (hc2 : ContDiff ℝ 2 p) {t₁ t₂ : ℝ}
    (hne : ConvexBody.planarSupportCurve p t₁ ≠ ConvexBody.planarSupportCurve p t₂) :
    HasDerivAt (fun s ↦ billiardChordLen p s t₂)
      ((deriv (deriv p) t₁ + p t₁) *
        inner ℝ (ConvexBody.planarSupportCurve p t₁ - ConvexBody.planarSupportCurve p t₂)
          (ConvexBody.planarTangentVec t₁) / billiardChordLen p t₁ t₂) t₁ := by
  have hsub := (ConvexBody.hasDerivAt_planarSupportCurve hc2 t₁).sub_const
    (ConvexBody.planarSupportCurve p t₂)
  exact (hasDerivAt_norm_of_ne_zero hsub (sub_ne_zero.mpr hne)).congr_deriv
    (by rw [real_inner_smul_right]; rfl)

/-- Tangential inner-product formula for `billiardChordPartial₁`. -/
theorem billiardChordPartial₁_eq_inner {p : ℝ → ℝ} (hc2 : ContDiff ℝ 2 p) {t₁ t₂ : ℝ}
    (hne : ConvexBody.planarSupportCurve p t₁ ≠ ConvexBody.planarSupportCurve p t₂) :
    billiardChordPartial₁ p t₁ t₂ =
      (deriv (deriv p) t₁ + p t₁) *
        inner ℝ (ConvexBody.planarSupportCurve p t₁ - ConvexBody.planarSupportCurve p t₂)
          (ConvexBody.planarTangentVec t₁) / billiardChordLen p t₁ t₂ :=
  (hasDerivAt_billiardChordLen_fst hc2 hne).deriv

/-- Second-argument `HasDerivAt` formula for `billiardChordLen` at distinct boundary points. -/
theorem hasDerivAt_billiardChordLen_snd {p : ℝ → ℝ} (hc2 : ContDiff ℝ 2 p) {t₁ t₂ : ℝ}
    (hne : ConvexBody.planarSupportCurve p t₁ ≠ ConvexBody.planarSupportCurve p t₂) :
    HasDerivAt (fun s ↦ billiardChordLen p t₁ s)
      ((deriv (deriv p) t₂ + p t₂) *
        inner ℝ (ConvexBody.planarSupportCurve p t₂ - ConvexBody.planarSupportCurve p t₁)
          (ConvexBody.planarTangentVec t₂) / billiardChordLen p t₁ t₂) t₂ := by
  have heq : (fun s ↦ billiardChordLen p t₁ s) = fun s ↦ billiardChordLen p s t₁ :=
    funext fun s ↦ billiardChordLen_comm p t₁ s
  rw [heq, billiardChordLen_comm p t₁ t₂]
  exact hasDerivAt_billiardChordLen_fst hc2 hne.symm

/-- Tangential inner-product formula for `billiardChordPartial₂`. -/
theorem billiardChordPartial₂_eq_inner {p : ℝ → ℝ} (hc2 : ContDiff ℝ 2 p) {t₁ t₂ : ℝ}
    (hne : ConvexBody.planarSupportCurve p t₁ ≠ ConvexBody.planarSupportCurve p t₂) :
    billiardChordPartial₂ p t₁ t₂ =
      (deriv (deriv p) t₂ + p t₂) *
        inner ℝ (ConvexBody.planarSupportCurve p t₂ - ConvexBody.planarSupportCurve p t₁)
          (ConvexBody.planarTangentVec t₂) / billiardChordLen p t₁ t₂ :=
  (hasDerivAt_billiardChordLen_snd hc2 hne).deriv

/-- Explicit trigonometric product formula for
`2 * billiardChordLen p t₁ t₂ * billiardChordPartial₁ p t₁ t₂`. -/
theorem two_mul_billiardChordLen_mul_billiardChordPartial₁ {p : ℝ → ℝ} (hc2 : ContDiff ℝ 2 p)
    {t₁ t₂ : ℝ} (hne : ConvexBody.planarSupportCurve p t₁ ≠ ConvexBody.planarSupportCurve p t₂) :
    2 * billiardChordLen p t₁ t₂ * billiardChordPartial₁ p t₁ t₂ =
      (p t₁ + deriv (deriv p) t₁) *
        (2 * deriv p t₁ - 2 * deriv p t₂ * Real.cos (t₁ - t₂) +
          2 * p t₂ * Real.sin (t₁ - t₂)) := by
  have hL : billiardChordLen p t₁ t₂ ≠ 0 := (norm_sub_pos_iff.mpr hne).ne'
  rw [billiardChordPartial₁_eq_inner hc2 hne, inner_sub_planarSupportCurve_planarTangentVec]
  field_simp [hL]; ring

/-- Explicit trigonometric product formula for
`2 * billiardChordLen p t₁ t₂ * billiardChordPartial₂ p t₁ t₂`. -/
theorem two_mul_billiardChordLen_mul_billiardChordPartial₂ {p : ℝ → ℝ} (hc2 : ContDiff ℝ 2 p)
    {t₁ t₂ : ℝ} (hne : ConvexBody.planarSupportCurve p t₁ ≠ ConvexBody.planarSupportCurve p t₂) :
    2 * billiardChordLen p t₁ t₂ * billiardChordPartial₂ p t₁ t₂ =
      (p t₂ + deriv (deriv p) t₂) *
        (2 * deriv p t₂ - 2 * deriv p t₁ * Real.cos (t₁ - t₂) -
          2 * p t₁ * Real.sin (t₁ - t₂)) := by
  rw [billiardChordPartial₂_eq_swap, billiardChordLen_comm p t₁ t₂,
    two_mul_billiardChordLen_mul_billiardChordPartial₁ hc2 hne.symm,
    show t₂ - t₁ = -(t₁ - t₂) by ring, Real.cos_neg, Real.sin_neg]; ring

/-! ### Specular billiard reflection, geometric caustics, and variational characterization -/

/-- Elastic (specular) billiard reflection at boundary angle `tCur` between distinct incoming
impact `tPrev` and outgoing impact `tNext` on `ConvexBody.planarSupportCurve p`. -/
def IsElasticBilliardStep (p : ℝ → ℝ) (tPrev tCur tNext : ℝ) : Prop :=
  ConvexBody.planarSupportCurve p tPrev ≠ ConvexBody.planarSupportCurve p tCur ∧
    ConvexBody.planarSupportCurve p tCur ≠ ConvexBody.planarSupportCurve p tNext ∧
    let vIn := ‖ConvexBody.planarSupportCurve p tCur -
      ConvexBody.planarSupportCurve p tPrev‖⁻¹ •
      (ConvexBody.planarSupportCurve p tCur - ConvexBody.planarSupportCurve p tPrev)
    let vOut := ‖ConvexBody.planarSupportCurve p tNext -
      ConvexBody.planarSupportCurve p tCur‖⁻¹ •
      (ConvexBody.planarSupportCurve p tNext - ConvexBody.planarSupportCurve p tCur)
    vOut = vIn - (2 * inner ℝ vIn (ConvexBody.planarUnitVec tCur)) •
      ConvexBody.planarUnitVec tCur

/-- Definitional unfolding of `Dynamics.IsElasticBilliardStep`. -/
theorem isElasticBilliardStep_def (p : ℝ → ℝ) (tPrev tCur tNext : ℝ) :
    IsElasticBilliardStep p tPrev tCur tNext =
      (ConvexBody.planarSupportCurve p tPrev ≠ ConvexBody.planarSupportCurve p tCur ∧
        ConvexBody.planarSupportCurve p tCur ≠ ConvexBody.planarSupportCurve p tNext ∧
        let vIn := ‖ConvexBody.planarSupportCurve p tCur -
          ConvexBody.planarSupportCurve p tPrev‖⁻¹ •
          (ConvexBody.planarSupportCurve p tCur - ConvexBody.planarSupportCurve p tPrev)
        let vOut := ‖ConvexBody.planarSupportCurve p tNext -
          ConvexBody.planarSupportCurve p tCur‖⁻¹ •
          (ConvexBody.planarSupportCurve p tNext - ConvexBody.planarSupportCurve p tCur)
        vOut = vIn - (2 * inner ℝ vIn (ConvexBody.planarUnitVec tCur)) •
          ConvexBody.planarUnitVec tCur) := (rfl)

/-- Logical characterization of `Dynamics.IsElasticBilliardStep`. -/
@[simp, grind =]
theorem isElasticBilliardStep_iff {p : ℝ → ℝ} {tPrev tCur tNext : ℝ} :
    IsElasticBilliardStep p tPrev tCur tNext ↔
      ConvexBody.planarSupportCurve p tPrev ≠ ConvexBody.planarSupportCurve p tCur ∧
        ConvexBody.planarSupportCurve p tCur ≠ ConvexBody.planarSupportCurve p tNext ∧
        let vIn := ‖ConvexBody.planarSupportCurve p tCur -
          ConvexBody.planarSupportCurve p tPrev‖⁻¹ •
          (ConvexBody.planarSupportCurve p tCur - ConvexBody.planarSupportCurve p tPrev)
        let vOut := ‖ConvexBody.planarSupportCurve p tNext -
          ConvexBody.planarSupportCurve p tCur‖⁻¹ •
          (ConvexBody.planarSupportCurve p tNext - ConvexBody.planarSupportCurve p tCur)
        vOut = vIn - (2 * inner ℝ vIn (ConvexBody.planarUnitVec tCur)) •
          ConvexBody.planarUnitVec tCur := Iff.rfl

/-- Variational characterization of specular billiard reflection: for a strictly positive $C^2$
planar support function $p$ and distinct consecutive angles modulo $2\pi$, elastic reflection at
`tCur` is equivalent to stationarity
`billiardChordPartial₁ p tCur tNext + billiardChordPartial₂ p tPrev tCur = 0`. -/
theorem isElasticBilliardStep_iff_partial_add_eq_zero {p : ℝ → ℝ}
    (hp : ConvexBody.IsPlanarSupportFun p) {tPrev tCur tNext : ℝ}
    (hPrev : ∀ k : ℤ, tCur - tPrev ≠ k * (2 * Real.pi))
    (hNext : ∀ k : ℤ, tNext - tCur ≠ k * (2 * Real.pi)) :
    IsElasticBilliardStep p tPrev tCur tNext ↔
      billiardChordPartial₁ p tCur tNext + billiardChordPartial₂ p tPrev tCur = 0 := by
  have hPrev' : ∀ k : ℤ, tPrev - tCur ≠ k * (2 * Real.pi) := fun k hk ↦
    hPrev (-k) (by push_cast; linarith)
  have hnePrev : ConvexBody.planarSupportCurve p tPrev ≠ ConvexBody.planarSupportCurve p tCur :=
    fun heq ↦ let ⟨k, hk⟩ := (planarSupportCurve_eq_iff_exists_int hp).mp heq; hPrev' k hk
  have hneNext : ConvexBody.planarSupportCurve p tCur ≠ ConvexBody.planarSupportCurve p tNext :=
    fun heq ↦ let ⟨k, hk⟩ := (planarSupportCurve_eq_iff_exists_int hp).mp heq.symm; hNext k hk
  set L₁ : ℝ := ‖ConvexBody.planarSupportCurve p tCur - ConvexBody.planarSupportCurve p tPrev‖
  set L₂ : ℝ := ‖ConvexBody.planarSupportCurve p tNext - ConvexBody.planarSupportCurve p tCur‖
  have hL₁ : 0 < L₁ := norm_sub_pos_iff.mpr hnePrev.symm
  have hL₂ : 0 < L₂ := norm_sub_pos_iff.mpr hneNext.symm
  set vIn := L₁⁻¹ • (ConvexBody.planarSupportCurve p tCur - ConvexBody.planarSupportCurve p tPrev)
  set vOut := L₂⁻¹ • (ConvexBody.planarSupportCurve p tNext - ConvexBody.planarSupportCurve p tCur)
  have hvIn_norm : ‖vIn‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL₁.le), inv_mul_cancel₀ hL₁.ne']
  have hvOut_norm : ‖vOut‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL₂.le), inv_mul_cancel₀ hL₂.ne']
  have hvIn_e : 0 < inner ℝ vIn (ConvexBody.planarUnitVec tCur) := by
    rw [real_inner_smul_left, inner_sub_left, ConvexBody.inner_planarSupportCurve_planarUnitVec]
    exact mul_pos (inv_pos.mpr hL₁) (sub_pos.mpr (inner_planarSupportCurve_lt hp hPrev'))
  have hvOut_e : inner ℝ vOut (ConvexBody.planarUnitVec tCur) < 0 := by
    rw [real_inner_smul_left, inner_sub_left, ConvexBody.inner_planarSupportCurve_planarUnitVec]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr hL₂)
      (sub_neg.mpr (inner_planarSupportCurve_lt hp hNext))
  have hc2 : ContDiff ℝ 2 p := by rw [ConvexBody.isPlanarSupportFun_def] at hp; exact hp.2.2.1
  have hcurv : 0 < deriv (deriv p) tCur + p tCur := by
    rw [ConvexBody.isPlanarSupportFun_def] at hp; exact hp.2.2.2 tCur
  have hP₁ : billiardChordPartial₁ p tCur tNext =
      -(deriv (deriv p) tCur + p tCur) * inner ℝ vOut (ConvexBody.planarTangentVec tCur) := by
    rw [billiardChordPartial₁_eq_inner hc2 hneNext,
      show billiardChordLen p tCur tNext = L₂ from norm_sub_rev _ _]
    dsimp only [vOut]
    rw [real_inner_smul_left, show ConvexBody.planarSupportCurve p tCur -
        ConvexBody.planarSupportCurve p tNext = -(ConvexBody.planarSupportCurve p tNext -
          ConvexBody.planarSupportCurve p tCur) by abel, inner_neg_left]
    field_simp [hL₂.ne']
  have hP₂ : billiardChordPartial₂ p tPrev tCur =
      (deriv (deriv p) tCur + p tCur) * inner ℝ vIn (ConvexBody.planarTangentVec tCur) := by
    rw [billiardChordPartial₂_eq_inner hc2 hnePrev,
      show billiardChordLen p tPrev tCur = L₁ from norm_sub_rev _ _]
    dsimp only [vIn]; rw [real_inner_smul_left]; field_simp [hL₁.ne']
  rw [isElasticBilliardStep_iff, hP₁, hP₂]
  refine ⟨fun ⟨_, _, hrefl⟩ ↦ ?_, fun hsum ↦ ⟨hnePrev, hneNext, ?_⟩⟩
  · have hrefl' : vOut = vIn - (2 * inner ℝ vIn (ConvexBody.planarUnitVec tCur)) •
        ConvexBody.planarUnitVec tCur := hrefl
    have htan : inner ℝ vOut (ConvexBody.planarTangentVec tCur) =
        inner ℝ vIn (ConvexBody.planarTangentVec tCur) := by
      have := congr_arg (fun v ↦ inner ℝ v (ConvexBody.planarTangentVec tCur)) hrefl'
      simpa only [inner_sub_left, real_inner_smul_left,
        ConvexBody.inner_planarUnitVec_planarTangentVec, mul_zero, sub_zero] using this
    rw [htan]; ring
  · have htan : inner ℝ vOut (ConvexBody.planarTangentVec tCur) =
        inner ℝ vIn (ConvexBody.planarTangentVec tCur) := by
      have : (deriv (deriv p) tCur + p tCur) *
          (inner ℝ vIn (ConvexBody.planarTangentVec tCur) -
            inner ℝ vOut (ConvexBody.planarTangentVec tCur)) = 0 := by linarith
      rcases mul_eq_zero.mp this with hc0 | h0 <;> linarith
    have hsqIn := norm_sq_planarFrame vIn tCur
    have hsqOut := norm_sq_planarFrame vOut tCur
    rw [hvIn_norm, one_pow] at hsqIn; rw [hvOut_norm, one_pow, htan] at hsqOut
    have he_neg : inner ℝ vOut (ConvexBody.planarUnitVec tCur) =
        -inner ℝ vIn (ConvexBody.planarUnitVec tCur) := by nlinarith
    change vOut = vIn - (2 * inner ℝ vIn (ConvexBody.planarUnitVec tCur)) •
      ConvexBody.planarUnitVec tCur
    have hLHS := decomp_planarFrame vOut tCur
    have hRHS := decomp_planarFrame vIn tCur
    rw [htan, he_neg] at hLHS
    ext i
    have hiL := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i) hLHS
    have hiR := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i) hRHS
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hiL hiR ⊢
    linarith

/-- A bi-infinite sequence $\theta \colon \mathbb{Z} \to \mathbb{R}$ is an elastic billiard orbit
if `IsElasticBilliardStep p (θ (k - 1)) (θ k) (θ (k + 1))` holds for every $k \in \mathbb{Z}$. -/
def IsElasticBilliardOrbit (p : ℝ → ℝ) (θ : ℤ → ℝ) : Prop :=
  ∀ k : ℤ, IsElasticBilliardStep p (θ (k - 1)) (θ k) (θ (k + 1))

/-- Definitional unfolding of `Dynamics.IsElasticBilliardOrbit`. -/
theorem isElasticBilliardOrbit_def (p : ℝ → ℝ) (θ : ℤ → ℝ) :
    IsElasticBilliardOrbit p θ =
      ∀ k : ℤ, IsElasticBilliardStep p (θ (k - 1)) (θ k) (θ (k + 1)) := (rfl)

/-- Logical characterization of `Dynamics.IsElasticBilliardOrbit`. -/
@[simp, grind =]
theorem isElasticBilliardOrbit_iff {p : ℝ → ℝ} {θ : ℤ → ℝ} :
    IsElasticBilliardOrbit p θ ↔
      ∀ k : ℤ, IsElasticBilliardStep p (θ (k - 1)) (θ k) (θ (k + 1)) := Iff.rfl

/-- Geometric chord tangency: the billiard chord through `x_p(t₁)` and `x_p(t₂)` meets $C$ at a
point $z \in C$ on the affine chord line while keeping $C$ on one closed side of that line. -/
def IsChordTangentTo (p : ℝ → ℝ) (C : Set (EuclideanSpace ℝ (Fin 2))) (t₁ t₂ : ℝ) : Prop :=
  ∃ z ∈ C, ∃ s : ℝ,
    z = ConvexBody.planarSupportCurve p t₁ +
      s • (ConvexBody.planarSupportCurve p t₂ - ConvexBody.planarSupportCurve p t₁) ∧
    let w := ConvexBody.planarSupportCurve p t₂ - ConvexBody.planarSupportCurve p t₁
    let n := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-w 1, w 0]
    (∀ y ∈ C, inner ℝ (y - z) n ≤ 0) ∨ (∀ y ∈ C, 0 ≤ inner ℝ (y - z) n)

/-- Definitional unfolding of `Dynamics.IsChordTangentTo`. -/
theorem isChordTangentTo_def (p : ℝ → ℝ) (C : Set (EuclideanSpace ℝ (Fin 2))) (t₁ t₂ : ℝ) :
    IsChordTangentTo p C t₁ t₂ =
      (∃ z ∈ C, ∃ s : ℝ,
        z = ConvexBody.planarSupportCurve p t₁ +
          s • (ConvexBody.planarSupportCurve p t₂ - ConvexBody.planarSupportCurve p t₁) ∧
        let w := ConvexBody.planarSupportCurve p t₂ - ConvexBody.planarSupportCurve p t₁
        let n := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-w 1, w 0]
        (∀ y ∈ C, inner ℝ (y - z) n ≤ 0) ∨ (∀ y ∈ C, 0 ≤ inner ℝ (y - z) n)) := (rfl)

/-- Logical characterization of `Dynamics.IsChordTangentTo`. -/
@[simp, grind =]
theorem isChordTangentTo_iff {p : ℝ → ℝ} {C : Set (EuclideanSpace ℝ (Fin 2))} {t₁ t₂ : ℝ} :
    IsChordTangentTo p C t₁ t₂ ↔
      ∃ z ∈ C, ∃ s : ℝ,
        z = ConvexBody.planarSupportCurve p t₁ +
          s • (ConvexBody.planarSupportCurve p t₂ - ConvexBody.planarSupportCurve p t₁) ∧
        let w := ConvexBody.planarSupportCurve p t₂ - ConvexBody.planarSupportCurve p t₁
        let n := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-w 1, w 0]
        (∀ y ∈ C, inner ℝ (y - z) n ≤ 0) ∨ (∀ y ∈ C, 0 ≤ inner ℝ (y - z) n) := Iff.rfl

/-- A nonempty planar set $C \subseteq \mathbb{R}^2$ is a geometric billiard caustic for $p$ if
every elastic billiard orbit having one chord tangent to $C$ has all of its chords tangent to
$C$. -/
def IsGeometricCaustic (p : ℝ → ℝ) (C : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  C.Nonempty ∧ ∀ θ : ℤ → ℝ, IsElasticBilliardOrbit p θ →
    (∃ k₀ : ℤ, IsChordTangentTo p C (θ k₀) (θ (k₀ + 1))) →
      ∀ k : ℤ, IsChordTangentTo p C (θ k) (θ (k + 1))

/-- Definitional unfolding of `Dynamics.IsGeometricCaustic`. -/
theorem isGeometricCaustic_def (p : ℝ → ℝ) (C : Set (EuclideanSpace ℝ (Fin 2))) :
    IsGeometricCaustic p C =
      (C.Nonempty ∧ ∀ θ : ℤ → ℝ, IsElasticBilliardOrbit p θ →
        (∃ k₀ : ℤ, IsChordTangentTo p C (θ k₀) (θ (k₀ + 1))) →
          ∀ k : ℤ, IsChordTangentTo p C (θ k) (θ (k + 1))) := (rfl)

/-- Logical characterization of `Dynamics.IsGeometricCaustic`. -/
@[simp, grind =]
theorem isGeometricCaustic_iff {p : ℝ → ℝ} {C : Set (EuclideanSpace ℝ (Fin 2))} :
    IsGeometricCaustic p C ↔
      C.Nonempty ∧ ∀ θ : ℤ → ℝ, IsElasticBilliardOrbit p θ →
        (∃ k₀ : ℤ, IsChordTangentTo p C (θ k₀) (θ (k₀ + 1))) →
          ∀ k : ℤ, IsChordTangentTo p C (θ k) (θ (k + 1)) := Iff.rfl

private lemma planarSupportCurve_const (R θ : ℝ) :
    ConvexBody.planarSupportCurve (fun _ ↦ R) θ = R • ConvexBody.planarUnitVec θ := by
  rw [ConvexBody.planarSupportCurve_def, deriv_const, zero_smul, add_zero]

private lemma isChordTangentTo_singleton_zero_const_iff {R : ℝ} (hR : 0 < R) {t₁ t₂ : ℝ} :
    IsChordTangentTo (fun _ ↦ R) {(0 : EuclideanSpace ℝ (Fin 2))} t₁ t₂ ↔
      ConvexBody.planarUnitVec t₂ = -ConvexBody.planarUnitVec t₁ := by
  constructor
  · rintro ⟨z, hz, s, hzs, -⟩
    rw [mem_singleton_iff] at hz; subst hz
    rw [planarSupportCurve_const, planarSupportCurve_const] at hzs
    have heq_vec : s • ConvexBody.planarUnitVec t₂ = (s - 1) • ConvexBody.planarUnitVec t₁ := by
      refine smul_right_injective _ hR.ne' ?_
      ext i
      have hi := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i) hzs
      simp only [PiLp.zero_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
        smul_eq_mul] at hi ⊢; linarith
    have hnorm_sq : s ^ 2 = (s - 1) ^ 2 := by
      have := congr_arg (fun v ↦ ‖v‖ ^ 2) heq_vec
      simpa [norm_smul, mul_pow, ConvexBody.norm_planarUnitVec] using this
    rw [show s = 1 / 2 by linarith] at heq_vec
    ext i
    have hi := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i) heq_vec
    simp only [PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul] at hi ⊢; linarith
  · intro hanti
    refine ⟨0, mem_singleton 0, 1 / 2, ?_, Or.inl fun y hy ↦ ?_⟩
    · rw [planarSupportCurve_const, planarSupportCurve_const, hanti]
      ext i
      simp only [PiLp.zero_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
        PiLp.neg_apply, smul_eq_mul]; ring
    · rw [mem_singleton_iff] at hy; simp [hy]

/-- Benchmark witness: for every radius $R > 0$, the singleton origin `{(0)}` is a geometric
caustic of the circular billiard table with constant support function `fun _ ↦ R`. -/
theorem isGeometricCaustic_singleton_zero_const {R : ℝ} (hR : 0 < R) :
    IsGeometricCaustic (fun _ ↦ R) {(0 : EuclideanSpace ℝ (Fin 2))} := by
  refine ⟨singleton_nonempty 0, fun θ horb ⟨k₀, hk₀⟩ ↦ ?_⟩
  have hstep_fwd : ∀ j : ℤ,
      ConvexBody.planarUnitVec (θ (j + 1)) = -ConvexBody.planarUnitVec (θ j) →
      ConvexBody.planarUnitVec (θ (j + 2)) = -ConvexBody.planarUnitVec (θ (j + 1)) := by
    intro j hj
    have hst := horb (j + 1)
    rw [show j + 1 - 1 = j by ring, show j + 1 + 1 = j + 2 by ring,
      isElasticBilliardStep_iff] at hst
    rcases hst with ⟨_, hneNext, hrefl⟩
    dsimp only at hrefl
    rw [planarSupportCurve_const, planarSupportCurve_const, planarSupportCurve_const] at hrefl
    set e₁ := ConvexBody.planarUnitVec (θ (j + 1))
    set e₂ := ConvexBody.planarUnitVec (θ (j + 2))
    have he₀_eq : ConvexBody.planarUnitVec (θ j) = -e₁ := by rw [hj, neg_neg]
    rw [he₀_eq] at hrefl
    have hdiff : R • e₁ - R • -e₁ = (2 * R) • e₁ := by
      ext i; simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]; ring
    have hnorm : ‖(2 * R) • e₁‖ = 2 * R := by
      rw [norm_smul, ConvexBody.norm_planarUnitVec, mul_one, Real.norm_of_nonneg (by positivity)]
    have hvIn : (2 * R)⁻¹ • ((2 * R) • e₁) = e₁ := by
      rw [smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
    have hRHS : e₁ - (2 : ℝ) • e₁ = -e₁ := by
      ext i; simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]; ring
    rw [hdiff, hnorm, hvIn, ConvexBody.inner_planarUnitVec_planarUnitVec, sub_self, Real.cos_zero,
      mul_one, hRHS] at hrefl
    set L : ℝ := ‖R • e₂ - R • e₁‖
    have hL_pos : 0 < L := by
      rw [planarSupportCurve_const, planarSupportCurve_const] at hneNext
      exact norm_sub_pos_iff.mpr hneNext.symm
    have hvec : R • e₂ - R • e₁ = -(L • e₁) := by
      have := congr_arg (L • ·) hrefl
      rwa [smul_smul, mul_inv_cancel₀ hL_pos.ne', one_smul, smul_neg] at this
    have he₂_eq : R • e₂ = (R - L) • e₁ := by
      ext i; have hi := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i) hvec
      simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul] at hi ⊢; linarith
    have hnorm_sq : R ^ 2 = (R - L) ^ 2 := by
      have := congr_arg (fun v ↦ ‖v‖ ^ 2) he₂_eq
      simpa [e₁, e₂, norm_smul, mul_pow, ConvexBody.norm_planarUnitVec] using this
    rw [show R - L = -R by nlinarith, neg_smul] at he₂_eq
    exact smul_right_injective _ hR.ne' (by simpa [smul_neg] using he₂_eq)
  have hstep_bwd : ∀ j : ℤ,
      ConvexBody.planarUnitVec (θ (j + 1)) = -ConvexBody.planarUnitVec (θ j) →
      ConvexBody.planarUnitVec (θ j) = -ConvexBody.planarUnitVec (θ (j - 1)) := by
    intro j hj
    have hst := horb j; rw [isElasticBilliardStep_iff] at hst
    rcases hst with ⟨hnePrev, _, hrefl⟩; dsimp only at hrefl
    rw [planarSupportCurve_const, planarSupportCurve_const, planarSupportCurve_const, hj] at hrefl
    set e₁ := ConvexBody.planarUnitVec (θ j)
    set e₀ := ConvexBody.planarUnitVec (θ (j - 1))
    have hdiff : R • -e₁ - R • e₁ = (-2 * R) • e₁ := by
      ext i; simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]; ring
    have hnorm : ‖(-2 * R) • e₁‖ = 2 * R := by
      rw [norm_smul, ConvexBody.norm_planarUnitVec, mul_one, Real.norm_eq_abs,
        show -2 * R = -(2 * R) by ring, abs_neg, abs_of_pos (by positivity)]
    have hvOut : (2 * R)⁻¹ • ((-2 * R) • e₁) = -e₁ := by
      rw [smul_smul, show (2 * R)⁻¹ * (-2 * R) = -1 by field_simp [hR.ne'], neg_one_smul]
    rw [hdiff, hnorm, hvOut] at hrefl
    set L : ℝ := ‖R • e₁ - R • e₀‖
    have hL_pos : 0 < L := by
      rw [planarSupportCurve_const, planarSupportCurve_const] at hnePrev
      exact norm_sub_pos_iff.mpr hnePrev.symm
    set vIn := L⁻¹ • (R • e₁ - R • e₀)
    have hvIn_tan : inner ℝ vIn (ConvexBody.planarTangentVec (θ j)) = 0 := by
      have h1 := congr_arg (fun v ↦ inner ℝ v (ConvexBody.planarTangentVec (θ j))) hrefl
      simpa [vIn, e₁, inner_neg_left, inner_sub_left, real_inner_smul_left,
        ConvexBody.inner_planarUnitVec_planarTangentVec] using h1.symm
    have hvIn_e : inner ℝ vIn e₁ = 1 := by
      have h1 := congr_arg (fun v ↦ inner ℝ v e₁) hrefl
      simp only [e₁, inner_neg_left, inner_sub_left, real_inner_smul_left,
        ConvexBody.inner_planarUnitVec_planarUnitVec, sub_self, Real.cos_zero, mul_one] at h1
      linarith
    have hvIn_eq : vIn = e₁ := by
      rw [decomp_planarFrame vIn (θ j), hvIn_e, hvIn_tan, one_smul, zero_smul, add_zero]
    have hvec : R • e₁ - R • e₀ = L • e₁ := by
      have := congr_arg (L • ·) hvIn_eq; dsimp only [vIn] at this
      rwa [smul_smul, mul_inv_cancel₀ hL_pos.ne', one_smul] at this
    have he₀_eq : R • e₀ = (R - L) • e₁ := by
      ext i; have hi := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i) hvec
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hi ⊢; linarith
    have hnorm_sq : R ^ 2 = (R - L) ^ 2 := by
      have := congr_arg (fun v ↦ ‖v‖ ^ 2) he₀_eq
      simpa [e₀, e₁, norm_smul, mul_pow, ConvexBody.norm_planarUnitVec] using this
    rw [show R - L = -R by nlinarith, neg_smul] at he₀_eq
    have he_prev : e₀ = -e₁ := smul_right_injective _ hR.ne' (by simpa [smul_neg] using he₀_eq)
    rw [he_prev, neg_neg]
  have hbase : ConvexBody.planarUnitVec (θ (k₀ + 1)) = -ConvexBody.planarUnitVec (θ k₀) :=
    (isChordTangentTo_singleton_zero_const_iff hR).mp hk₀
  have hnat_fwd : ∀ n : ℕ,
      ConvexBody.planarUnitVec (θ (k₀ + n + 1)) = -ConvexBody.planarUnitVec (θ (k₀ + n)) := by
    intro n; induction n with
    | zero => simpa using hbase
    | succ n ih =>
      have h1 := hstep_fwd (k₀ + n) ih
      rwa [show k₀ + (n : ℤ) + 2 = k₀ + ((n + 1 : ℕ) : ℤ) + 1 by push_cast; ring,
        show k₀ + (n : ℤ) + 1 = k₀ + ((n + 1 : ℕ) : ℤ) by push_cast; ring] at h1
  have hnat_bwd : ∀ n : ℕ,
      ConvexBody.planarUnitVec (θ (k₀ - n + 1)) = -ConvexBody.planarUnitVec (θ (k₀ - n)) := by
    intro n; induction n with
    | zero => simpa using hbase
    | succ n ih =>
      have h1 := hstep_bwd (k₀ - n) ih
      have hsub1 : k₀ - ((n : ℤ) + 1) + 1 = k₀ - (n : ℤ) := by ring
      have hsub2 : k₀ - ((n : ℤ) + 1) = k₀ - (n : ℤ) - 1 := by ring
      push_cast; rwa [hsub1, hsub2]
  intro k
  refine (isChordTangentTo_singleton_zero_const_iff hR).mpr ?_
  by_cases hle : k₀ ≤ k
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = k₀ + n := ⟨Int.toNat (k - k₀), by omega⟩
    exact hnat_fwd n
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = k₀ - n := ⟨Int.toNat (k₀ - k), by omega⟩
    exact hnat_bwd n

end Dynamics
