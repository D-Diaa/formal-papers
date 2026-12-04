module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Smooth Radial Biharmonic Virial Cutoffs and Hessian Quadratic Bounds

This module constructs the $C^\infty$ radial virial cutoff $\phi_R(x) = R^2 \phi(\|x\| / R)$ on
`EuclideanSpace ℝ (Fin N)` built from `Real.smoothTransition`, and establishes all one-dimensional
profile identities, global $C^\infty$ smoothness across the origin, gradient and Hessian formulas,
radial Laplacian identities, scaling laws, dyadic annulus support inclusions, uniform derivative
and polyharmonic bounds, the sharp non-radial complex Hessian quadratic-form bound, and the $C^2$
obstruction to piecewise-quadratic splicing at $r = 1$.

## Main declarations

- `BiharmonicSchrodinger.virialAuxG`, `BiharmonicSchrodinger.virialChi`,
  `BiharmonicSchrodinger.virialProfile`, `BiharmonicSchrodinger.virialRadialProfile`:
  smooth one-dimensional radial cutoff factors and integrated profiles.
- `BiharmonicSchrodinger.virialCutoff`: smooth radial cutoff
  $\phi_R(x) = R^2 \phi(\|x\| / R)$ on `EuclideanSpace ℝ (Fin N)`.
- `BiharmonicSchrodinger.contDiff_virialCutoff`: global $C^\infty$ regularity of
  `virialCutoff N R` for $R > 0$.
- `BiharmonicSchrodinger.gradient_virialCutoff`,
  `BiharmonicSchrodinger.fderiv_fderiv_virialCutoff_single`,
  `BiharmonicSchrodinger.laplacian_virialCutoff_of_ne_zero`,
  `BiharmonicSchrodinger.laplacian_virialCutoff_of_norm_lt`: gradient, coordinate Hessian,
  and radial Laplacian identities.
- `BiharmonicSchrodinger.exists_norm_iteratedFDeriv_virialCutoff_le`,
  `BiharmonicSchrodinger.support_iteratedFDeriv_virialCutoff_subset_annulus`,
  `BiharmonicSchrodinger.exists_abs_laplacian_laplacian_virialCutoff_le`,
  `BiharmonicSchrodinger.exists_abs_fderiv_fderiv_laplacian_virialCutoff_single_le`,
  `BiharmonicSchrodinger.exists_abs_laplacian_laplacian_laplacian_virialCutoff_le`:
  scaling derivative bounds and dyadic support localizations.
- `BiharmonicSchrodinger.hessian_virialCutoff_quadratic_re_le`: non-radial complex Hessian
  quadratic-form bound
  $\mathrm{Re}\sum_{i,j,k} (\partial_{jk}\phi_R(x)) H_{ik}\overline{H_{ij}} \le
  2\sum_{i,j}|H_{ij}|^2$.
- `BiharmonicSchrodinger.not_exists_contDiffOn_two_piecewise_quadratic`: non-existence of a
  $C^2$ splice on $[0, \infty)$ joining $2r$ on $[0, 1]$ to $2r - 2(r - 1)^2$ on
  $(1, 1 + 1 / \sqrt{2})$.
-/

@[expose] public section

noncomputable section

namespace BiharmonicSchrodinger

open Filter Function InnerProductSpace MeasureTheory Metric Real Set
open scoped ComplexConjugate ContDiff Gradient Laplacian RealInnerProductSpace Topology

/-! ### Smooth One-Dimensional Radial Virial Profiles -/

/-- Smooth radial cutoff factor $g(r) = 1 - \theta(r - 1)$ constructed from
`Real.smoothTransition`, equal to $1$ for $r \le 1$, nonincreasing on $\mathbb{R}$, and equal to
$0$ for $r \ge 2$. -/
def virialAuxG (r : ℝ) : ℝ := 1 - Real.smoothTransition (r - 1)

/-- Definitional expansion of `virialAuxG`. -/
theorem virialAuxG_def : virialAuxG = fun r ↦ 1 - Real.smoothTransition (r - 1) := rfl

private theorem contDiff_virialAuxG_aux {n : ℕ∞} : ContDiff ℝ n virialAuxG :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))

/-- The auxiliary radial factor `virialAuxG` is infinitely smooth on $\mathbb{R}$. -/
theorem contDiff_virialAuxG : ContDiff ℝ (⊤ : ℕ∞) virialAuxG := contDiff_virialAuxG_aux

/-- For $r \le 1$, the auxiliary radial factor `virialAuxG` equals $1$. -/
theorem virialAuxG_of_le_one {r : ℝ} (hr : r ≤ 1) : virialAuxG r = 1 := by
  rw [virialAuxG, Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]

@[simp, grind =]
theorem virialAuxG_zero : virialAuxG 0 = 1 := virialAuxG_of_le_one zero_le_one

@[simp, grind =]
theorem virialAuxG_one : virialAuxG 1 = 1 := virialAuxG_of_le_one le_rfl

/-- For $2 \le r$, the auxiliary radial factor `virialAuxG` vanishes. -/
theorem virialAuxG_of_two_le {r : ℝ} (hr : 2 ≤ r) : virialAuxG r = 0 := by
  rw [virialAuxG, Real.smoothTransition.one_of_one_le (by linarith), sub_self]

/-- The auxiliary radial factor `virialAuxG` is nonnegative everywhere. -/
theorem virialAuxG_nonneg (r : ℝ) : 0 ≤ virialAuxG r :=
  sub_nonneg.2 (Real.smoothTransition.le_one (r - 1))

/-- The auxiliary radial factor `virialAuxG` is bounded above by $1$ everywhere. -/
theorem virialAuxG_le_one (r : ℝ) : virialAuxG r ≤ 1 :=
  sub_le_self 1 (Real.smoothTransition.nonneg (r - 1))

/-- The auxiliary radial factor `virialAuxG` is antitone on $\mathbb{R}$. -/
theorem antitone_virialAuxG : Antitone virialAuxG := fun _ _ hxy ↦
  sub_le_sub_left (Real.smoothTransition.monotone (by linarith)) 1

/-- The derivative of `virialAuxG` is nonpositive everywhere on $\mathbb{R}$. -/
theorem deriv_virialAuxG_nonpos (r : ℝ) : deriv virialAuxG r ≤ 0 :=
  antitone_virialAuxG.deriv_nonpos

/-- For $r \le 1$, the derivative of `virialAuxG` vanishes. -/
theorem deriv_virialAuxG_of_le_one {r : ℝ} (hr : r ≤ 1) : deriv virialAuxG r = 0 := by
  have hlt : ∀ s < (1 : ℝ), deriv virialAuxG s = 0 := fun s hs ↦ by
    have hev : virialAuxG =ᶠ[𝓝 s] fun _ ↦ (1 : ℝ) := by
      filter_upwards [gt_mem_nhds hs] with t ht using virialAuxG_of_le_one ht.le
    rw [hev.deriv_eq, deriv_const]
  rcases lt_or_eq_of_le hr with hr' | rfl
  · exact hlt r hr'
  · have hcont := (contDiff_virialAuxG.continuous_deriv (by simp)).continuousAt (x := 1)
    have hne : (𝓝[<] (1 : ℝ)).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.1 (by simp [closure_Iio])
    exact tendsto_nhds_unique' hne (hcont.tendsto.mono_left inf_le_left)
      (tendsto_const_nhds.congr'
        (eventually_nhdsWithin_iff.2 <| .of_forall fun s hs ↦ (hlt s hs).symm))

/-- For $2 \le r$, the derivative of `virialAuxG` vanishes. -/
theorem deriv_virialAuxG_of_two_le {r : ℝ} (hr : 2 ≤ r) : deriv virialAuxG r = 0 := by
  have hgt : ∀ s > (2 : ℝ), deriv virialAuxG s = 0 := fun s hs ↦ by
    have hev : virialAuxG =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) := by
      filter_upwards [lt_mem_nhds hs] with t ht using virialAuxG_of_two_le ht.le
    rw [hev.deriv_eq, deriv_const]
  rcases lt_or_eq_of_le hr with hr' | rfl
  · exact hgt r hr'
  · have hcont := (contDiff_virialAuxG.continuous_deriv (by simp)).continuousAt (x := 2)
    have hne : (𝓝[>] (2 : ℝ)).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.1 (by simp [closure_Ioi])
    exact tendsto_nhds_unique' hne (hcont.tendsto.mono_left inf_le_left)
      (tendsto_const_nhds.congr'
        (eventually_nhdsWithin_iff.2 <| .of_forall fun s hs ↦ (hgt s hs).symm))

/-- First-derivative radial cutoff integrand $\chi(r) = 2 r g(r)$. -/
def virialChi (r : ℝ) : ℝ := 2 * r * virialAuxG r

/-- Definitional expansion of `virialChi`. -/
theorem virialChi_def : virialChi = fun r ↦ 2 * r * virialAuxG r := rfl

private theorem contDiff_virialChi_aux {n : ℕ∞} : ContDiff ℝ n virialChi :=
  (contDiff_const.mul contDiff_id).mul contDiff_virialAuxG_aux

/-- The radial integrand `virialChi` is infinitely smooth on $\mathbb{R}$. -/
theorem contDiff_virialChi : ContDiff ℝ (⊤ : ℕ∞) virialChi := contDiff_virialChi_aux

/-- Unit-scale radial virial profile $\phi(r) = \int_0^r \chi(s)\,ds$. -/
def virialProfile (r : ℝ) : ℝ := ∫ s in (0 : ℝ)..r, virialChi s

/-- Definitional expansion of `virialProfile`. -/
theorem virialProfile_def : virialProfile = fun r ↦ ∫ s in (0 : ℝ)..r, virialChi s := rfl

@[simp, grind =]
theorem virialProfile_zero : virialProfile 0 = 0 := by simp [virialProfile]

/-- The unit-scale profile `virialProfile` has derivative `virialChi r` at every
$r \in \mathbb{R}$. -/
theorem hasDerivAt_virialProfile (r : ℝ) : HasDerivAt virialProfile (virialChi r) r :=
  (contDiff_virialChi.continuous.integral_hasStrictDerivAt 0 r).hasDerivAt

@[simp, grind =]
theorem deriv_virialProfile (r : ℝ) : deriv virialProfile r = virialChi r :=
  (hasDerivAt_virialProfile r).deriv

private theorem contDiff_virialProfile_aux {n : ℕ∞} : ContDiff ℝ n virialProfile := by
  refine contDiff_all_iff_nat.2 (fun m ↦ ?_) n
  cases m with
  | zero =>
    exact contDiff_zero.2
      (Differentiable.continuous fun r ↦ (hasDerivAt_virialProfile r).differentiableAt)
  | succ m =>
    rw [show ((m + 1 : ℕ) : WithTop ℕ∞) = (m : WithTop ℕ∞) + 1 from rfl]
    refine contDiff_succ_iff_deriv.2
      ⟨fun r ↦ (hasDerivAt_virialProfile r).differentiableAt, by simp, ?_⟩
    simpa [funext deriv_virialProfile] using contDiff_virialChi_aux (n := m)

/-- The unit-scale profile `virialProfile` is infinitely smooth on $\mathbb{R}$. -/
theorem contDiff_virialProfile : ContDiff ℝ (⊤ : ℕ∞) virialProfile := contDiff_virialProfile_aux

/-- For $r \le 1$, the unit-scale profile satisfies $\phi(r) = r^2$. -/
theorem virialProfile_of_le_one {r : ℝ} (hr : r ≤ 1) : virialProfile r = r ^ 2 := by
  rw [virialProfile]
  have hcongr : EqOn virialChi (fun s ↦ 2 * s) (uIcc 0 r) := fun s hs ↦ by
    rw [virialChi, virialAuxG_of_le_one (hs.2.trans (max_le zero_le_one hr)), mul_one]
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul, integral_id]
  ring

/-- For $2 \le r$, the unit-scale profile is constant and equal to $\phi(2)$. -/
theorem virialProfile_of_two_le {r : ℝ} (hr : 2 ≤ r) : virialProfile r = virialProfile 2 := by
  have hint1 : IntervalIntegrable virialChi volume 0 2 :=
    contDiff_virialChi.continuous.intervalIntegrable 0 2
  have hint2 : IntervalIntegrable virialChi volume 2 r :=
    contDiff_virialChi.continuous.intervalIntegrable 2 r
  rw [virialProfile, ← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hcongr : EqOn virialChi (fun _ ↦ (0 : ℝ)) (uIcc 2 r) := fun s hs ↦ by
    rw [virialChi, virialAuxG_of_two_le ((min_eq_left hr).symm.trans_le hs.1), mul_zero]
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero, add_zero,
    ← virialProfile]

/-- Rescaled radial virial profile $\phi_R(r) = R^2 \phi(r / R)$. -/
def virialRadialProfile (R r : ℝ) : ℝ := R ^ 2 * virialProfile (r / R)

/-- Definitional expansion of `virialRadialProfile`. -/
theorem virialRadialProfile_def (R : ℝ) :
    virialRadialProfile R = fun r ↦ R ^ 2 * virialProfile (r / R) := rfl

@[simp, grind =]
theorem virialRadialProfile_zero (R : ℝ) : virialRadialProfile R 0 = 0 := by
  simp [virialRadialProfile]

private theorem contDiff_virialRadialProfile_aux {n : ℕ∞} (R : ℝ) :
    ContDiff ℝ n (virialRadialProfile R) :=
  contDiff_const.mul (contDiff_virialProfile_aux.comp (contDiff_id.div_const R))

/-- For every scale $R \in \mathbb{R}$, `virialRadialProfile R` is infinitely smooth on
$\mathbb{R}$. -/
theorem contDiff_virialRadialProfile (R : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (virialRadialProfile R) :=
  contDiff_virialRadialProfile_aux R

/-- Pointwise derivative of `virialRadialProfile R` for $R > 0$. -/
theorem hasDerivAt_virialRadialProfile {R : ℝ} (hR : 0 < R) (r : ℝ) :
    HasDerivAt (virialRadialProfile R) (2 * r * virialAuxG (r / R)) r := by
  have hd := (hasDerivAt_virialProfile (r / R)).comp r ((hasDerivAt_id' (x := r)).div_const R)
  refine (hd.const_mul (R ^ 2)).congr_deriv ?_
  rw [virialChi]
  field_simp [hR.ne']

/-- Exact first-derivative identity $\phi_R'(r) = 2 r g(r / R)$ for $R > 0$. -/
theorem deriv_virialRadialProfile {R : ℝ} (hR : 0 < R) (r : ℝ) :
    deriv (virialRadialProfile R) r = 2 * r * virialAuxG (r / R) :=
  (hasDerivAt_virialRadialProfile hR r).deriv

/-- Exact second-derivative identity $\phi_R''(r) = 2 g(r / R) + 2 (r / R) g'(r / R)$ for
$R > 0$. -/
theorem deriv_deriv_virialRadialProfile {R : ℝ} (hR : 0 < R) (r : ℝ) :
    deriv (deriv (virialRadialProfile R)) r =
      2 * virialAuxG (r / R) + 2 * (r / R) * deriv virialAuxG (r / R) := by
  rw [funext (deriv_virialRadialProfile hR)]
  have hd1 : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 r := by
    simpa using (hasDerivAt_id' (x := r)).const_mul (2 : ℝ)
  have hg' : HasDerivAt virialAuxG (deriv virialAuxG (r / R)) (r / R) :=
    (contDiff_virialAuxG.differentiable (by simp) (r / R)).hasDerivAt
  have hd2 := hg'.comp r ((hasDerivAt_id' (x := r)).div_const R)
  change HasDerivAt (fun s : ℝ ↦ virialAuxG (s / R)) (deriv virialAuxG (r / R) * (1 / R)) r at hd2
  exact (hd1.mul hd2).deriv.trans (by ring)

/-- For $R > 0$ and $r \le R$, the rescaled radial profile equals $r^2$. -/
theorem virialRadialProfile_of_le {R r : ℝ} (hR : 0 < R) (hr : r ≤ R) :
    virialRadialProfile R r = r ^ 2 := by
  rw [virialRadialProfile, virialProfile_of_le_one ((div_le_one hR).2 hr)]
  field_simp [hR.ne']

/-- For $R > 0$ and $r \le R$, the first derivative of `virialRadialProfile R` equals $2r$. -/
theorem deriv_virialRadialProfile_of_le {R r : ℝ} (hR : 0 < R) (hr : r ≤ R) :
    deriv (virialRadialProfile R) r = 2 * r := by
  rw [deriv_virialRadialProfile hR, virialAuxG_of_le_one ((div_le_one hR).2 hr), mul_one]

/-- For $R > 0$ and $r \le R$, the second derivative of `virialRadialProfile R` equals $2$. -/
theorem deriv_deriv_virialRadialProfile_of_le {R r : ℝ} (hR : 0 < R) (hr : r ≤ R) :
    deriv (deriv (virialRadialProfile R)) r = 2 := by
  have hrR : r / R ≤ 1 := (div_le_one hR).2 hr
  rw [deriv_deriv_virialRadialProfile hR, virialAuxG_of_le_one hrR, deriv_virialAuxG_of_le_one hrR]
  ring

/-- For $R > 0$ and $r \ge 0$, `deriv (virialRadialProfile R) r` is nonnegative. -/
theorem deriv_virialRadialProfile_nonneg {R r : ℝ} (hR : 0 < R) (hr : 0 ≤ r) :
    0 ≤ deriv (virialRadialProfile R) r := by
  rw [deriv_virialRadialProfile hR]
  exact mul_nonneg (by positivity) (virialAuxG_nonneg (r / R))

/-- For $R > 0$ and $r \ge 0$, `deriv (virialRadialProfile R) r ≤ 2 * r`. -/
theorem deriv_virialRadialProfile_le {R r : ℝ} (hR : 0 < R) (hr : 0 ≤ r) :
    deriv (virialRadialProfile R) r ≤ 2 * r := by
  rw [deriv_virialRadialProfile hR]
  exact mul_le_of_le_one_right (by positivity) (virialAuxG_le_one (r / R))

/-- For $R > 0$ and $r \ge 0$, `deriv (deriv (virialRadialProfile R)) r ≤ 2`. -/
theorem deriv_deriv_virialRadialProfile_le {R r : ℝ} (hR : 0 < R) (hr : 0 ≤ r) :
    deriv (deriv (virialRadialProfile R)) r ≤ 2 := by
  rw [deriv_deriv_virialRadialProfile hR]
  have h1 : 2 * virialAuxG (r / R) ≤ 2 := by linarith [virialAuxG_le_one (r / R)]
  have h2 : 2 * (r / R) * deriv virialAuxG (r / R) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (deriv_virialAuxG_nonpos (r / R))
  linarith

/-- Exact radial concavity identity
$\phi_R'(r) - r \phi_R''(r) = -\frac{2 r^2}{R} g'(r / R)$ for $R > 0$. -/
theorem deriv_virialRadialProfile_sub_mul_deriv_deriv {R : ℝ} (hR : 0 < R) (r : ℝ) :
    deriv (virialRadialProfile R) r - r * deriv (deriv (virialRadialProfile R)) r =
      -(2 * r ^ 2 / R) * deriv virialAuxG (r / R) := by
  rw [deriv_virialRadialProfile hR, deriv_deriv_virialRadialProfile hR]
  ring

/-- Nonnegativity $\phi_R'(r) - r \phi_R''(r) \ge 0$ for every $R > 0$ and $r \in \mathbb{R}$. -/
theorem deriv_virialRadialProfile_sub_mul_deriv_deriv_nonneg {R : ℝ} (hR : 0 < R) (r : ℝ) :
    0 ≤ deriv (virialRadialProfile R) r - r * deriv (deriv (virialRadialProfile R)) r := by
  rw [deriv_virialRadialProfile_sub_mul_deriv_deriv hR]
  exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.2 (by positivity))
    (deriv_virialAuxG_nonpos (r / R))

/-- For $R > 0$ and $2 R \le r$, `deriv (virialRadialProfile R) r = 0`. -/
theorem deriv_virialRadialProfile_of_two_mul_le {R r : ℝ} (hR : 0 < R) (hr : 2 * R ≤ r) :
    deriv (virialRadialProfile R) r = 0 := by
  rw [deriv_virialRadialProfile hR, virialAuxG_of_two_le ((le_div_iff₀ hR).2 hr), mul_zero]

/-- For $R > 0$ and $2 R \le r$, `virialRadialProfile R r = R ^ 2 * virialProfile 2`. -/
theorem virialRadialProfile_of_two_mul_le {R r : ℝ} (hR : 0 < R) (hr : 2 * R ≤ r) :
    virialRadialProfile R r = R ^ 2 * virialProfile 2 := by
  rw [virialRadialProfile, virialProfile_of_two_le ((le_div_iff₀ hR).2 hr)]

/-! ### Euclidean Smooth Radial Virial Cutoff -/

/-- Smooth radial virial cutoff $\phi_R(x) = R^2 \phi(\|x\| / R)$ on
`EuclideanSpace ℝ (Fin N)`. -/
def virialCutoff (N : ℕ) (R : ℝ) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  virialRadialProfile R ‖x‖

/-- Definitional expansion of `virialCutoff`. -/
theorem virialCutoff_def (N : ℕ) (R : ℝ) :
    virialCutoff N R = fun x ↦ virialRadialProfile R ‖x‖ := rfl

@[simp, grind =]
theorem virialCutoff_apply (N : ℕ) (R : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    virialCutoff N R x = virialRadialProfile R ‖x‖ := rfl

/-- Evaluation of `virialCutoff` at the origin for $R > 0$. -/
theorem virialCutoff_zero_apply {N : ℕ} {R : ℝ} (hR : 0 < R) :
    virialCutoff N R 0 = 0 := by
  rw [virialCutoff_apply, norm_zero, virialRadialProfile_of_le hR hR.le, sq, mul_zero]

/-- Orthogonal invariance of `virialCutoff` under any linear isometry equivalence of
`EuclideanSpace ℝ (Fin N)`. -/
theorem virialCutoff_comp_linearIsometryEquiv (N : ℕ) (R : ℝ)
    (l : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N)) :
    virialCutoff N R ∘ l = virialCutoff N R := by
  funext x; simp

/-- Pointwise orthogonal invariance of `virialCutoff`. -/
theorem virialCutoff_linearIsometryEquiv_apply (N : ℕ) (R : ℝ)
    (l : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin N)) :
    virialCutoff N R (l x) = virialCutoff N R x :=
  congrFun (virialCutoff_comp_linearIsometryEquiv N R l) x

/-- On the closed ball $\|x\| \le R$ ($R > 0$), `virialCutoff N R x = ‖x‖ ^ 2`. -/
theorem virialCutoff_of_norm_le {N : ℕ} {R : ℝ} (hR : 0 < R)
    {x : EuclideanSpace ℝ (Fin N)} (hx : ‖x‖ ≤ R) :
    virialCutoff N R x = ‖x‖ ^ 2 :=
  virialRadialProfile_of_le hR hx

/-- Outside the open ball of radius $2R$ ($2R \le \|x\|$, $R > 0$), `virialCutoff N R` is constant
and equal to $R^2 \phi(2)$. -/
theorem virialCutoff_of_two_mul_le_norm {N : ℕ} {R : ℝ} (hR : 0 < R)
    {x : EuclideanSpace ℝ (Fin N)} (hx : 2 * R ≤ ‖x‖) :
    virialCutoff N R x = R ^ 2 * virialProfile 2 :=
  virialRadialProfile_of_two_mul_le hR hx

private theorem eventuallyEq_virialCutoff_norm_sq {N : ℕ} {R : ℝ} (hR : 0 < R)
    {x : EuclideanSpace ℝ (Fin N)} (hx : ‖x‖ < R) :
    virialCutoff N R =ᶠ[𝓝 x] fun y ↦ ‖y‖ ^ 2 := by
  filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx] with y hy
  exact virialCutoff_of_norm_le hR hy.le

private theorem eventuallyEq_virialCutoff_const {N : ℕ} {R : ℝ} (hR : 0 < R)
    {x : EuclideanSpace ℝ (Fin N)} (hx : 2 * R < ‖x‖) :
    virialCutoff N R =ᶠ[𝓝 x] fun _ ↦ R ^ 2 * virialProfile 2 := by
  filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
  exact virialCutoff_of_two_mul_le_norm hR hy.le

/-- Global $C^\infty$ smoothness of `virialCutoff N R` on all of `EuclideanSpace ℝ (Fin N)`
(including the origin) for $R > 0$. -/
theorem contDiff_virialCutoff {N : ℕ} {R : ℝ} (hR : 0 < R) :
    ContDiff ℝ (⊤ : ℕ∞) (virialCutoff N R) := by
  refine contDiff_iff_contDiffAt.2 fun x ↦ ?_
  by_cases hx : x = 0
  · subst hx
    exact (contDiff_norm_sq ℝ).contDiffAt.congr_of_eventuallyEq
      (eventuallyEq_virialCutoff_norm_sq hR (by simpa using hR))
  · exact (contDiff_virialRadialProfile R).contDiffAt.comp x (contDiffAt_norm ℝ hx)

private theorem hasFDerivAt_euclidean_norm {N : ℕ} {x : EuclideanSpace ℝ (Fin N)} (hx : x ≠ 0) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin N) ↦ ‖y‖) (innerSL ℝ (‖x‖⁻¹ • x)) x := by
  have hpos : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hd := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt (pow_ne_zero 2 hpos.ne')
  have hfun : (fun y : EuclideanSpace ℝ (Fin N) ↦ √(‖y‖ ^ 2)) = fun y ↦ ‖y‖ :=
    funext fun y ↦ Real.sqrt_sq (norm_nonneg y)
  rw [hfun, Real.sqrt_sq hpos.le] at hd
  refine hd.congr_fderiv ?_
  ext v
  simp only [smul_apply, innerSL_apply_apply, real_inner_smul_left, smul_eq_mul, nsmul_eq_mul,
    Nat.cast_ofNat]
  field_simp [hpos.ne']

private theorem hasGradientAt_euclidean_norm {N : ℕ} {x : EuclideanSpace ℝ (Fin N)} (hx : x ≠ 0) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin N) ↦ ‖y‖) (‖x‖⁻¹ • x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  exact (hasFDerivAt_euclidean_norm hx).congr_fderiv (by ext v; simp)

/-- Pointwise gradient derivative of `virialCutoff N R` on all of `EuclideanSpace ℝ (Fin N)`
(including $x = 0$) for $R > 0$. -/
theorem hasGradientAt_virialCutoff {N : ℕ} {R : ℝ} (hR : 0 < R)
    (x : EuclideanSpace ℝ (Fin N)) :
    HasGradientAt (virialCutoff N R) ((2 * virialAuxG (‖x‖ / R)) • x) x := by
  by_cases hx : x = 0
  · subst hx
    have h0 : HasGradientAt (fun y : EuclideanSpace ℝ (Fin N) ↦ ‖y‖ ^ 2) 0 0 := by
      simpa using TauCeti.hasGradientAt_norm_sq_sub (0 : EuclideanSpace ℝ (Fin N)) 0
    simpa using h0.congr_of_eventuallyEq
      (eventuallyEq_virialCutoff_norm_sq hR (by simpa using hR))
  · have hpos : 0 < ‖x‖ := norm_pos_iff.2 hx
    have hg := (hasDerivAt_virialRadialProfile hR ‖x‖).comp_hasGradientAt
      (hasGradientAt_euclidean_norm hx)
    have heq : (2 * ‖x‖ * virialAuxG (‖x‖ / R)) • (‖x‖⁻¹ • x) =
        (2 * virialAuxG (‖x‖ / R)) • x := by
      rw [smul_smul]; congr 1; field_simp [hpos.ne']
    rwa [heq] at hg

/-- Exact gradient formula $\nabla \phi_R(x) = 2 g(\|x\| / R)\,x$ for every $R > 0$ and every
$x \in \mathbb{R}^N$. -/
theorem gradient_virialCutoff {N : ℕ} {R : ℝ} (hR : 0 < R) (x : EuclideanSpace ℝ (Fin N)) :
    ∇ (virialCutoff N R) x = (2 * virialAuxG (‖x‖ / R)) • x :=
  (hasGradientAt_virialCutoff hR x).gradient

/-- Exact Fréchet derivative formula $D\phi_R(x) = 2 g(\|x\| / R)\,\langle x, \cdot\rangle$ for
every $R > 0$ and $x \in \mathbb{R}^N$. -/
theorem fderiv_virialCutoff {N : ℕ} {R : ℝ} (hR : 0 < R) (x : EuclideanSpace ℝ (Fin N)) :
    fderiv ℝ (virialCutoff N R) x = (2 * virialAuxG (‖x‖ / R)) • innerSL ℝ x := by
  rw [(hasGradientAt_virialCutoff hR x).hasFDerivAt.fderiv]
  ext v; simp

@[simp]
theorem gradient_virialCutoff_zero {N : ℕ} {R : ℝ} (hR : 0 < R) :
    ∇ (virialCutoff N R) 0 = 0 := by
  simp [gradient_virialCutoff hR]

/-- The gradient $\nabla \phi_R$ vanishes identically for $\|x\| \ge 2R$ ($R > 0$). -/
theorem gradient_virialCutoff_of_two_mul_le_norm {N : ℕ} {R : ℝ} (hR : 0 < R)
    {x : EuclideanSpace ℝ (Fin N)} (hx : 2 * R ≤ ‖x‖) :
    ∇ (virialCutoff N R) x = 0 := by
  rw [gradient_virialCutoff hR, virialAuxG_of_two_le ((le_div_iff₀ hR).2 hx), mul_zero, zero_smul]

/-- For $R > 0$, the gradient $\nabla \phi_R$ has compact support contained in the closed ball of
radius $2R$. -/
theorem hasCompactSupport_gradient_virialCutoff {N : ℕ} {R : ℝ} (hR : 0 < R) :
    HasCompactSupport (∇ (virialCutoff N R)) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (2 * R))
    fun x hx ↦ ?_
  rw [mem_closedBall_zero_iff]
  by_contra! hlt
  exact hx (gradient_virialCutoff_of_two_mul_le_norm hR hlt.le)

/-- Pointwise radial inner-product identity
$\langle \nabla \phi_R(x), x\rangle = \|x\| \phi_R'(\|x\|)$ for all $R > 0$ and
$x \in \mathbb{R}^N$. -/
theorem inner_gradient_virialCutoff_self {N : ℕ} {R : ℝ} (hR : 0 < R)
    (x : EuclideanSpace ℝ (Fin N)) :
    ⟪∇ (virialCutoff N R) x, x⟫_ℝ = ‖x‖ * deriv (virialRadialProfile R) ‖x‖ := by
  rw [gradient_virialCutoff hR, deriv_virialRadialProfile hR, real_inner_smul_left,
    real_inner_self_eq_norm_sq]
  ring

/-! ### Second Derivative, Radial Laplacian, and Scaling Laws -/

/-- Exact bilinear second Fréchet derivative of `virialCutoff N R` away from the origin ($R > 0$,
$x \ne 0$). -/
theorem fderiv_fderiv_virialCutoff_apply {N : ℕ} {R : ℝ} (hR : 0 < R)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ≠ 0) (v w : EuclideanSpace ℝ (Fin N)) :
    fderiv ℝ (fderiv ℝ (virialCutoff N R)) x v w =
      2 * virialAuxG (‖x‖ / R) * ⟪v, w⟫_ℝ +
        (2 / (R * ‖x‖)) * deriv virialAuxG (‖x‖ / R) * ⟪x, v⟫_ℝ * ⟪x, w⟫_ℝ := by
  have hpos : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hg' : HasDerivAt virialAuxG (deriv virialAuxG (‖x‖ / R)) (‖x‖ / R) :=
    (contDiff_virialAuxG.differentiable (by simp) (‖x‖ / R)).hasDerivAt
  have hdr := (hg'.comp ‖x‖ ((hasDerivAt_id' (x := ‖x‖)).div_const R)).const_mul 2
  have hc := hdr.comp_hasFDerivAt x (hasFDerivAt_euclidean_norm hx)
  change HasFDerivAt (fun y : EuclideanSpace ℝ (Fin N) ↦ 2 * virialAuxG (‖y‖ / R))
    ((2 * (deriv virialAuxG (‖x‖ / R) * (1 / R))) • innerSL ℝ (‖x‖⁻¹ • x)) x at hc
  have hL := (innerSL ℝ (E := EuclideanSpace ℝ (Fin N))).hasFDerivAt (x := x)
  change HasFDerivAt (fun y : EuclideanSpace ℝ (Fin N) ↦ innerSL ℝ y)
    (innerSL ℝ (E := EuclideanSpace ℝ (Fin N))) x at hL
  rw [funext (fderiv_virialCutoff hR), fderiv_fun_smul hc.differentiableAt hL.differentiableAt,
    hc.fderiv, hL.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, coe_innerSL_apply,
    real_inner_smul_left, smul_eq_mul]
  rw [innerSL_apply_apply]
  field_simp [hR.ne', hpos.ne']

/-- Coordinate second-derivative formula for `virialCutoff N R` at $x \ne 0$ ($R > 0$). -/
theorem fderiv_fderiv_virialCutoff_single {N : ℕ} {R : ℝ} (hR : 0 < R)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ≠ 0) (j k : Fin N) :
    fderiv ℝ (fderiv ℝ (virialCutoff N R)) x (EuclideanSpace.single j 1)
        (EuclideanSpace.single k 1) =
      2 * virialAuxG (‖x‖ / R) * (if j = k then 1 else 0) +
        (2 / (R * ‖x‖)) * deriv virialAuxG (‖x‖ / R) * x j * x k := by
  rw [fderiv_fderiv_virialCutoff_apply hR hx]
  have hjk : ⟪EuclideanSpace.single j (1 : ℝ), EuclideanSpace.single k (1 : ℝ)⟫_ℝ =
      if j = k then 1 else 0 := by simp [PiLp.inner_apply]
  have hxj : ⟪x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ = x j := by simp [PiLp.inner_apply]
  have hxk : ⟪x, EuclideanSpace.single k (1 : ℝ)⟫_ℝ = x k := by simp [PiLp.inner_apply]
  rw [hjk, hxj, hxk]

/-- Radial Laplacian formula
$\Delta \phi_R(x) = \phi_R''(\|x\|) + \frac{N - 1}{\|x\|} \phi_R'(\|x\|)$ for $R > 0$ and
$x \ne 0$. -/
theorem laplacian_virialCutoff_of_ne_zero {N : ℕ} {R : ℝ} (hR : 0 < R)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ≠ 0) :
    Δ (virialCutoff N R) x =
      deriv (deriv (virialRadialProfile R)) ‖x‖ +
        (((N : ℝ) - 1) / ‖x‖) * deriv (virialRadialProfile R) ‖x‖ := by
  have hpos : 0 < ‖x‖ := norm_pos_iff.2 hx
  set b := EuclideanSpace.basisFun (Fin N) ℝ
  rw [congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis (virialCutoff N R) b) x]
  have hterm : ∀ j : Fin N,
      iteratedFDeriv ℝ 2 (virialCutoff N R) x ![b j, b j] =
        2 * virialAuxG (‖x‖ / R) +
          (2 / (R * ‖x‖)) * deriv virialAuxG (‖x‖ / R) * (x j) ^ 2 := fun j ↦ by
    rw [iteratedFDeriv_two_apply]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, b,
      EuclideanSpace.basisFun_apply]
    rw [fderiv_fderiv_virialCutoff_single hR hx j j]
    simp only [↓reduceIte, mul_one]; ring
  have hnorm : ∑ j : Fin N, (x j) ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun j _ ↦ by simp
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum, hnorm]
  rw [deriv_deriv_virialRadialProfile hR, deriv_virialRadialProfile hR]
  field_simp [hR.ne', hpos.ne']; ring

/-- On the open ball $\|x\| < R$ ($R > 0$), $\Delta \phi_R(x) = 2N$. -/
theorem laplacian_virialCutoff_of_norm_lt {N : ℕ} {R : ℝ} (hR : 0 < R)
    {x : EuclideanSpace ℝ (Fin N)} (hx : ‖x‖ < R) :
    Δ (virialCutoff N R) x = 2 * (N : ℝ) := by
  rw [(laplacian_congr_nhds (eventuallyEq_virialCutoff_norm_sq hR hx)).eq_of_nhds,
    TauCeti.laplacian_norm_sq, finrank_euclideanSpace, Fintype.card_fin]

/-- Outside the closed ball of radius $2R$ ($2R < \|x\|$, $R > 0$), $\Delta \phi_R(x) = 0$. -/
theorem laplacian_virialCutoff_of_two_mul_lt_norm {N : ℕ} {R : ℝ} (hR : 0 < R)
    {x : EuclideanSpace ℝ (Fin N)} (hx : 2 * R < ‖x‖) :
    Δ (virialCutoff N R) x = 0 := by
  rw [(laplacian_congr_nhds (eventuallyEq_virialCutoff_const hR hx)).eq_of_nhds, laplacian_const,
    Pi.zero_apply]

/-- Quadratic dilation scaling law $\phi_R(x) = R^2 \phi_1(R^{-1} x)$ for $R > 0$. -/
theorem virialCutoff_scaling {N : ℕ} {R : ℝ} (hR : 0 < R)
    (x : EuclideanSpace ℝ (Fin N)) :
    virialCutoff N R x = R ^ 2 * virialCutoff N 1 (R⁻¹ • x) := by
  simp only [virialCutoff_apply, virialRadialProfile, one_pow, one_mul, norm_smul,
    Real.norm_eq_abs, abs_inv, abs_of_pos hR, div_eq_inv_mul, inv_one]

/-! ### Support Inclusions and Uniform Derivative & Polyharmonic Bounds -/

/-- All positive-order iterated Fréchet derivatives of `virialCutoff N R` vanish for
$\|x\| > 2R$ ($R > 0$, $1 \le j$). -/
theorem iteratedFDeriv_virialCutoff_eq_zero_of_two_mul_lt {N j : ℕ} {R : ℝ} (hR : 0 < R)
    (hj : 1 ≤ j) {x : EuclideanSpace ℝ (Fin N)} (hx : 2 * R < ‖x‖) :
    iteratedFDeriv ℝ j (virialCutoff N R) x = 0 := by
  rw [((eventuallyEq_virialCutoff_const hR hx).iteratedFDeriv ℝ j).eq_of_nhds,
    iteratedFDeriv_const_of_ne (by omega), Pi.zero_apply]

/-- For $R > 0$ and $1 \le j$, `support (iteratedFDeriv ℝ j (virialCutoff N R))` lies in
$\{x \mid \|x\| \le 2R\}$. -/
theorem support_iteratedFDeriv_virialCutoff_subset_closedBall {N j : ℕ} {R : ℝ} (hR : 0 < R)
    (hj : 1 ≤ j) :
    Function.support (iteratedFDeriv ℝ j (virialCutoff N R)) ⊆ {x | ‖x‖ ≤ 2 * R} := by
  intro x hx
  rw [Set.mem_ofPred_eq]
  by_contra! hlt
  exact hx (iteratedFDeriv_virialCutoff_eq_zero_of_two_mul_lt hR hj hlt)

/-- For $R > 0$ and $1 \le j$, `tsupport (iteratedFDeriv ℝ j (virialCutoff N R))` lies in
$\{x \mid \|x\| \le 2R\}$. -/
theorem tsupport_iteratedFDeriv_virialCutoff_subset_closedBall {N j : ℕ} {R : ℝ} (hR : 0 < R)
    (hj : 1 ≤ j) :
    tsupport (iteratedFDeriv ℝ j (virialCutoff N R)) ⊆ {x | ‖x‖ ≤ 2 * R} :=
  closure_minimal (support_iteratedFDeriv_virialCutoff_subset_closedBall hR hj)
    (isClosed_le continuous_norm continuous_const)

/-- All iterated Fréchet derivatives of `virialCutoff N R` of order $j \ge 3$ vanish on the open
ball $\|x\| < R$ ($R > 0$). -/
theorem iteratedFDeriv_virialCutoff_eq_zero_of_norm_lt {N j : ℕ} {R : ℝ} (hR : 0 < R)
    (hj : 3 ≤ j) {x : EuclideanSpace ℝ (Fin N)} (hx : ‖x‖ < R) :
    iteratedFDeriv ℝ j (virialCutoff N R) x = 0 := by
  rw [((eventuallyEq_virialCutoff_norm_sq hR hx).iteratedFDeriv ℝ j).eq_of_nhds]
  obtain ⟨k, rfl⟩ : ∃ k, j = 3 + k := Nat.exists_eq_add_of_le hj
  have hf2 : fderiv ℝ (fderiv ℝ fun y : EuclideanSpace ℝ (Fin N) ↦ ‖y‖ ^ 2) = fun _ ↦
      (2 • innerSL ℝ : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ) := by
    funext y; rw [fderiv_norm_sq]
    exact (2 • innerSL ℝ :
      EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).fderiv
  rw [show 3 + k = ((k + 1) + 1) + 1 by omega, iteratedFDeriv_succ_eq_comp_right, comp_apply,
    iteratedFDeriv_succ_eq_comp_right, comp_apply, hf2,
    iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k), Pi.zero_apply, map_zero, map_zero]

/-- For $R > 0$ and $3 \le j$, `support (iteratedFDeriv ℝ j (virialCutoff N R))` lies in the
dyadic annulus $\{x \mid R \le \|x\| \le 2R\}$. -/
theorem support_iteratedFDeriv_virialCutoff_subset_annulus {N j : ℕ} {R : ℝ} (hR : 0 < R)
    (hj : 3 ≤ j) :
    Function.support (iteratedFDeriv ℝ j (virialCutoff N R)) ⊆
      {x | R ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * R} := by
  intro x hx
  refine ⟨?_, support_iteratedFDeriv_virialCutoff_subset_closedBall hR (by omega) hx⟩
  by_contra! hlt
  exact hx (iteratedFDeriv_virialCutoff_eq_zero_of_norm_lt hR hj hlt)

/-- For $R > 0$ and $3 \le j$, `tsupport (iteratedFDeriv ℝ j (virialCutoff N R))` lies in the
dyadic annulus $\{x \mid R \le \|x\| \le 2R\}$. -/
theorem tsupport_iteratedFDeriv_virialCutoff_subset_annulus {N j : ℕ} {R : ℝ} (hR : 0 < R)
    (hj : 3 ≤ j) :
    tsupport (iteratedFDeriv ℝ j (virialCutoff N R)) ⊆
      {x | R ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * R} :=
  closure_minimal (support_iteratedFDeriv_virialCutoff_subset_annulus hR hj)
    ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const))

private theorem exists_norm_le_of_eq_zero_of_two_lt {N : ℕ} {F : Type*} [NormedAddCommGroup F]
    {f : EuclideanSpace ℝ (Fin N) → F} (hf : Continuous f) (h0 : ∀ y, 2 < ‖y‖ → f y = 0) :
    ∃ C ≥ (0 : ℝ), ∀ y, ‖f y‖ ≤ C := by
  have hcs : HasCompactSupport f := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 2) fun y hy ↦ ?_
    rw [mem_closedBall_zero_iff]
    by_contra! hlt
    exact hy (h0 y hlt)
  obtain ⟨M, hM⟩ := hf.bounded_above_of_compact_support hcs
  exact ⟨max M 0, le_max_right M 0, fun y ↦ (hM y).trans (le_max_left M 0)⟩

private theorem exists_norm_iteratedFDeriv_virialCutoff_one_le (N j : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ y : EuclideanSpace ℝ (Fin N),
      ‖iteratedFDeriv ℝ j (virialCutoff N 1) y‖ ≤ C := by
  rcases eq_or_ne j 0 with rfl | hj0
  · have hcont : Continuous fun y : EuclideanSpace ℝ (Fin N) ↦
        ‖iteratedFDeriv ℝ 0 (virialCutoff N 1) y‖ :=
      ((contDiff_virialCutoff zero_lt_one).continuous_iteratedFDeriv (by simp)).norm
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N)) 2).bddAbove_image
      hcont.continuousOn
    refine ⟨max (max M 0) |virialProfile 2|, by positivity, fun y ↦ ?_⟩
    by_cases hy : ‖y‖ ≤ 2
    · exact (hM ⟨y, mem_closedBall_zero_iff.2 hy, rfl⟩).trans
        ((le_max_left M 0).trans (le_max_left _ _))
    · push Not at hy
      rw [norm_iteratedFDeriv_zero, virialCutoff_of_two_mul_le_norm zero_lt_one (by linarith),
        one_pow, one_mul, Real.norm_eq_abs]
      exact le_max_right _ _
  · exact exists_norm_le_of_eq_zero_of_two_lt
      (f := iteratedFDeriv ℝ j (virialCutoff N 1))
      ((contDiff_virialCutoff zero_lt_one).continuous_iteratedFDeriv (by simp))
      fun y hy ↦ iteratedFDeriv_virialCutoff_eq_zero_of_two_mul_lt zero_lt_one
        (Nat.one_le_iff_ne_zero.2 hj0) (by linarith)

/-- Uniform scaling bound $\|D^j \phi_R(x)\| \le C_j R^{2 - j}$ for every order $j \in \mathbb{N}$,
with $C_j \ge 0$ depending only on $(N, j)$ and independent of $R > 0$ and $x \in \mathbb{R}^N$. -/
theorem exists_norm_iteratedFDeriv_virialCutoff_le (N j : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {R : ℝ}, 0 < R → ∀ x : EuclideanSpace ℝ (Fin N),
      ‖iteratedFDeriv ℝ j (virialCutoff N R) x‖ ≤ C * R ^ (2 - (j : ℤ)) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_iteratedFDeriv_virialCutoff_one_le N j
  refine ⟨C, hC0, fun {R} hR x ↦ ?_⟩
  have hfun : virialCutoff N R = fun z ↦ (R ^ 2 : ℝ) • virialCutoff N 1 (R⁻¹ • z) :=
    funext (virialCutoff_scaling hR)
  have hsmul :
      ContDiffAt ℝ j (fun z : EuclideanSpace ℝ (Fin N) ↦ virialCutoff N 1 (R⁻¹ • z)) x :=
    (((contDiff_virialCutoff zero_lt_one).comp
      (contDiff_id.const_smul R⁻¹)).of_le (by simp)).contDiffAt
  have hder : iteratedFDeriv ℝ j (virialCutoff N R) x =
      (R ^ 2 : ℝ) • ((R⁻¹) ^ j • iteratedFDeriv ℝ j (virialCutoff N 1) (R⁻¹ • x)) := by
    rw [hfun, iteratedFDeriv_const_smul_apply' hsmul,
      congrFun (iteratedFDeriv_comp_const_smul R⁻¹
        ((contDiff_virialCutoff zero_lt_one).of_le (by simp))) x]
  have hzpow : R ^ 2 * (R⁻¹) ^ j = R ^ (2 - (j : ℤ)) := by
    rw [inv_pow, sub_eq_add_neg, zpow_add₀ hR.ne', show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl,
      zpow_natCast, zpow_neg, zpow_natCast]
  rw [hder, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_pow,
    abs_inv, abs_of_pos hR, ← mul_assoc, hzpow, mul_comm (R ^ (2 - (j : ℤ)))]
  exact mul_le_mul_of_nonneg_right (hC (R⁻¹ • x)) (zpow_nonneg hR.le _)

private theorem laplacian_virialCutoff_scaling {N : ℕ} {R : ℝ} (hR : 0 < R) :
    Δ (virialCutoff N R) = fun x ↦ Δ (virialCutoff N 1) (R⁻¹ • x) := by
  have hfun : virialCutoff N R = (R ^ 2 : ℝ) • fun x ↦ virialCutoff N 1 (R⁻¹ • x) :=
    funext (virialCutoff_scaling hR)
  have hcd : ∀ x : EuclideanSpace ℝ (Fin N),
      ContDiffAt ℝ 2 (fun z ↦ virialCutoff N 1 (R⁻¹ • z)) x := fun x ↦
    (((contDiff_virialCutoff zero_lt_one).comp
      (contDiff_id.const_smul R⁻¹)).of_le (by simp)).contDiffAt
  funext x
  rw [hfun, laplacian_smul (R ^ 2) (hcd x),
    congrFun (TauCeti.laplacian_comp_smul_right R⁻¹ (virialCutoff N 1)) x, smul_smul, inv_pow,
    mul_inv_cancel₀ (pow_ne_zero 2 hR.ne'), one_smul]

private theorem inv_pow_eq_zpow_neg {R : ℝ} (k : ℕ) : (R⁻¹) ^ k = R ^ (-(k : ℤ)) := by
  rw [inv_pow, zpow_neg, zpow_natCast]

/-- The biharmonic cutoff term $\Delta^2 \phi_R(x)$ vanishes outside the annulus
$R \le \|x\| \le 2R$. -/
theorem laplacian_laplacian_virialCutoff_eq_zero_of_notMem_annulus {N : ℕ} {R : ℝ} (hR : 0 < R)
    {x : EuclideanSpace ℝ (Fin N)} (hx : ‖x‖ < R ∨ 2 * R < ‖x‖) :
    Δ (Δ (virialCutoff N R)) x = 0 := by
  rcases hx with hx | hx
  · have hev : Δ (virialCutoff N R) =ᶠ[𝓝 x] fun _ ↦ 2 * (N : ℝ) := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx] with y hy
      exact laplacian_virialCutoff_of_norm_lt hR hy
    rw [(laplacian_congr_nhds hev).eq_of_nhds, laplacian_const, Pi.zero_apply]
  · have hev : Δ (virialCutoff N R) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
      exact laplacian_virialCutoff_of_two_mul_lt_norm hR hy
    rw [(laplacian_congr_nhds hev).eq_of_nhds, laplacian_const, Pi.zero_apply]

/-- Uniform $O(R^{-2})$ bound on $|\Delta^2 \phi_R(x)|$, with constant $C \ge 0$ depending only on
$N$. -/
theorem exists_abs_laplacian_laplacian_virialCutoff_le (N : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {R : ℝ}, 0 < R → ∀ x : EuclideanSpace ℝ (Fin N),
      |Δ (Δ (virialCutoff N R)) x| ≤ C * R ^ (-2 : ℤ) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_le_of_eq_zero_of_two_lt
    ((((contDiff_virialCutoff (N := N) zero_lt_one).laplacian (m := (⊤ : ℕ∞))
      (by simp)).laplacian (m := 0) (by simp)).continuous)
    fun y hy ↦ laplacian_laplacian_virialCutoff_eq_zero_of_notMem_annulus zero_lt_one
      (Or.inr (by linarith))
  refine ⟨C, hC0, fun {R} hR x ↦ ?_⟩
  rw [laplacian_virialCutoff_scaling hR,
    congrFun (TauCeti.laplacian_comp_smul_right R⁻¹ (Δ (virialCutoff N 1))) x, smul_eq_mul,
    inv_pow_eq_zpow_neg 2, abs_mul, abs_of_nonneg (zpow_nonneg hR.le _), mul_comm]
  exact mul_le_mul_of_nonneg_right (Real.norm_eq_abs _ ▸ hC (R⁻¹ • x)) (zpow_nonneg hR.le _)

/-- The second partial derivatives $\partial_{jk} \Delta \phi_R(x)$ vanish outside the annulus
$R \le \|x\| \le 2R$. -/
theorem fderiv_fderiv_laplacian_virialCutoff_eq_zero_of_notMem_annulus {N : ℕ} {R : ℝ}
    (hR : 0 < R) {x : EuclideanSpace ℝ (Fin N)} (hx : ‖x‖ < R ∨ 2 * R < ‖x‖) :
    fderiv ℝ (fderiv ℝ (Δ (virialCutoff N R))) x = 0 := by
  rcases hx with hx | hx
  · have hev : Δ (virialCutoff N R) =ᶠ[𝓝 x] fun _ ↦ 2 * (N : ℝ) := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx] with y hy
      exact laplacian_virialCutoff_of_norm_lt hR hy
    rw [(hev.fderiv.fderiv).eq_of_nhds]; simp
  · have hev : Δ (virialCutoff N R) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
      exact laplacian_virialCutoff_of_two_mul_lt_norm hR hy
    rw [(hev.fderiv.fderiv).eq_of_nhds]; simp

/-- Uniform $O(R^{-2})$ bound on $|\partial_{jk} \Delta \phi_R(x)|$, with constant $C \ge 0$
depending only on $N$. -/
theorem exists_abs_fderiv_fderiv_laplacian_virialCutoff_single_le (N : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {R : ℝ}, 0 < R → ∀ (x : EuclideanSpace ℝ (Fin N)) (j k : Fin N),
      |fderiv ℝ (fderiv ℝ (Δ (virialCutoff N R))) x (EuclideanSpace.single j 1)
        (EuclideanSpace.single k 1)| ≤ C * R ^ (-2 : ℤ) := by
  set g := Δ (virialCutoff N (1 : ℝ))
  have hg : ContDiff ℝ (⊤ : ℕ∞) g :=
    (contDiff_virialCutoff zero_lt_one).laplacian (m := (⊤ : ℕ∞)) (by simp)
  obtain ⟨C, hC0, hC⟩ := exists_norm_le_of_eq_zero_of_two_lt
    (f := iteratedFDeriv ℝ 2 g)
    (hg.continuous_iteratedFDeriv (by simp)) fun y hy ↦ by
      ext m
      rw [iteratedFDeriv_two_apply,
        fderiv_fderiv_laplacian_virialCutoff_eq_zero_of_notMem_annulus zero_lt_one
          (Or.inr (by linarith))]
      simp
  refine ⟨C, hC0, fun {R} hR x j k ↦ ?_⟩
  have h2 := iteratedFDeriv_two_apply (𝕜 := ℝ) (Δ (virialCutoff N R)) x
    ![EuclideanSpace.single j (1 : ℝ), EuclideanSpace.single k (1 : ℝ)]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one] at h2
  have hval : fderiv ℝ (fderiv ℝ (Δ (virialCutoff N R))) x (EuclideanSpace.single j 1)
      (EuclideanSpace.single k 1) =
        R ^ (-2 : ℤ) * iteratedFDeriv ℝ 2 g (R⁻¹ • x)
          ![EuclideanSpace.single j 1, EuclideanSpace.single k 1] := by
    rw [← h2, laplacian_virialCutoff_scaling hR,
      congrFun (iteratedFDeriv_comp_const_smul R⁻¹ (hg.of_le (by simp))) x,
      smul_apply, smul_eq_mul, inv_pow_eq_zpow_neg 2]
    rfl
  have hle : |iteratedFDeriv ℝ 2 g (R⁻¹ • x)
      ![EuclideanSpace.single j 1, EuclideanSpace.single k 1]| ≤ C := by
    have hop := (iteratedFDeriv ℝ 2 g (R⁻¹ • x)).le_opNorm
      ![EuclideanSpace.single j (1 : ℝ), EuclideanSpace.single k (1 : ℝ)]
    have hprod : ∏ i : Fin 2,
        ‖(![EuclideanSpace.single j (1 : ℝ), EuclideanSpace.single k (1 : ℝ)] :
          Fin 2 → EuclideanSpace ℝ (Fin N)) i‖ = 1 := by simp [Fin.prod_univ_two]
    rw [Real.norm_eq_abs, hprod, mul_one] at hop
    exact hop.trans (hC (R⁻¹ • x))
  rw [hval, abs_mul, abs_of_nonneg (zpow_nonneg hR.le _), mul_comm]
  exact mul_le_mul_of_nonneg_right hle (zpow_nonneg hR.le _)

/-- The triharmonic cutoff term $\Delta^3 \phi_R(x)$ vanishes outside the annulus
$R \le \|x\| \le 2R$. -/
theorem laplacian_laplacian_laplacian_virialCutoff_eq_zero_of_notMem_annulus {N : ℕ} {R : ℝ}
    (hR : 0 < R) {x : EuclideanSpace ℝ (Fin N)} (hx : ‖x‖ < R ∨ 2 * R < ‖x‖) :
    Δ (Δ (Δ (virialCutoff N R))) x = 0 := by
  rcases hx with hx | hx
  · have hev : Δ (Δ (virialCutoff N R)) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx] with y hy
      exact laplacian_laplacian_virialCutoff_eq_zero_of_notMem_annulus hR (Or.inl hy)
    rw [(laplacian_congr_nhds hev).eq_of_nhds, laplacian_const, Pi.zero_apply]
  · have hev : Δ (Δ (virialCutoff N R)) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
      exact laplacian_laplacian_virialCutoff_eq_zero_of_notMem_annulus hR (Or.inr hy)
    rw [(laplacian_congr_nhds hev).eq_of_nhds, laplacian_const, Pi.zero_apply]

/-- Uniform $O(R^{-4})$ bound on $|\Delta^3 \phi_R(x)|$, with constant $C \ge 0$ depending only on
$N$. -/
theorem exists_abs_laplacian_laplacian_laplacian_virialCutoff_le (N : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {R : ℝ}, 0 < R → ∀ x : EuclideanSpace ℝ (Fin N),
      |Δ (Δ (Δ (virialCutoff N R))) x| ≤ C * R ^ (-4 : ℤ) := by
  set h := Δ (Δ (virialCutoff N (1 : ℝ)))
  have hh : ContDiff ℝ (⊤ : ℕ∞) h :=
    ((contDiff_virialCutoff zero_lt_one).laplacian (m := (⊤ : ℕ∞)) (by simp)).laplacian
      (m := (⊤ : ℕ∞)) (by simp)
  obtain ⟨C, hC0, hC⟩ := exists_norm_le_of_eq_zero_of_two_lt
    (hh.laplacian (m := 0) (by simp)).continuous
    fun y hy ↦ laplacian_laplacian_laplacian_virialCutoff_eq_zero_of_notMem_annulus zero_lt_one
      (Or.inr (by linarith))
  refine ⟨C, hC0, fun {R} hR x ↦ ?_⟩
  have hsc : Δ (Δ (virialCutoff N R)) = ((R⁻¹) ^ 2 : ℝ) • fun z ↦ h (R⁻¹ • z) := by
    rw [laplacian_virialCutoff_scaling hR, TauCeti.laplacian_comp_smul_right]; rfl
  have hcd : ContDiffAt ℝ 2 (fun z : EuclideanSpace ℝ (Fin N) ↦ h (R⁻¹ • z)) x :=
    ((hh.comp (contDiff_id.const_smul R⁻¹)).of_le (by simp)).contDiffAt
  have hval : Δ (Δ (Δ (virialCutoff N R))) x = R ^ (-4 : ℤ) * Δ h (R⁻¹ • x) := by
    rw [hsc, laplacian_smul ((R⁻¹) ^ 2) hcd, congrFun (TauCeti.laplacian_comp_smul_right R⁻¹ h) x,
      smul_eq_mul, smul_eq_mul, ← mul_assoc, ← pow_add, show 2 + 2 = 4 from rfl,
      inv_pow_eq_zpow_neg 4]
    rfl
  rw [hval, abs_mul, abs_of_nonneg (zpow_nonneg hR.le _), mul_comm]
  exact mul_le_mul_of_nonneg_right (Real.norm_eq_abs _ ▸ hC (R⁻¹ • x)) (zpow_nonneg hR.le _)

/-! ### Non-Radial Complex Hessian Quadratic-Form Bound -/

private theorem mul_conj_re_eq_norm_sq (z : ℂ) : (z * starRingEnd ℂ z).re = ‖z‖ ^ 2 := by
  rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- Sharp non-radial complex Hessian quadratic-form bound: for every $R > 0$, every
$x \in \mathbb{R}^N$, and every complex matrix $H \in \mathbb{C}^{N \times N}$,
$\mathrm{Re}\sum_{i,j,k} (\partial_{jk}\phi_R(x)) H_{ik}\overline{H_{ij}} \le
2 \sum_{i,j} |H_{ij}|^2$. -/
theorem hessian_virialCutoff_quadratic_re_le {N : ℕ} {R : ℝ} (hR : 0 < R)
    (x : EuclideanSpace ℝ (Fin N)) (H : Fin N → Fin N → ℂ) :
    (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
      (fderiv ℝ (fderiv ℝ (virialCutoff N R)) x (EuclideanSpace.single j 1)
        (EuclideanSpace.single k 1) : ℂ) * H i k * starRingEnd ℂ (H i j)).re ≤
      2 * ∑ i : Fin N, ∑ j : Fin N, ‖H i j‖ ^ 2 := by
  by_cases hx : x = 0
  · subst hx
    have hf0 : fderiv ℝ (fderiv ℝ (virialCutoff N R)) 0 =
        (2 • innerSL ℝ : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ) := by
      rw [((eventuallyEq_virialCutoff_norm_sq hR (by simpa using hR)).fderiv.fderiv).eq_of_nhds,
        fderiv_norm_sq]
      exact (2 • innerSL ℝ :
        EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).fderiv
    have hentry : ∀ j k : Fin N,
        fderiv ℝ (fderiv ℝ (virialCutoff N R)) 0 (EuclideanSpace.single j 1)
          (EuclideanSpace.single k 1) = if j = k then 2 else 0 := fun j k ↦ by
      rw [hf0]
      simp only [FunLike.coe_smul, Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat]
      rw [innerSL_apply_apply]
      simp [PiLp.inner_apply]
    simp_rw [hentry]
    have hsum : (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
        ((if j = k then (2 : ℝ) else 0 : ℝ) : ℂ) * H i k * starRingEnd ℂ (H i j)).re =
          2 * ∑ i : Fin N, ∑ j : Fin N, ‖H i j‖ ^ 2 := by
      rw [Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hk : ∑ k : Fin N,
          ((if j = k then (2 : ℝ) else 0 : ℝ) : ℂ) * H i k * starRingEnd ℂ (H i j) =
            ((2 : ℝ) : ℂ) * (H i j * starRingEnd ℂ (H i j)) := by
        rw [Finset.sum_eq_single j]
        · simp [mul_assoc]
        · intro k _ hkj; simp [Ne.symm hkj]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      rw [hk, Complex.re_ofReal_mul, mul_conj_re_eq_norm_sq]
    exact hsum.le
  · have hpos : 0 < ‖x‖ := norm_pos_iff.2 hx
    set a : ℝ := 2 * virialAuxG (‖x‖ / R)
    set b : ℝ := (2 / (R * ‖x‖)) * deriv virialAuxG (‖x‖ / R)
    have ha : a ≤ 2 := by linarith [virialAuxG_le_one (‖x‖ / R)]
    have hb : b ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (deriv_virialAuxG_nonpos (‖x‖ / R))
    simp_rw [fderiv_fderiv_virialCutoff_single hR hx]
    rw [Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    let Z : ℂ := ∑ k : Fin N, (x k : ℂ) * H i k
    have hsplit : (∑ j : Fin N, ∑ k : Fin N,
        (((a * (if j = k then 1 else 0) + b * x j * x k : ℝ) : ℂ) * H i k *
          starRingEnd ℂ (H i j))).re =
        a * (∑ j : Fin N, ‖H i j‖ ^ 2) + b * ‖Z‖ ^ 2 := by
      have hterm : ∑ j : Fin N, ∑ k : Fin N,
          (((a * (if j = k then 1 else 0) + b * x j * x k : ℝ) : ℂ) * H i k *
            starRingEnd ℂ (H i j)) =
          (a : ℂ) * (∑ j : Fin N, H i j * starRingEnd ℂ (H i j)) +
            (b : ℂ) * (Z * starRingEnd ℂ Z) := by
        trans (∑ j : Fin N, ∑ k : Fin N,
            ((a * (if j = k then 1 else 0) : ℝ) : ℂ) * H i k * starRingEnd ℂ (H i j)) +
          (∑ j : Fin N, ∑ k : Fin N,
            ((b * x j * x k : ℝ) : ℂ) * H i k * starRingEnd ℂ (H i j))
        · rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          push_cast; ring
        · congr 1
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.sum_eq_single j]
            · simp [mul_assoc]
            · intro k _ hkj; simp [Ne.symm hkj]
            · intro hj; exact absurd (Finset.mem_univ j) hj
          · rw [mul_comm Z (starRingEnd ℂ Z)]
            simp only [Z, map_sum, map_mul, Complex.conj_ofReal, Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
            push_cast; ring
      rw [hterm, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.re_sum,
        mul_conj_re_eq_norm_sq]
      congr 2
      exact Finset.sum_congr rfl fun j _ ↦ mul_conj_re_eq_norm_sq (H i j)
    rw [hsplit]
    have hsum_nn : 0 ≤ ∑ j : Fin N, ‖H i j‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hbZ : b * ‖Z‖ ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hb (sq_nonneg _)
    nlinarith

/-! ### Obstruction to Piecewise-Quadratic $C^2$ Splicing at $r = 1$ -/

/-- No function $\chi : \mathbb{R} \to \mathbb{R}$ of class $C^2$ on $[0, \infty)$ can equal $2r$
on $[0, 1]$ and $2r - 2(r - 1)^2$ on $(1, 1 + 1 / \sqrt{2})$, because $\chi''$ jumps from $0$ on
$(0, 1)$ to $-4$ on $(1, 1 + 1 / \sqrt{2})$. -/
theorem not_exists_contDiffOn_two_piecewise_quadratic :
    ¬ ∃ χ : ℝ → ℝ, ContDiffOn ℝ 2 χ (Set.Ici 0) ∧
      (∀ r ∈ Set.Icc (0 : ℝ) 1, χ r = 2 * r) ∧
      (∀ r ∈ Set.Ioo (1 : ℝ) (1 + 1 / Real.sqrt 2), χ r = 2 * r - 2 * (r - 1) ^ 2) := by
  rintro ⟨χ, hχ, hleft, hright⟩
  have h1 : ContDiffAt ℝ 2 χ 1 := (hχ 1 zero_le_one).contDiffAt (Ici_mem_nhds zero_lt_one)
  have hcont : ContinuousAt (iteratedDeriv 2 χ) 1 := by
    have hfn : iteratedDeriv 2 χ = fun r ↦ iteratedFDeriv ℝ 2 χ r ![1, 1] := funext fun r ↦ by
      rw [iteratedDeriv_eq_iteratedFDeriv]; congr 1; ext i; fin_cases i <;> rfl
    rw [hfn]
    exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ ℝ) ℝ
      ![1, 1]).continuous.continuousAt.comp (h1.continuousAt_iteratedFDeriv le_rfl)
  have hleft_dd : ∀ r ∈ Set.Ioo (0 : ℝ) 1, iteratedDeriv 2 χ r = 0 := fun r hr ↦ by
    have hev : χ =ᶠ[𝓝 r] fun s : ℝ ↦ 2 * s := by
      filter_upwards [isOpen_Ioo.mem_nhds hr] with s hs using hleft s ⟨hs.1.le, hs.2.le⟩
    have hd1 : deriv χ =ᶠ[𝓝 r] fun _ : ℝ ↦ (2 : ℝ) := by
      filter_upwards [eventually_eventuallyEq_nhds.2 hev] with s hs
      rw [hs.deriv_eq]
      exact (((hasDerivAt_id' (x := s)).const_mul (2 : ℝ)).congr_deriv (mul_one 2)).deriv
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1.deriv_eq, deriv_const]
  have hright_dd : ∀ r ∈ Set.Ioo (1 : ℝ) (1 + 1 / Real.sqrt 2),
      iteratedDeriv 2 χ r = -4 := fun r hr ↦ by
    have hev : χ =ᶠ[𝓝 r] fun s : ℝ ↦ 2 * s - 2 * (s - 1) ^ 2 := by
      filter_upwards [isOpen_Ioo.mem_nhds hr] with s hs using hright s hs
    have hd1 : deriv χ =ᶠ[𝓝 r] fun s : ℝ ↦ 2 - 4 * (s - 1) := by
      filter_upwards [eventually_eventuallyEq_nhds.2 hev] with s hs
      rw [hs.deriv_eq]
      have h1' : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 s := by
        simpa using (hasDerivAt_id' (x := s)).const_mul (2 : ℝ)
      have h2' := (((hasDerivAt_id' (x := s)).sub_const 1).pow 2).const_mul 2
      exact ((h1'.sub h2').congr_deriv (by norm_num; ring)).deriv
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1.deriv_eq]
    have hsub := ((hasDerivAt_id' (x := r)).sub_const 1).const_mul 4
    exact (((hasDerivAt_const r (2 : ℝ)).sub hsub).congr_deriv (by ring)).deriv
  have hne1 : (𝓝[Set.Ioo (0 : ℝ) 1] (1 : ℝ)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.1
      (by rw [closure_Ioo zero_ne_one]; exact right_mem_Icc.2 zero_le_one)
  have hpos : (1 : ℝ) < 1 + 1 / Real.sqrt 2 := by
    linarith [div_pos zero_lt_one (Real.sqrt_pos.2 zero_lt_two)]
  have hne2 : (𝓝[Set.Ioo (1 : ℝ) (1 + 1 / Real.sqrt 2)] (1 : ℝ)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.1
      (by rw [closure_Ioo hpos.ne]; exact left_mem_Icc.2 hpos.le)
  have hv0 : iteratedDeriv 2 χ 1 = 0 :=
    tendsto_nhds_unique' hne1 (hcont.tendsto.mono_left inf_le_left)
      (tendsto_const_nhds.congr'
        (eventually_nhdsWithin_iff.2 <| .of_forall fun r hr ↦ (hleft_dd r hr).symm))
  have hv4 : iteratedDeriv 2 χ 1 = -4 :=
    tendsto_nhds_unique' hne2 (hcont.tendsto.mono_left inf_le_left)
      (tendsto_const_nhds.congr'
        (eventually_nhdsWithin_iff.2 <| .of_forall fun r hr ↦ (hright_dd r hr).symm))
  linarith

end BiharmonicSchrodinger
