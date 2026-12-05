module

public import PaperLib.Geometry.Hyperbolic.ClosedManifold
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Hyperbolic Point-Pair Invariants, Ball Volumes, Lattice Counting, and Radial Mollification

This module develops the foundational geometric, analytic, and counting primitives for the
hyperbolic lattice point counting problem in $\mathbb{H}^{m+1}$ (`TauCeti.HypSpace m`), matching
the normalization $2 u(z, w) + 1 = \cosh d(z, w)$ of the Selberg/Harish-Chandra transform and
radial mollification arguments:

1. **Hyperbolic point-pair invariant (`PaperLib.HyperbolicLattice.hypPointPair`)**: distance
   formula, nonnegativity, symmetry, vanishing criterion, isometry invariance under
   `TauCeti.OrthochronousLorentz`, and radius-to-invariant equivalences.
2. **Hyperbolic ball volume (`PaperLib.HyperbolicLattice.hypBallVol`)**: radial integral formula,
   nonnegativity, positivity, monotonicity, exact closed forms in dimensions $2$ and $3$,
   small-radius asymptotic, and quantitative two-sided bounds on $(0, 1]$.
3. **Characteristic and mollifier radial kernels
   (`PaperLib.HyperbolicLattice.hypBallIndicator`,
   `PaperLib.HyperbolicLattice.hypMollifierKernel`)**: nonnegativity, support characterizations, and
   point-pair evaluations.
4. **Hyperbolic lattice counting functions (`PaperLib.HyperbolicLattice.hypLatticeCount`,
   `PaperLib.HyperbolicLattice.hypLatticeCountX`)**: unconditional ball finiteness for arbitrary
   discrete subgroups of `TauCeti.OrthochronousLorentz (HypVec m)` (without torsion-freeness),
   monotonicity, symmetry, left/right $\Gamma$-invariance, automorphic kernel sum identity, and
   specialization to `TauCeti.ClosedHypManifold`.
5. **Triangle-inequality sandwich for radial mollification
   (`PaperLib.HyperbolicLattice.hypMollifiedBallKernel`)**: pointwise and automorphic lower/upper
   smoothing inequalities.
6. **Nontrivial witnesses**: positive and negative witnesses on `TauCeti.HypSpace 0`,
   `TauCeti.HypSpace 1`, and `TauCeti.circleManifold`.

## Main declarations

* `PaperLib.HyperbolicLattice.hypPointPair`,
  `PaperLib.HyperbolicLattice.two_mul_hypPointPair_add_one`,
  `PaperLib.HyperbolicLattice.hypPointPair_smul`,
  `PaperLib.HyperbolicLattice.hypPointPair_le_iff_dist_le`,
  `PaperLib.HyperbolicLattice.hypPointPair_le_cosh_iff_dist_le`
* `PaperLib.HyperbolicLattice.hypBallVol`, `PaperLib.HyperbolicLattice.hypBallVol_two`,
  `PaperLib.HyperbolicLattice.hypBallVol_three`,
  `PaperLib.HyperbolicLattice.tendsto_hypBallVol_div_rpow_nhdsGT_zero`,
  `PaperLib.HyperbolicLattice.exists_hypBallVol_bounds`
* `PaperLib.HyperbolicLattice.hypBallIndicator`,
  `PaperLib.HyperbolicLattice.hypMollifierKernel`,
  `PaperLib.HyperbolicLattice.hypBallIndicator_hypPointPair_eq_one_iff`
* `PaperLib.HyperbolicLattice.finite_hypLattice_ball`,
  `PaperLib.HyperbolicLattice.hypLatticeCount`, `PaperLib.HyperbolicLattice.hypLatticeCountX`,
  `PaperLib.HyperbolicLattice.hypLatticeCountX_eq_tsum_hypBallIndicator`,
  `PaperLib.HyperbolicLattice.ClosedHypManifold.latticeCount`,
  `PaperLib.HyperbolicLattice.ClosedHypManifold.latticeCountX`
* `PaperLib.HyperbolicLattice.hypMollifiedBallKernel`,
  `PaperLib.HyperbolicLattice.hypMollifiedBallKernel_sandwich`,
  `PaperLib.HyperbolicLattice.tsum_hypMollifiedBallKernel_sandwich`
-/

public section
open PaperLib.Geometry.Hyperbolic

open Filter MeasureTheory Metric Set TauCeti Topology
open scoped InnerProductSpace Pointwise

namespace PaperLib.HyperbolicLattice

/-! ### 1. Hyperbolic Point-Pair Invariant -/

section HypPointPair

variable {m : ℕ}

/-- The hyperbolic point-pair invariant $u(z, w) = (\cosh d(z, w) - 1) / 2$ on
$\mathbb{H}^{m+1}$. -/
@[expose] noncomputable def hypPointPair (z w : HypSpace m) : ℝ := (Real.cosh (dist z w) - 1) / 2

theorem hypPointPair_def (z w : HypSpace m) :
    hypPointPair z w = (Real.cosh (dist z w) - 1) / 2 := rfl

/-- The hyperbolic point-pair invariant is nonnegative. -/
theorem hypPointPair_nonneg (z w : HypSpace m) : 0 ≤ hypPointPair z w := by
  rw [hypPointPair_def]; linarith [Real.one_le_cosh (dist z w)]

/-- The hyperbolic point-pair invariant vanishes on the diagonal. -/
@[simp, grind =]
theorem hypPointPair_self (z : HypSpace m) : hypPointPair z z = 0 := by simp [hypPointPair_def]

/-- Symmetry of the hyperbolic point-pair invariant. -/
theorem hypPointPair_comm (z w : HypSpace m) : hypPointPair z w = hypPointPair w z := by
  rw [hypPointPair_def, hypPointPair_def, dist_comm]

/-- The hyperbolic point-pair invariant vanishes if and only if the two points coincide. -/
@[simp, grind =]
theorem hypPointPair_eq_zero_iff {z w : HypSpace m} : hypPointPair z w = 0 ↔ z = w := by
  rw [hypPointPair_def]
  refine ⟨fun h ↦ dist_eq_zero.mp (Real.cosh_injOn (Set.mem_Ici.mpr dist_nonneg)
    (Set.mem_Ici.mpr le_rfl) (by linarith [Real.cosh_zero])), fun h ↦ by subst h; simp⟩

/-- Fundamental relation $2 u(z, w) + 1 = \cosh d(z, w)$. -/
theorem two_mul_hypPointPair_add_one (z w : HypSpace m) :
    2 * hypPointPair z w + 1 = Real.cosh (dist z w) := by rw [hypPointPair_def]; ring

/-- Invariance of `hypPointPair` under the isometry group `OrthochronousLorentz (HypVec m)`. -/
@[simp, grind =]
theorem hypPointPair_smul (g : OrthochronousLorentz (HypVec m)) (z w : HypSpace m) :
    hypPointPair (g • z) (g • w) = hypPointPair z w := by
  rw [hypPointPair_def, hypPointPair_def, dist_smul]

/-- For `X ≥ 2`, `hypPointPair z w ≤ (X - 2) / 4` if and only if
`dist z w ≤ Real.arcosh (X / 2)`. -/
theorem hypPointPair_le_iff_dist_le {X : ℝ} (hX : 2 ≤ X) (z w : HypSpace m) :
    hypPointPair z w ≤ (X - 2) / 4 ↔ dist z w ≤ Real.arcosh (X / 2) := by
  rw [hypPointPair_def]; have h1 : 1 ≤ X / 2 := by linarith
  have hle : (Real.cosh (dist z w) - 1) / 2 ≤ (X - 2) / 4 ↔
      Real.cosh (dist z w) ≤ Real.cosh (Real.arcosh (X / 2)) := by
    rw [Real.cosh_arcosh h1]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [hle, Real.cosh_le_cosh, abs_of_nonneg dist_nonneg, abs_of_nonneg (Real.arcosh_nonneg h1)]

/-- For `0 ≤ r`, `hypPointPair z w ≤ (Real.cosh r - 1) / 2` if and only if `dist z w ≤ r`. -/
theorem hypPointPair_le_cosh_iff_dist_le {r : ℝ} (hr : 0 ≤ r) (z w : HypSpace m) :
    hypPointPair z w ≤ (Real.cosh r - 1) / 2 ↔ dist z w ≤ r := by
  rw [hypPointPair_def]
  have hle : (Real.cosh (dist z w) - 1) / 2 ≤ (Real.cosh r - 1) / 2 ↔
      Real.cosh (dist z w) ≤ Real.cosh r := ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [hle, Real.cosh_le_cosh, abs_of_nonneg dist_nonneg, abs_of_nonneg hr]

end HypPointPair

/-! ### 2. Hyperbolic Ball Volume -/

section HypBallVol

/-- Volume of a hyperbolic ball of radius $r$ in $\mathbb{H}^n$, given by
$\frac{2 \pi^{n/2}}{\Gamma(n/2)} \int_0^r (\sinh t)^{n - 1}\,dt$.
(At $n = 0$, $\Gamma(0) = 0$ so the totalized value is $0$.) -/
@[expose] noncomputable def hypBallVol (n : ℕ) (r : ℝ) : ℝ :=
  (2 * Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2)) *
    ∫ t in (0 : ℝ)..r, (Real.sinh t) ^ (n - 1)

theorem hypBallVol_def (n : ℕ) (r : ℝ) :
    hypBallVol n r =
      (2 * Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2)) *
        ∫ t in (0 : ℝ)..r, (Real.sinh t) ^ (n - 1) := rfl

/-- The hyperbolic ball of radius `0` has volume `0`. -/
@[simp, grind =]
theorem hypBallVol_zero (n : ℕ) : hypBallVol n 0 = 0 := by simp [hypBallVol_def]

private lemma hypBallVol_prefactor_nonneg (n : ℕ) :
    0 ≤ 2 * Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2) :=
  div_nonneg (mul_nonneg zero_le_two (Real.rpow_nonneg Real.pi_pos.le _))
    (Real.Gamma_nonneg_of_nonneg (by positivity))

private lemma hypBallVol_prefactor_pos {n : ℕ} (hn : 1 ≤ n) :
    0 < 2 * Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2) :=
  div_pos (mul_pos zero_lt_two (Real.rpow_pos_of_pos Real.pi_pos _))
    (Real.Gamma_pos_of_pos (by positivity))

private lemma continuous_sinh_pow (k : ℕ) : Continuous (fun t : ℝ ↦ (Real.sinh t) ^ k) :=
  Real.continuous_sinh.pow k

/-- For `0 ≤ r`, `hypBallVol n r` is nonnegative. -/
theorem hypBallVol_nonneg (n : ℕ) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ hypBallVol n r :=
  mul_nonneg (hypBallVol_prefactor_nonneg n)
    (intervalIntegral.integral_nonneg hr fun _ ht ↦ pow_nonneg (Real.sinh_nonneg_iff.mpr ht.1) _)

/-- For `1 ≤ n` and `0 < r`, `hypBallVol n r` is strictly positive. -/
theorem hypBallVol_pos {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r) : 0 < hypBallVol n r := by
  rw [hypBallVol_def]
  refine mul_pos (hypBallVol_prefactor_pos hn)
    (intervalIntegral.integral_pos hr (continuous_sinh_pow (n - 1)).continuousOn
      (fun _ ht ↦ pow_nonneg (Real.sinh_nonneg_iff.mpr ht.1.le) _)
      ⟨r, Set.mem_Icc.mpr ⟨hr.le, le_rfl⟩, ?_⟩)
  rcases eq_or_lt_of_le hn with rfl | _
  · simp
  · exact pow_pos (Real.sinh_pos_iff.mpr hr) _

/-- Monotonicity of `hypBallVol n` for `0 ≤ r₁ ≤ r₂`. -/
theorem hypBallVol_mono (n : ℕ) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (h₁₂ : r₁ ≤ r₂) :
    hypBallVol n r₁ ≤ hypBallVol n r₂ := by
  rw [hypBallVol_def, hypBallVol_def]
  refine mul_le_mul_of_nonneg_left ?_ (hypBallVol_prefactor_nonneg n)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    ((continuous_sinh_pow (n - 1)).intervalIntegrable 0 r₁)
    ((continuous_sinh_pow (n - 1)).intervalIntegrable r₁ r₂)
  have htail : 0 ≤ ∫ t in r₁..r₂, (Real.sinh t) ^ (n - 1) :=
    intervalIntegral.integral_nonneg h₁₂ fun _ ht ↦
      pow_nonneg (Real.sinh_nonneg_iff.mpr (hr₁.trans ht.1)) _
  linarith

/-- Exact volume of a $2$-dimensional hyperbolic ball: `2 * Real.pi * (Real.cosh r - 1)`. -/
theorem hypBallVol_two (r : ℝ) : hypBallVol 2 r = 2 * Real.pi * (Real.cosh r - 1) := by
  rw [hypBallVol_def]
  have hpre : 2 * Real.pi ^ ((2 : ℕ) / (2 : ℝ)) / Real.Gamma ((2 : ℕ) / (2 : ℝ)) = 2 * Real.pi := by
    norm_num [Real.Gamma_one]
  have hint : ∫ t in (0 : ℝ)..r, (Real.sinh t) ^ (2 - 1) = Real.cosh r - 1 := by
    simp only [Nat.reduceSub, pow_one]
    simpa [Real.cosh_zero] using intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ Real.hasDerivAt_cosh t) (Real.continuous_sinh.intervalIntegrable 0 r)
  rw [hpre, hint]

/-- Exact volume of a $3$-dimensional hyperbolic ball:
`2 * Real.pi * (Real.sinh r * Real.cosh r - r)`. -/
theorem hypBallVol_three (r : ℝ) :
    hypBallVol 3 r = 2 * Real.pi * (Real.sinh r * Real.cosh r - r) := by
  rw [hypBallVol_def]
  have hGamma : Real.Gamma ((3 : ℕ) / (2 : ℝ)) = (1 / 2 : ℝ) * Real.sqrt Real.pi := by
    rw [show (3 : ℕ) / (2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num,
      Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  have hpi : Real.pi ^ ((3 : ℕ) / (2 : ℝ)) = Real.pi * Real.sqrt Real.pi := by
    rw [show (3 : ℕ) / (2 : ℝ) = (1 : ℝ) + (1 / 2 : ℝ) by norm_num,
      Real.rpow_add Real.pi_pos, Real.rpow_one, Real.sqrt_eq_rpow]
  have hpre : 2 * Real.pi ^ ((3 : ℕ) / (2 : ℝ)) / Real.Gamma ((3 : ℕ) / (2 : ℝ)) =
      4 * Real.pi := by
    rw [hGamma, hpi]; field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']; ring
  have hint : ∫ t in (0 : ℝ)..r, (Real.sinh t) ^ (3 - 1) =
      (Real.sinh r * Real.cosh r - r) / 2 := by
    have hderiv : ∀ t : ℝ, HasDerivAt (fun x : ℝ ↦ (Real.sinh x * Real.cosh x - x) / 2)
        ((Real.sinh t) ^ (3 - 1)) t := fun t ↦ by
      have hd := (((Real.hasDerivAt_sinh t).fun_mul (Real.hasDerivAt_cosh t)).fun_sub
        (hasDerivAt_id' t)).div_const 2
      have hcs : Real.cosh t ^ 2 - Real.sinh t ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq t
      have heq : (Real.cosh t * Real.cosh t + Real.sinh t * Real.sinh t - 1) / 2 =
          (Real.sinh t) ^ (3 - 1) := by simp only [Nat.reduceSub]; nlinarith
      simpa only [heq] using hd
    simpa [Real.sinh_zero, Real.cosh_zero] using intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ hderiv t) ((continuous_sinh_pow (3 - 1)).intervalIntegrable 0 r)
  rw [hpre, hint]; ring

private lemma self_le_sinh_of_nonneg {t : ℝ} (ht : 0 ≤ t) : t ≤ Real.sinh t := by
  have hmono : Monotone (fun x : ℝ ↦ Real.sinh x - x) := fun a b hab ↦ by
    rcases eq_or_lt_of_le hab with rfl | hlt
    · rfl
    · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (fun x ↦ Real.sinh x - x)
        (fun x ↦ Real.cosh x - 1) hlt (Real.continuous_sinh.sub continuous_id).continuousOn
        (fun x _ ↦ (Real.hasDerivAt_sinh x).sub (hasDerivAt_id x))
      have hnum : 0 ≤ Real.sinh b - b - (Real.sinh a - a) :=
        (mul_nonneg (sub_nonneg.mpr (Real.one_le_cosh c)) (sub_nonneg.mpr hab)).trans_eq
          (by rw [hc, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')])
      linarith
  simpa [Real.sinh_zero] using hmono ht

private lemma sinh_le_mul_cosh_of_le {t r : ℝ} (ht : 0 ≤ t) (htr : t ≤ r) :
    Real.sinh t ≤ Real.cosh r * t := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  · obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope Real.sinh Real.cosh ht_pos
      Real.continuous_sinh.continuousOn (fun x _ ↦ Real.hasDerivAt_sinh x)
    rw [Real.sinh_zero, sub_zero, sub_zero, eq_div_iff ht_pos.ne'] at hceq
    have hcr : Real.cosh c ≤ Real.cosh r := Real.cosh_le_cosh.mpr (by
      rw [abs_of_nonneg hc.1.le, abs_of_nonneg (ht.trans htr)]; exact hc.2.le.trans htr)
    nlinarith

private lemma integral_sinh_pow_bounds {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r) :
    r ^ n / n ≤ ∫ t in (0 : ℝ)..r, (Real.sinh t) ^ (n - 1) ∧
      ∫ t in (0 : ℝ)..r, (Real.sinh t) ^ (n - 1) ≤ (Real.cosh r) ^ (n - 1) * (r ^ n / n) := by
  have hsub : (n - 1) + 1 = n := Nat.sub_add_cancel hn
  have hsubR : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hsub
  have hint_pow : ∫ t in (0 : ℝ)..r, t ^ (n - 1) = r ^ n / n := by
    rw [integral_pow, hsub, zero_pow (Nat.ne_of_gt hn), sub_zero, hsubR]
  have h1 : ∀ t ∈ Set.Icc (0 : ℝ) r, t ^ (n - 1) ≤ (Real.sinh t) ^ (n - 1) := fun _ ht ↦
    pow_le_pow_left₀ ht.1 (self_le_sinh_of_nonneg ht.1) _
  have h2 : ∀ t ∈ Set.Icc (0 : ℝ) r,
      (Real.sinh t) ^ (n - 1) ≤ (Real.cosh r) ^ (n - 1) * t ^ (n - 1) := fun _ ht ↦ by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (Real.sinh_nonneg_iff.mpr ht.1) (sinh_le_mul_cosh_of_le ht.1 ht.2) _
  refine ⟨hint_pow.symm.trans_le (intervalIntegral.integral_mono_on hr.le
    ((continuous_pow (n - 1)).intervalIntegrable 0 r)
    ((continuous_sinh_pow (n - 1)).intervalIntegrable 0 r) h1), ?_⟩
  calc ∫ t in (0 : ℝ)..r, (Real.sinh t) ^ (n - 1)
      ≤ ∫ t in (0 : ℝ)..r, ((Real.cosh r) ^ (n - 1) * t ^ (n - 1)) :=
        intervalIntegral.integral_mono_on hr.le
          ((continuous_sinh_pow (n - 1)).intervalIntegrable 0 r)
          ((continuous_const.mul (continuous_pow (n - 1))).intervalIntegrable 0 r) h2
    _ = (Real.cosh r) ^ (n - 1) * (r ^ n / n) := by
        rw [intervalIntegral.integral_const_mul, hint_pow]

/-- Small-radius asymptotic for the hyperbolic ball volume: as $r \to 0^+$,
$\mathrm{vol}(B_n(r)) / r^n \to \frac{2 \pi^{n/2}}{n \Gamma(n/2)}$. -/
theorem tendsto_hypBallVol_div_rpow_nhdsGT_zero {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun r : ℝ ↦ hypBallVol n r / r ^ n) (𝓝[>] 0)
      (𝓝 (2 * Real.pi ^ ((n : ℝ) / 2) / (n * Real.Gamma ((n : ℝ) / 2)))) := by
  set c : ℝ := 2 * Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2)
  rw [show 2 * Real.pi ^ ((n : ℝ) / 2) / (n * Real.Gamma ((n : ℝ) / 2)) = c * (1 / (n : ℝ)) by
    simp only [c]; ring]
  rw [show (fun r : ℝ ↦ hypBallVol n r / r ^ n) =
      fun r : ℝ ↦ c * ((∫ t in (0 : ℝ)..r, (Real.sinh t) ^ (n - 1)) / r ^ n) by
    ext r; rw [hypBallVol_def]; ring]
  refine Tendsto.const_mul c ?_
  have hcont : Continuous (fun r : ℝ ↦ (Real.cosh r) ^ (n - 1) / (n : ℝ)) :=
    (Real.continuous_cosh.pow (n - 1)).div_const _
  have hupper : Tendsto (fun r : ℝ ↦ (Real.cosh r) ^ (n - 1) / (n : ℝ)) (𝓝[>] 0)
      (𝓝 (1 / (n : ℝ))) := by
    simpa [Real.cosh_zero, one_div] using
      (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with r hr
    have hb := (integral_sinh_pow_bounds hn hr).1
    rw [le_div_iff₀ (pow_pos hr n)]
    nlinarith [show (1 / (n : ℝ)) * r ^ n = r ^ n / n by ring]
  · filter_upwards [self_mem_nhdsWithin] with r hr
    have hb := (integral_sinh_pow_bounds hn hr).2
    rw [div_le_iff₀ (pow_pos hr n)]
    nlinarith [show ((Real.cosh r) ^ (n - 1) / (n : ℝ)) * r ^ n =
      (Real.cosh r) ^ (n - 1) * (r ^ n / n) by ring]

/-- Quantitative two-sided volume bounds on `(0, 1]`: for `1 ≤ n`, there exist constants
`0 < c₁` and `0 < c₂` such that `c₁ * r ^ n ≤ hypBallVol n r ≤ c₂ * r ^ n` for all
`r ∈ Set.Ioc 0 1`. -/
theorem exists_hypBallVol_bounds {n : ℕ} (hn : 1 ≤ n) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ c₂ : ℝ, 0 < c₂ ∧
      ∀ r ∈ Set.Ioc (0 : ℝ) 1, c₁ * r ^ n ≤ hypBallVol n r ∧ hypBallVol n r ≤ c₂ * r ^ n := by
  set c : ℝ := 2 * Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2)
  have hc_pos : 0 < c := hypBallVol_prefactor_pos hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine ⟨c / n, div_pos hc_pos hn_pos, c * (Real.cosh 1) ^ (n - 1) / n,
    div_pos (mul_pos hc_pos (pow_pos (Real.cosh_pos 1) _)) hn_pos, fun r hr ↦ ?_⟩
  have hb := integral_sinh_pow_bounds hn hr.1
  have hcosh : Real.cosh r ≤ Real.cosh 1 := Real.cosh_le_cosh.mpr (by
    rw [abs_of_nonneg hr.1.le, abs_of_nonneg zero_le_one]; exact hr.2)
  have hcosh_pow : (Real.cosh r) ^ (n - 1) ≤ (Real.cosh 1) ^ (n - 1) :=
    pow_le_pow_left₀ (Real.cosh_pos r).le hcosh _
  rw [hypBallVol_def]
  refine ⟨by nlinarith [show (c / n) * r ^ n = c * (r ^ n / n) by ring], ?_⟩
  calc c * ∫ t in (0 : ℝ)..r, (Real.sinh t) ^ (n - 1)
      ≤ c * ((Real.cosh r) ^ (n - 1) * (r ^ n / n)) := mul_le_mul_of_nonneg_left hb.2 hc_pos.le
    _ ≤ c * ((Real.cosh 1) ^ (n - 1) * (r ^ n / n)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcosh_pow
          (div_nonneg (pow_nonneg hr.1.le _) hn_pos.le)) hc_pos.le
    _ = (c * (Real.cosh 1) ^ (n - 1) / n) * r ^ n := by ring

end HypBallVol

/-! ### 3. Characteristic and Mollifier Radial Kernels -/

section RadialKernels

/-- Characteristic radial kernel $k_X(u) = \mathbf{1}_{[0, (X - 2) / 4]}(u)$ used for hyperbolic
lattice point counting. -/
@[expose] noncomputable def hypBallIndicator (X u : ℝ) : ℝ :=
  if 0 ≤ u ∧ u ≤ (X - 2) / 4 then 1 else 0

theorem hypBallIndicator_def (X u : ℝ) :
    hypBallIndicator X u = if 0 ≤ u ∧ u ≤ (X - 2) / 4 then 1 else 0 := rfl

@[simp, grind =]
theorem hypBallIndicator_of_mem {X u : ℝ} (hu : 0 ≤ u ∧ u ≤ (X - 2) / 4) :
    hypBallIndicator X u = 1 := by simp [hypBallIndicator_def, hu]

@[simp, grind =]
theorem hypBallIndicator_of_not_mem {X u : ℝ} (hu : ¬ (0 ≤ u ∧ u ≤ (X - 2) / 4)) :
    hypBallIndicator X u = 0 := by simp [hypBallIndicator_def, hu]

/-- `hypBallIndicator X u` is always nonnegative. -/
theorem hypBallIndicator_nonneg (X u : ℝ) : 0 ≤ hypBallIndicator X u := by
  rw [hypBallIndicator_def]; split_ifs <;> norm_num

/-- `hypBallIndicator X u` is always at most `1`. -/
theorem hypBallIndicator_le_one (X u : ℝ) : hypBallIndicator X u ≤ 1 := by
  rw [hypBallIndicator_def]; split_ifs <;> norm_num

theorem hypBallIndicator_eq_one_iff {X u : ℝ} :
    hypBallIndicator X u = 1 ↔ 0 ≤ u ∧ u ≤ (X - 2) / 4 := by
  rw [hypBallIndicator_def]; split_ifs with h <;> simp [h]

theorem hypBallIndicator_eq_zero_iff {X u : ℝ} :
    hypBallIndicator X u = 0 ↔ ¬ (0 ≤ u ∧ u ≤ (X - 2) / 4) := by
  rw [hypBallIndicator_def]; split_ifs with h <;> simp [h]

/-- Monotonicity of `hypBallIndicator` in the threshold `X`. -/
theorem hypBallIndicator_mono {X₁ X₂ : ℝ} (hX : X₁ ≤ X₂) (u : ℝ) :
    hypBallIndicator X₁ u ≤ hypBallIndicator X₂ u := by
  rw [hypBallIndicator_def, hypBallIndicator_def]
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd ⟨h1.1, by linarith⟩ h2
  · exact zero_le_one
  · exact le_rfl

/-- For `X ≥ 2`, `hypBallIndicator X (hypPointPair z w) = 1` if and only if
`dist z w ≤ Real.arcosh (X / 2)`. -/
theorem hypBallIndicator_hypPointPair_eq_one_iff {m : ℕ} {X : ℝ} (hX : 2 ≤ X)
    (z w : HypSpace m) :
    hypBallIndicator X (hypPointPair z w) = 1 ↔ dist z w ≤ Real.arcosh (X / 2) := by
  rw [hypBallIndicator_eq_one_iff, hypPointPair_le_iff_dist_le hX]
  exact and_iff_right (hypPointPair_nonneg z w)

/-- For `X ≥ 2`, `hypBallIndicator X (hypPointPair z w) = 0` if and only if
`Real.arcosh (X / 2) < dist z w`. -/
theorem hypBallIndicator_hypPointPair_eq_zero_iff {m : ℕ} {X : ℝ} (hX : 2 ≤ X)
    (z w : HypSpace m) :
    hypBallIndicator X (hypPointPair z w) = 0 ↔ Real.arcosh (X / 2) < dist z w := by
  rw [hypBallIndicator_eq_zero_iff, hypPointPair_le_iff_dist_le hX]
  simp [hypPointPair_nonneg z w]

/-- Evaluation of `hypBallIndicator (2 * Real.cosh r) (hypPointPair z w)` for `0 ≤ r`. -/
theorem hypBallIndicator_two_mul_cosh_hypPointPair {m : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (z w : HypSpace m) :
    hypBallIndicator (2 * Real.cosh r) (hypPointPair z w) = if dist z w ≤ r then 1 else 0 := by
  have hX : 2 ≤ 2 * Real.cosh r := by linarith [Real.one_le_cosh r]
  have har : Real.arcosh (2 * Real.cosh r / 2) = r := by
    rw [mul_div_cancel_left₀ _ two_ne_zero, Real.arcosh_cosh hr]
  by_cases hdist : dist z w ≤ r
  · simp only [hdist, ↓reduceIte]
    exact (hypBallIndicator_hypPointPair_eq_one_iff hX z w).mpr (by rwa [har])
  · simp only [hdist, ↓reduceIte]
    exact (hypBallIndicator_hypPointPair_eq_zero_iff hX z w).mpr
      (by rw [har]; exact lt_of_not_ge hdist)

/-- Normalized radial mollifier kernel
$k_\delta(u) = \mathrm{vol}(B_n(\delta))^{-1} \mathbf{1}_{[0, (\cosh \delta - 1) / 2]}(u)$. -/
@[expose] noncomputable def hypMollifierKernel (n : ℕ) (δ u : ℝ) : ℝ :=
  if 0 ≤ u ∧ u ≤ (Real.cosh δ - 1) / 2 then (hypBallVol n δ)⁻¹ else 0

theorem hypMollifierKernel_def (n : ℕ) (δ u : ℝ) :
    hypMollifierKernel n δ u =
      if 0 ≤ u ∧ u ≤ (Real.cosh δ - 1) / 2 then (hypBallVol n δ)⁻¹ else 0 := rfl

@[simp, grind =]
theorem hypMollifierKernel_of_mem {n : ℕ} {δ u : ℝ}
    (hu : 0 ≤ u ∧ u ≤ (Real.cosh δ - 1) / 2) :
    hypMollifierKernel n δ u = (hypBallVol n δ)⁻¹ := by simp [hypMollifierKernel_def, hu]

@[simp, grind =]
theorem hypMollifierKernel_of_not_mem {n : ℕ} {δ u : ℝ}
    (hu : ¬ (0 ≤ u ∧ u ≤ (Real.cosh δ - 1) / 2)) :
    hypMollifierKernel n δ u = 0 := by simp [hypMollifierKernel_def, hu]

/-- For `0 ≤ δ`, the mollifier kernel `hypMollifierKernel n δ u` is nonnegative. -/
theorem hypMollifierKernel_nonneg (n : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) (u : ℝ) :
    0 ≤ hypMollifierKernel n δ u := by
  rw [hypMollifierKernel_def]; split_ifs
  · exact inv_nonneg.mpr (hypBallVol_nonneg n hδ)
  · exact le_rfl

/-- Support upper bound for `hypMollifierKernel`: vanishes for `u > (Real.cosh δ - 1) / 2`. -/
theorem hypMollifierKernel_eq_zero_of_lt {n : ℕ} {δ u : ℝ}
    (hu : (Real.cosh δ - 1) / 2 < u) : hypMollifierKernel n δ u = 0 :=
  hypMollifierKernel_of_not_mem fun h ↦ not_le.mpr hu h.2

/-- Support lower bound for `hypMollifierKernel`: vanishes for `u < 0`. -/
theorem hypMollifierKernel_eq_zero_of_neg {n : ℕ} {δ u : ℝ}
    (hu : u < 0) : hypMollifierKernel n δ u = 0 :=
  hypMollifierKernel_of_not_mem fun h ↦ not_le.mpr hu h.1

/-- Evaluation of `hypMollifierKernel n δ (hypPointPair z w)` for `0 ≤ δ`. -/
theorem hypMollifierKernel_hypPointPair_eq {m : ℕ} (n : ℕ) {δ : ℝ} (hδ : 0 ≤ δ)
    (z w : HypSpace m) :
    hypMollifierKernel n δ (hypPointPair z w) =
      if dist z w ≤ δ then (hypBallVol n δ)⁻¹ else 0 := by
  simp only [hypMollifierKernel_def, hypPointPair_le_cosh_iff_dist_le hδ,
    hypPointPair_nonneg, true_and]

/-- For `0 ≤ δ`, `hypMollifierKernel n δ (hypPointPair z w)` vanishes when `δ < dist z w`. -/
theorem hypMollifierKernel_hypPointPair_eq_zero_of_lt {m : ℕ} (n : ℕ) {δ : ℝ} (hδ : 0 ≤ δ)
    {z w : HypSpace m} (hdist : δ < dist z w) :
    hypMollifierKernel n δ (hypPointPair z w) = 0 := by
  rw [hypMollifierKernel_hypPointPair_eq n hδ]; simp [not_le.mpr hdist]

end RadialKernels

/-! ### 4. Hyperbolic Lattice Counting Functions -/

section HypLatticeCount

variable {m : ℕ}

private theorem finite_disp_origin_le (Γ : Subgroup (OrthochronousLorentz (HypVec m)))
    [DiscreteTopology Γ] (R : ℝ) :
    {γ : Γ | dist (HyperboloidSpace.origin : HypSpace m)
      (γ.1 • (HyperboloidSpace.origin : HypSpace m)) ≤ R}.Finite := by
  let M : ℝ := max R 0
  let Kset : Set (OrthochronousLorentz (HypVec m)) :=
    (lorentzBaseStabilizer (HypVec m) : Set _) *
      (lorentzBoost (E := EuclideanSpace ℝ (Fin m)) '' Set.Icc 0 M) *
      (lorentzBaseStabilizer (HypVec m) : Set _)
  have hK : IsCompact Kset :=
    (isCompact_lorentzBaseStabilizer.mul (isCompact_Icc.image continuous_lorentzBoost)).mul
      isCompact_lorentzBaseStabilizer
  have hsub : Subtype.val '' {γ : Γ | dist (HyperboloidSpace.origin : HypSpace m)
      (γ.1 • (HyperboloidSpace.origin : HypSpace m)) ≤ R} ⊆ Kset ∩ (Γ : Set _) := by
    rintro _ ⟨⟨γ, hγ⟩, hd, rfl⟩
    refine ⟨?_, hγ⟩
    obtain ⟨k₁, k₂, t, ht_nn, ht_eq, hcart⟩ := exists_cartan_decomp γ
    have hbase : cayleyToHyperboloid (upperHalfSpaceBasePoint (E := EuclideanSpace ℝ (Fin m))) =
        (HyperboloidSpace.origin : HypSpace m).toHyperboloid :=
      Subtype.ext (cayleyToHyperboloid_basePoint.trans HyperboloidSpace.val_origin.symm)
    have ht_le : t ≤ M := by
      rw [ht_eq, hbase]
      exact (hd : dist HyperboloidSpace.origin (γ • HyperboloidSpace.origin) ≤ R).trans
        (le_max_left R 0)
    change γ ∈ Kset
    rw [hcart]
    exact Set.mul_mem_mul (Set.mul_mem_mul k₁.2 ⟨t, ⟨ht_nn, ht_le⟩, rfl⟩) k₂.2
  exact Set.Finite.of_finite_image ((finite_inter_of_isCompact_discrete Γ hK).subset hsub)
    Subtype.val_injective.injOn

/-- **Unconditional ball finiteness** for any discrete subgroup
`Γ ≤ OrthochronousLorentz (HypVec m)` (without requiring torsion-freeness). -/
theorem finite_hypLattice_ball (Γ : Subgroup (OrthochronousLorentz (HypVec m)))
    [DiscreteTopology Γ] (r : ℝ) (z w : HypSpace m) :
    {γ : Γ | dist z (γ.1 • w) ≤ r}.Finite := by
  let o : HypSpace m := HyperboloidSpace.origin
  refine (finite_disp_origin_le Γ (dist o z + r + dist w o)).subset fun γ hγ ↦ ?_
  have hmem : dist z (γ.1 • w) ≤ r := hγ
  calc dist o (γ.1 • o)
      ≤ dist o z + dist z (γ.1 • w) + dist (γ.1 • w) (γ.1 • o) := dist_triangle4 _ _ _ _
    _ = dist o z + dist z (γ.1 • w) + dist w o := by rw [dist_smul]
    _ ≤ dist o z + r + dist w o := by linarith

/-- The hyperbolic lattice counting function
$N_{\Gamma, r}(z, w) = \#\{\gamma \in \Gamma \mid d(z, \gamma w) \le r\}$. -/
@[expose] noncomputable def hypLatticeCount (Γ : Subgroup (OrthochronousLorentz (HypVec m)))
    (r : ℝ) (z w : HypSpace m) : ℕ :=
  Set.ncard {γ : Γ | dist z (γ.1 • w) ≤ r}

theorem hypLatticeCount_def (Γ : Subgroup (OrthochronousLorentz (HypVec m)))
    (r : ℝ) (z w : HypSpace m) :
    hypLatticeCount Γ r z w = Set.ncard {γ : Γ | dist z (γ.1 • w) ≤ r} := rfl

/-- The hyperbolic lattice counting function in the $X = 2 \cosh r$ parametrization,
$N_\Gamma(X; z, w) = N_{\Gamma, \mathrm{arcosh}(X / 2)}(z, w)$. -/
@[expose] noncomputable def hypLatticeCountX (Γ : Subgroup (OrthochronousLorentz (HypVec m)))
    (X : ℝ) (z w : HypSpace m) : ℕ :=
  hypLatticeCount Γ (Real.arcosh (X / 2)) z w

theorem hypLatticeCountX_def (Γ : Subgroup (OrthochronousLorentz (HypVec m)))
    (X : ℝ) (z w : HypSpace m) :
    hypLatticeCountX Γ X z w = hypLatticeCount Γ (Real.arcosh (X / 2)) z w := rfl

/-- For negative radius `r < 0`, `hypLatticeCount Γ r z w = 0`. -/
theorem hypLatticeCount_of_neg (Γ : Subgroup (OrthochronousLorentz (HypVec m)))
    {r : ℝ} (hr : r < 0) (z w : HypSpace m) : hypLatticeCount Γ r z w = 0 := by
  rw [hypLatticeCount_def]
  have hempty : {γ : Γ | dist z (γ.1 • w) ≤ r} = ∅ := by
    ext γ; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
    exact lt_of_lt_of_le hr dist_nonneg
  rw [hempty, Set.ncard_empty]

/-- Monotonicity of `hypLatticeCount` in the radius `r` for any discrete subgroup `Γ`. -/
theorem hypLatticeCount_mono (Γ : Subgroup (OrthochronousLorentz (HypVec m)))
    [DiscreteTopology Γ] {r₁ r₂ : ℝ} (h₁₂ : r₁ ≤ r₂) (z w : HypSpace m) :
    hypLatticeCount Γ r₁ z w ≤ hypLatticeCount Γ r₂ z w :=
  Set.ncard_le_ncard (fun _ hγ ↦ le_trans hγ h₁₂) (finite_hypLattice_ball Γ r₂ z w)

/-- Monotonicity of `hypLatticeCountX` in `X` for `2 ≤ X₁ ≤ X₂`. -/
theorem hypLatticeCountX_mono (Γ : Subgroup (OrthochronousLorentz (HypVec m)))
    [DiscreteTopology Γ] {X₁ X₂ : ℝ} (hX₁ : 2 ≤ X₁) (h₁₂ : X₁ ≤ X₂) (z w : HypSpace m) :
    hypLatticeCountX Γ X₁ z w ≤ hypLatticeCountX Γ X₂ z w := by
  rw [hypLatticeCountX_def, hypLatticeCountX_def]
  refine hypLatticeCount_mono Γ ?_ z w
  have har_le : Real.cosh (Real.arcosh (X₁ / 2)) ≤ Real.cosh (Real.arcosh (X₂ / 2)) := by
    rw [Real.cosh_arcosh (by linarith), Real.cosh_arcosh (by linarith)]; linarith
  rwa [Real.cosh_le_cosh, abs_of_nonneg (Real.arcosh_nonneg (by linarith)),
    abs_of_nonneg (Real.arcosh_nonneg (by linarith))] at har_le

/-- Symmetry of `hypLatticeCount` in `z` and `w`. -/
theorem hypLatticeCount_comm (Γ : Subgroup (OrthochronousLorentz (HypVec m)))
    (r : ℝ) (z w : HypSpace m) :
    hypLatticeCount Γ r z w = hypLatticeCount Γ r w z := by
  rw [hypLatticeCount_def, hypLatticeCount_def]
  refine Set.ncard_congr (fun γ _ ↦ γ⁻¹) (fun γ hγ ↦ ?_) (fun _ _ _ _ h ↦ inv_inj.mp h)
    (fun γ hγ ↦ ⟨γ⁻¹, ?_, inv_inv γ⟩)
  · change dist w (γ.1⁻¹ • z) ≤ r
    rw [← dist_smul γ.1 w (γ.1⁻¹ • z), smul_inv_smul, dist_comm]; exact hγ
  · change dist z (γ.1⁻¹ • w) ≤ r
    rw [← dist_smul γ.1 z (γ.1⁻¹ • w), smul_inv_smul, dist_comm]; exact hγ

/-- Symmetry of `hypLatticeCountX` in `z` and `w`. -/
theorem hypLatticeCountX_comm (Γ : Subgroup (OrthochronousLorentz (HypVec m)))
    (X : ℝ) (z w : HypSpace m) :
    hypLatticeCountX Γ X z w = hypLatticeCountX Γ X w z :=
  hypLatticeCount_comm Γ (Real.arcosh (X / 2)) z w

/-- Left $\Gamma$-invariance of `hypLatticeCount`. -/
@[simp, grind =]
theorem hypLatticeCount_smul_left (Γ : Subgroup (OrthochronousLorentz (HypVec m)))
    (r : ℝ) {g : OrthochronousLorentz (HypVec m)} (hg : g ∈ Γ) (z w : HypSpace m) :
    hypLatticeCount Γ r (g • z) w = hypLatticeCount Γ r z w := by
  rw [hypLatticeCount_def, hypLatticeCount_def]
  let g₀ : Γ := ⟨g, hg⟩
  refine Set.ncard_congr (fun γ _ ↦ g₀⁻¹ * γ) (fun γ hγ ↦ ?_)
    (fun _ _ _ _ h ↦ mul_left_cancel h) (fun γ hγ ↦ ⟨g₀ * γ, ?_, inv_mul_cancel_left g₀ γ⟩)
  · change dist z ((g₀⁻¹ * γ).1 • w) ≤ r
    rw [Subgroup.coe_mul, Subgroup.coe_inv, mul_smul, ← dist_smul g z (g⁻¹ • (γ.1 • w)),
      smul_inv_smul]; exact hγ
  · change dist (g • z) ((g₀ * γ).1 • w) ≤ r
    rw [Subgroup.coe_mul, mul_smul, dist_smul]; exact hγ

/-- Right $\Gamma$-invariance of `hypLatticeCount`. -/
@[simp, grind =]
theorem hypLatticeCount_smul_right (Γ : Subgroup (OrthochronousLorentz (HypVec m)))
    (r : ℝ) {g : OrthochronousLorentz (HypVec m)} (hg : g ∈ Γ) (z w : HypSpace m) :
    hypLatticeCount Γ r z (g • w) = hypLatticeCount Γ r z w := by
  rw [hypLatticeCount_comm, hypLatticeCount_smul_left Γ r hg w z, hypLatticeCount_comm]

/-- Left $\Gamma$-invariance of `hypLatticeCountX`. -/
@[simp, grind =]
theorem hypLatticeCountX_smul_left (Γ : Subgroup (OrthochronousLorentz (HypVec m)))
    (X : ℝ) {g : OrthochronousLorentz (HypVec m)} (hg : g ∈ Γ) (z w : HypSpace m) :
    hypLatticeCountX Γ X (g • z) w = hypLatticeCountX Γ X z w :=
  hypLatticeCount_smul_left Γ (Real.arcosh (X / 2)) hg z w

/-- Right $\Gamma$-invariance of `hypLatticeCountX`. -/
@[simp, grind =]
theorem hypLatticeCountX_smul_right (Γ : Subgroup (OrthochronousLorentz (HypVec m)))
    (X : ℝ) {g : OrthochronousLorentz (HypVec m)} (hg : g ∈ Γ) (z w : HypSpace m) :
    hypLatticeCountX Γ X z (g • w) = hypLatticeCountX Γ X z w :=
  hypLatticeCount_smul_right Γ (Real.arcosh (X / 2)) hg z w

/-- Exact automorphic kernel sum identity: for any discrete subgroup `Γ` and `2 ≤ X`,
`(hypLatticeCountX Γ X z w : ℝ) = ∑' γ : Γ, hypBallIndicator X (hypPointPair z (γ.1 • w))`. -/
theorem hypLatticeCountX_eq_tsum_hypBallIndicator
    (Γ : Subgroup (OrthochronousLorentz (HypVec m))) [DiscreteTopology Γ]
    {X : ℝ} (hX : 2 ≤ X) (z w : HypSpace m) :
    (hypLatticeCountX Γ X z w : ℝ) =
      ∑' γ : Γ, hypBallIndicator X (hypPointPair z (γ.1 • w)) := by
  have hS_fin : {γ : Γ | dist z (γ.1 • w) ≤ Real.arcosh (X / 2)}.Finite :=
    finite_hypLattice_ball Γ (Real.arcosh (X / 2)) z w
  rw [tsum_eq_sum (s := hS_fin.toFinset) fun γ hγ ↦ ?_]
  · have hone : ∀ γ ∈ hS_fin.toFinset, hypBallIndicator X (hypPointPair z (γ.1 • w)) = 1 :=
      fun γ hγ ↦ (hypBallIndicator_hypPointPair_eq_one_iff hX z (γ.1 • w)).mpr
        (hS_fin.mem_toFinset.mp hγ)
    rw [Finset.sum_congr rfl hone, Finset.sum_const, nsmul_eq_mul, mul_one,
      hypLatticeCountX_def, hypLatticeCount_def, Set.ncard_eq_toFinset_card _ hS_fin]
  · exact (hypBallIndicator_hypPointPair_eq_zero_iff hX z (γ.1 • w)).mpr
      (lt_of_not_ge (by simpa [Set.Finite.mem_toFinset] using hγ))

namespace ClosedHypManifold

/-- Ball finiteness specialized to the holonomy lattice of a closed hyperbolic manifold. -/
theorem finite_ball (M : ClosedHypManifold m) (r : ℝ) (z w : HypSpace m) :
    {γ : M.subgroup | dist z (γ.1 • w) ≤ r}.Finite :=
  finite_hypLattice_ball M.subgroup r z w

/-- Lattice counting function $N_{\Gamma, r}(z, w)$ for a closed hyperbolic manifold `M`. -/
@[expose] noncomputable def latticeCount (M : ClosedHypManifold m) (r : ℝ) (z w : HypSpace m) :
    ℕ :=
  hypLatticeCount M.subgroup r z w

theorem latticeCount_def (M : ClosedHypManifold m) (r : ℝ) (z w : HypSpace m) :
    ClosedHypManifold.latticeCount M r z w = hypLatticeCount M.subgroup r z w := rfl

/-- Lattice counting function $N_\Gamma(X; z, w)$ in the $X = 2 \cosh r$ parametrization for a
closed hyperbolic manifold `M`. -/
@[expose] noncomputable def latticeCountX (M : ClosedHypManifold m) (X : ℝ) (z w : HypSpace m) :
    ℕ :=
  hypLatticeCountX M.subgroup X z w

theorem latticeCountX_def (M : ClosedHypManifold m) (X : ℝ) (z w : HypSpace m) :
    ClosedHypManifold.latticeCountX M X z w = hypLatticeCountX M.subgroup X z w := rfl

theorem latticeCount_mono (M : ClosedHypManifold m) {r₁ r₂ : ℝ} (h₁₂ : r₁ ≤ r₂)
    (z w : HypSpace m) :
    ClosedHypManifold.latticeCount M r₁ z w ≤ ClosedHypManifold.latticeCount M r₂ z w :=
  hypLatticeCount_mono M.subgroup h₁₂ z w

theorem latticeCountX_mono (M : ClosedHypManifold m) {X₁ X₂ : ℝ} (hX₁ : 2 ≤ X₁) (h₁₂ : X₁ ≤ X₂)
    (z w : HypSpace m) :
    ClosedHypManifold.latticeCountX M X₁ z w ≤ ClosedHypManifold.latticeCountX M X₂ z w :=
  hypLatticeCountX_mono M.subgroup hX₁ h₁₂ z w

theorem latticeCount_comm (M : ClosedHypManifold m) (r : ℝ) (z w : HypSpace m) :
    ClosedHypManifold.latticeCount M r z w = ClosedHypManifold.latticeCount M r w z :=
  hypLatticeCount_comm M.subgroup r z w

theorem latticeCountX_comm (M : ClosedHypManifold m) (X : ℝ) (z w : HypSpace m) :
    ClosedHypManifold.latticeCountX M X z w = ClosedHypManifold.latticeCountX M X w z :=
  hypLatticeCountX_comm M.subgroup X z w

@[simp, grind =]
theorem latticeCount_smul_left (M : ClosedHypManifold m) (r : ℝ)
    {g : OrthochronousLorentz (HypVec m)} (hg : g ∈ M.subgroup) (z w : HypSpace m) :
    ClosedHypManifold.latticeCount M r (g • z) w = ClosedHypManifold.latticeCount M r z w :=
  hypLatticeCount_smul_left M.subgroup r hg z w

@[simp, grind =]
theorem latticeCount_smul_right (M : ClosedHypManifold m) (r : ℝ)
    {g : OrthochronousLorentz (HypVec m)} (hg : g ∈ M.subgroup) (z w : HypSpace m) :
    ClosedHypManifold.latticeCount M r z (g • w) = ClosedHypManifold.latticeCount M r z w :=
  hypLatticeCount_smul_right M.subgroup r hg z w

@[simp, grind =]
theorem latticeCountX_smul_left (M : ClosedHypManifold m) (X : ℝ)
    {g : OrthochronousLorentz (HypVec m)} (hg : g ∈ M.subgroup) (z w : HypSpace m) :
    ClosedHypManifold.latticeCountX M X (g • z) w = ClosedHypManifold.latticeCountX M X z w :=
  hypLatticeCountX_smul_left M.subgroup X hg z w

@[simp, grind =]
theorem latticeCountX_smul_right (M : ClosedHypManifold m) (X : ℝ)
    {g : OrthochronousLorentz (HypVec m)} (hg : g ∈ M.subgroup) (z w : HypSpace m) :
    ClosedHypManifold.latticeCountX M X z (g • w) = ClosedHypManifold.latticeCountX M X z w :=
  hypLatticeCountX_smul_right M.subgroup X hg z w

/-- Exact automorphic kernel sum identity specialized to `ClosedHypManifold`. -/
theorem latticeCountX_eq_tsum_hypBallIndicator (M : ClosedHypManifold m) {X : ℝ} (hX : 2 ≤ X)
    (z w : HypSpace m) :
    (ClosedHypManifold.latticeCountX M X z w : ℝ) =
      ∑' γ : M.subgroup, hypBallIndicator X (hypPointPair z (γ.1 • w)) :=
  hypLatticeCountX_eq_tsum_hypBallIndicator M.subgroup hX z w

end ClosedHypManifold

end HypLatticeCount

/-! ### 5. Triangle-Inequality Sandwich for Radial Mollification -/

section RadialMollification

section NoOpens
variable {m : ℕ} {_m₀ : MeasurableSpace (HypSpace m)}

/-- Mollified radial ball kernel $\int_{\mathbb{H}^{m+1}} \mathbf{1}_{d(z, y) \le r} \varphi(y, w)
\, d\mu(y)$ obtained by convolving a ball indicator of radius $r$ with a kernel $\varphi$. -/
@[expose] noncomputable def hypMollifiedBallKernel (μ : Measure (HypSpace m))
    (φ : HypSpace m → HypSpace m → ℝ) (r : ℝ) (z w : HypSpace m) : ℝ :=
  ∫ y, (if dist z y ≤ r then (1 : ℝ) else 0) * φ y w ∂μ

theorem hypMollifiedBallKernel_def (μ : Measure (HypSpace m))
    (φ : HypSpace m → HypSpace m → ℝ) (r : ℝ) (z w : HypSpace m) :
    hypMollifiedBallKernel μ φ r z w =
      ∫ y, (if dist z y ≤ r then (1 : ℝ) else 0) * φ y w ∂μ := rfl

/-- Nonnegativity of `hypMollifiedBallKernel` when the mollifying kernel `φ` is nonnegative. -/
theorem hypMollifiedBallKernel_nonneg (μ : Measure (HypSpace m))
    {φ : HypSpace m → HypSpace m → ℝ} {r : ℝ} {z w : HypSpace m}
    (hφ_nn : ∀ y : HypSpace m, 0 ≤ φ y w) :
    0 ≤ hypMollifiedBallKernel μ φ r z w := by
  rw [hypMollifiedBallKernel_def]
  exact integral_nonneg fun y ↦ mul_nonneg (by split_ifs <;> norm_num) (hφ_nn y)

/-- Support bound for `hypMollifiedBallKernel`: if `φ y w = 0` for `δ < dist y w` and
`r + δ < dist z w`, then `hypMollifiedBallKernel μ φ r z w = 0`. -/
theorem hypMollifiedBallKernel_eq_zero_of_lt (μ : Measure (HypSpace m))
    {φ : HypSpace m → HypSpace m → ℝ} {r δ : ℝ} {z w : HypSpace m}
    (hφ_supp : ∀ y : HypSpace m, δ < dist y w → φ y w = 0)
    (hdist : r + δ < dist z w) :
    hypMollifiedBallKernel μ φ r z w = 0 := by
  rw [hypMollifiedBallKernel_def]
  have hzero : (fun y : HypSpace m ↦ (if dist z y ≤ r then (1 : ℝ) else 0) * φ y w) =
      fun _ ↦ 0 := by
    ext y
    by_cases hy : dist y w ≤ δ
    · have hzy : r < dist z y := by linarith [dist_triangle z y w]
      simp [not_le.mpr hzy]
    · rw [hφ_supp y (not_le.mp hy), mul_zero]
  rw [hzero, integral_zero]

end NoOpens

/-- Under `[OpensMeasurableSpace (HypSpace m)]`, integrability of `y ↦ φ y w` implies
integrability of the ball-restricted integrand `y ↦ (if dist z y ≤ r then 1 else 0) * φ y w`. -/
theorem integrable_hypBallIndicator_mul (m : ℕ) [MeasurableSpace (HypSpace m)]
    [OpensMeasurableSpace (HypSpace m)]
    (μ : Measure (HypSpace m)) {φ : HypSpace m → HypSpace m → ℝ} (r : ℝ) (z w : HypSpace m)
    (hφ_int : Integrable (fun y ↦ φ y w) μ) :
    Integrable (fun y ↦ (if dist z y ≤ r then (1 : ℝ) else 0) * φ y w) μ := by
  have heq : (fun y : HypSpace m ↦ (if dist z y ≤ r then (1 : ℝ) else 0) * φ y w) =
      (Metric.closedBall z r).indicator (fun y ↦ φ y w) := by
    ext y; by_cases hy : dist z y ≤ r <;> simp [hy, Metric.mem_closedBall, dist_comm]
  rw [heq]; exact hφ_int.indicator Metric.isClosed_closedBall.measurableSet

/-- **Pointwise triangle-inequality sandwich** for radial mollification: for `0 ≤ δ ≤ Y`, if `φ` is
nonnegative, supported on `dist y w ≤ δ`, integrable with total mass `1`, and the `(Y - δ)`-ball
restriction is integrable, then
`hypMollifiedBallKernel μ φ (Y - δ) z w ≤ hypBallIndicator (2 * Real.cosh Y) (hypPointPair z w)
≤ hypMollifiedBallKernel μ φ (Y + δ) z w`. -/
theorem hypMollifiedBallKernel_sandwich {m : ℕ} {_m₀ : MeasurableSpace (HypSpace m)}
    (μ : Measure (HypSpace m))
    {φ : HypSpace m → HypSpace m → ℝ} {δ Y : ℝ} (hδ : 0 ≤ δ) (hδY : δ ≤ Y)
    {z w : HypSpace m}
    (hφ_nn : ∀ y : HypSpace m, 0 ≤ φ y w)
    (hφ_supp : ∀ y : HypSpace m, δ < dist y w → φ y w = 0)
    (hφ_int : Integrable (fun y ↦ φ y w) μ)
    (hφ_int1 : ∫ y, φ y w ∂μ = 1)
    (h_ind_int : Integrable (fun y ↦ (if dist z y ≤ Y - δ then (1 : ℝ) else 0) * φ y w) μ) :
    hypMollifiedBallKernel μ φ (Y - δ) z w ≤
        hypBallIndicator (2 * Real.cosh Y) (hypPointPair z w) ∧
      hypBallIndicator (2 * Real.cosh Y) (hypPointPair z w) ≤
        hypMollifiedBallKernel μ φ (Y + δ) z w := by
  rw [hypBallIndicator_two_mul_cosh_hypPointPair (hδ.trans hδY) z w]
  by_cases hzw : dist z w ≤ Y
  · simp only [hzw, ↓reduceIte]
    refine ⟨?_, ?_⟩
    · rw [hypMollifiedBallKernel_def]
      refine (integral_mono h_ind_int hφ_int fun y ↦ ?_).trans_eq hφ_int1
      by_cases hy : dist z y ≤ Y - δ <;> simp [hy, hφ_nn y]
    · have heq : (fun y : HypSpace m ↦ (if dist z y ≤ Y + δ then (1 : ℝ) else 0) * φ y w) =
          fun y ↦ φ y w := by
        ext y
        by_cases hy : dist y w ≤ δ
        · have hzy : dist z y ≤ Y + δ := by
            calc dist z y ≤ dist z w + dist w y := dist_triangle z w y
              _ = dist z w + dist y w := by rw [dist_comm w y]
              _ ≤ Y + δ := add_le_add hzw hy
          simp [hzy]
        · rw [hφ_supp y (not_le.mp hy), mul_zero]
      rw [hypMollifiedBallKernel_def, heq, hφ_int1]
  · simp only [hzw, ↓reduceIte]
    exact ⟨(hypMollifiedBallKernel_eq_zero_of_lt μ hφ_supp (by linarith [not_le.mp hzw])).le,
      hypMollifiedBallKernel_nonneg μ hφ_nn⟩

private lemma summable_hypMollifiedBallKernel {m : ℕ} {_m₀ : MeasurableSpace (HypSpace m)}
    (μ : Measure (HypSpace m))
    (Γ : Subgroup (OrthochronousLorentz (HypVec m))) [DiscreteTopology Γ]
    {φ : HypSpace m → HypSpace m → ℝ} {r δ : ℝ} (z w : HypSpace m)
    (hφ_supp : ∀ y w' : HypSpace m, δ < dist y w' → φ y w' = 0) :
    Summable (fun γ : Γ ↦ hypMollifiedBallKernel μ φ r z (γ.1 • w)) :=
  summable_of_ne_finset_zero (s := (finite_hypLattice_ball Γ (r + δ) z w).toFinset) fun γ hγ ↦
    hypMollifiedBallKernel_eq_zero_of_lt μ (fun y hy ↦ hφ_supp y (γ.1 • w) hy)
      (not_le.mp (by simpa [Set.Finite.mem_toFinset] using hγ))

/-- **Automorphic kernel sandwich** for radial mollification over any discrete subgroup
`Γ ≤ OrthochronousLorentz (HypVec m)`. -/
theorem tsum_hypMollifiedBallKernel_sandwich (m : ℕ) [MeasurableSpace (HypSpace m)]
    [OpensMeasurableSpace (HypSpace m)]
    (μ : Measure (HypSpace m)) (Γ : Subgroup (OrthochronousLorentz (HypVec m)))
    [DiscreteTopology Γ] {φ : HypSpace m → HypSpace m → ℝ} {δ Y : ℝ}
    (hδ : 0 ≤ δ) (hδY : δ ≤ Y) (z w : HypSpace m)
    (hφ_nn : ∀ y w' : HypSpace m, 0 ≤ φ y w')
    (hφ_supp : ∀ y w' : HypSpace m, δ < dist y w' → φ y w' = 0)
    (hφ_int : ∀ w' : HypSpace m, Integrable (fun y ↦ φ y w') μ)
    (hφ_int1 : ∀ w' : HypSpace m, ∫ y, φ y w' ∂μ = 1) :
    ∑' γ : Γ, hypMollifiedBallKernel μ φ (Y - δ) z (γ.1 • w) ≤
        (hypLatticeCountX Γ (2 * Real.cosh Y) z w : ℝ) ∧
      (hypLatticeCountX Γ (2 * Real.cosh Y) z w : ℝ) ≤
        ∑' γ : Γ, hypMollifiedBallKernel μ φ (Y + δ) z (γ.1 • w) := by
  have hY : 0 ≤ Y := hδ.trans hδY
  rw [hypLatticeCountX_eq_tsum_hypBallIndicator Γ (by linarith [Real.one_le_cosh Y]) z w]
  have hpw : ∀ γ : Γ,
      hypMollifiedBallKernel μ φ (Y - δ) z (γ.1 • w) ≤
          hypBallIndicator (2 * Real.cosh Y) (hypPointPair z (γ.1 • w)) ∧
        hypBallIndicator (2 * Real.cosh Y) (hypPointPair z (γ.1 • w)) ≤
          hypMollifiedBallKernel μ φ (Y + δ) z (γ.1 • w) := fun γ ↦
    hypMollifiedBallKernel_sandwich μ hδ hδY (fun y ↦ hφ_nn y (γ.1 • w))
      (fun y hy ↦ hφ_supp y (γ.1 • w) hy) (hφ_int (γ.1 • w)) (hφ_int1 (γ.1 • w))
      (integrable_hypBallIndicator_mul m μ (Y - δ) z (γ.1 • w) (hφ_int (γ.1 • w)))
  have hsum_lo := summable_hypMollifiedBallKernel μ Γ z w (r := Y - δ) hφ_supp
  have hsum_hi := summable_hypMollifiedBallKernel μ Γ z w (r := Y + δ) hφ_supp
  have hsum_mid :
      Summable (fun γ : Γ ↦ hypBallIndicator (2 * Real.cosh Y) (hypPointPair z (γ.1 • w))) :=
    summable_of_ne_finset_zero (s := (finite_hypLattice_ball Γ Y z w).toFinset) fun γ hγ ↦ by
      have hnot : ¬ dist z (γ.1 • w) ≤ Y := by simpa [Set.Finite.mem_toFinset] using hγ
      rw [hypBallIndicator_two_mul_cosh_hypPointPair hY]; simp [hnot]
  exact ⟨hsum_lo.tsum_le_tsum (fun γ ↦ (hpw γ).1) hsum_mid,
    hsum_mid.tsum_le_tsum (fun γ ↦ (hpw γ).2) hsum_hi⟩

/-- Automorphic kernel sandwich specialized to a closed hyperbolic manifold
`M : ClosedHypManifold m`. -/
theorem ClosedHypManifold.tsum_mollifiedBallKernel_sandwich (m : ℕ) [MeasurableSpace (HypSpace m)]
    [OpensMeasurableSpace (HypSpace m)]
    (μ : Measure (HypSpace m)) (M : ClosedHypManifold m)
    {φ : HypSpace m → HypSpace m → ℝ} {δ Y : ℝ}
    (hδ : 0 ≤ δ) (hδY : δ ≤ Y) (z w : HypSpace m)
    (hφ_nn : ∀ y w' : HypSpace m, 0 ≤ φ y w')
    (hφ_supp : ∀ y w' : HypSpace m, δ < dist y w' → φ y w' = 0)
    (hφ_int : ∀ w' : HypSpace m, Integrable (fun y ↦ φ y w') μ)
    (hφ_int1 : ∀ w' : HypSpace m, ∫ y, φ y w' ∂μ = 1) :
    ∑' γ : M.subgroup, hypMollifiedBallKernel μ φ (Y - δ) z (γ.1 • w) ≤
        (ClosedHypManifold.latticeCountX M (2 * Real.cosh Y) z w : ℝ) ∧
      (ClosedHypManifold.latticeCountX M (2 * Real.cosh Y) z w : ℝ) ≤
        ∑' γ : M.subgroup, hypMollifiedBallKernel μ φ (Y + δ) z (γ.1 • w) :=
  tsum_hypMollifiedBallKernel_sandwich m μ M.subgroup hδ hδY z w hφ_nn hφ_supp hφ_int hφ_int1

end RadialMollification

/-! ### 6. Nontrivial Witnesses -/

section Witnesses

private lemma dist_origin_lorentzBoost_smul (m : ℕ) (t : ℝ) :
    dist (HyperboloidSpace.origin : HypSpace m)
      (lorentzBoost (E := EuclideanSpace ℝ (Fin m)) t •
        (HyperboloidSpace.origin : HypSpace m)) = |t| := by
  refine Real.cosh_injOn (Set.mem_Ici.mpr dist_nonneg) (Set.mem_Ici.mpr (abs_nonneg t)) ?_
  rw [HyperboloidSpace.cosh_dist, HyperboloidSpace.val_origin, HyperboloidSpace.toHyperboloid_smul,
    OrthochronousLorentz.coe_smul_hyperboloid, HyperboloidSpace.val_origin,
    lorentzBoost_apply_base, lorentzForm_apply]
  simp [Real.cosh_abs]

private lemma lorentzBoost_zpow_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (t : ℝ) (k : ℤ) : lorentzBoost (E := E) t ^ k = lorentzBoost (E := E) ((k : ℝ) * t) := by
  cases k with
  | ofNat n => simpa only [Int.ofNat_eq_natCast, zpow_natCast, Int.cast_natCast] using
      lorentzBoost_pow (E := E) t n
  | negSucc n =>
    rw [zpow_negSucc, lorentzBoost_pow, lorentzBoost_inv]
    congr 1; simp only [Int.cast_negSucc, Nat.cast_add, Nat.cast_one]; ring

private lemma lorentzBoost_injective_zero :
    Function.Injective (lorentzBoost (E := EuclideanSpace ℝ (Fin 0))) := fun _ _ hst ↦
  Real.sinh_injective (by
    simpa only [lorentzBoost_apply_base, WithLp.toLp_snd] using
      congrArg (fun g : OrthochronousLorentz (HypVec 0) ↦ (g (1, 0)).2.snd) hst)

private lemma one_lt_cosh_of_pos {t : ℝ} (ht : 0 < t) : 1 < Real.cosh t := by
  simpa [Real.cosh_zero] using
    Real.cosh_strictMonoOn (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht.le) ht

/-- Positive and negative `hypPointPair` witness on `HypSpace 0`: vanishes on the diagonal
and takes the strictly positive value `(Real.cosh 1 - 1) / 2` on distinct points. -/
private theorem hypPointPair_witness_zero :
    let o : HypSpace 0 := HyperboloidSpace.origin
    let p : HypSpace 0 := lorentzBoost (E := EuclideanSpace ℝ (Fin 0)) 1 • o
    o ≠ p ∧ hypPointPair o o = 0 ∧ 0 < hypPointPair o p ∧
      hypPointPair o p = (Real.cosh 1 - 1) / 2 := by
  intro o p
  have hd : dist o p = 1 := by simpa [o, p] using dist_origin_lorentzBoost_smul 0 1
  have hne : o ≠ p := fun heq ↦ by rw [heq, dist_self] at hd; norm_num at hd
  have hval : hypPointPair o p = (Real.cosh 1 - 1) / 2 := by rw [hypPointPair_def, hd]
  exact ⟨hne, hypPointPair_self o, by rw [hval]; linarith [one_lt_cosh_of_pos zero_lt_one], hval⟩

/-- Positive and negative `hypPointPair` witness on `HypSpace 1`: vanishes on the diagonal
and is strictly positive on distinct points. -/
private theorem hypPointPair_witness_one :
    let o : HypSpace 1 := HyperboloidSpace.origin
    let p : HypSpace 1 := lorentzBoost (E := EuclideanSpace ℝ (Fin 1)) 1 • o
    o ≠ p ∧ hypPointPair o o = 0 ∧ 0 < hypPointPair o p := by
  intro o p
  have hd : dist o p = 1 := by simpa [o, p] using dist_origin_lorentzBoost_smul 1 1
  have hne : o ≠ p := fun heq ↦ by rw [heq, dist_self] at hd; norm_num at hd
  exact ⟨hne, hypPointPair_self o, by
    rw [hypPointPair_def, hd]; linarith [one_lt_cosh_of_pos zero_lt_one]⟩

/-- Positive and negative `hypBallVol`, `hypBallIndicator`, and `hypMollifierKernel` witnesses. -/
private theorem hypBallVol_and_kernel_witnesses :
    let o : HypSpace 1 := HyperboloidSpace.origin
    let p : HypSpace 1 := lorentzBoost (E := EuclideanSpace ℝ (Fin 1)) 2 • o
    hypBallVol 2 0 = 0 ∧ 0 < hypBallVol 2 1 ∧
      hypBallIndicator 4 (hypPointPair o o) = 1 ∧
      hypBallIndicator 3 (hypPointPair o p) = 0 ∧
      0 < hypMollifierKernel 2 1 (hypPointPair o o) ∧
      hypMollifierKernel 2 1 (hypPointPair o p) = 0 := by
  intro o p
  have hd : dist o p = 2 := by simpa [o, p] using dist_origin_lorentzBoost_smul 1 2
  have hvol_pos : 0 < hypBallVol 2 1 := hypBallVol_pos (by decide) zero_lt_one
  have hind1 : hypBallIndicator 4 (hypPointPair o o) = 1 := by
    rw [hypPointPair_self, hypBallIndicator_eq_one_iff]; norm_num
  have hind0 : hypBallIndicator 3 (hypPointPair o p) = 0 := by
    rw [hypBallIndicator_hypPointPair_eq_zero_iff (by norm_num : (2 : ℝ) ≤ 3), hd]
    have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have he2 : (4 : ℝ) ≤ Real.exp 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
    have hcosh2 : (2 : ℝ) < Real.cosh 2 := by rw [Real.cosh_eq]; linarith [Real.exp_pos (-2 : ℝ)]
    have hcosh_lt : Real.cosh (Real.arcosh (3 / 2 : ℝ)) < Real.cosh 2 := by
      rw [Real.cosh_arcosh (by norm_num)]; linarith
    by_contra hle
    have hge : Real.cosh 2 ≤ Real.cosh (Real.arcosh (3 / 2 : ℝ)) :=
      Real.cosh_le_cosh.mpr (by
        rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
          abs_of_nonneg (Real.arcosh_nonneg (by norm_num : (1 : ℝ) ≤ 3 / 2))]
        exact not_lt.mp hle)
    linarith
  have hmoll_pos : 0 < hypMollifierKernel 2 1 (hypPointPair o o) := by
    rw [hypMollifierKernel_hypPointPair_eq 2 zero_le_one, dist_self]; simp [hvol_pos]
  exact ⟨hypBallVol_zero 2, hvol_pos, hind1, hind0, hmoll_pos,
    hypMollifierKernel_hypPointPair_eq_zero_of_lt 2 zero_le_one (by rw [hd]; norm_num)⟩

/-- Concrete lattice-counting witnesses on `circleManifold L hL` (`0 < L`):
the count vanishes for `r < 0`, equals `1` at `r = 0`, equals `3` at `r = L` (and in `X`),
and is strictly increasing in `r`. -/
private theorem circleManifold_latticeCount_witness (L : ℝ) (hL : 0 < L) :
    let M := circleManifold L hL
    let o : HypSpace 0 := HyperboloidSpace.origin
    ClosedHypManifold.latticeCount M (-1) o o = 0 ∧
      ClosedHypManifold.latticeCount M 0 o o = 1 ∧
      ClosedHypManifold.latticeCount M L o o = 3 ∧
      ClosedHypManifold.latticeCountX M (2 * Real.cosh L) o o = 3 ∧
      ClosedHypManifold.latticeCount M 0 o o < ClosedHypManifold.latticeCount M L o o := by
  intro M o
  let g₀ : OrthochronousLorentz (HypVec 0) :=
    lorentzBoostSO (E := EuclideanSpace ℝ (Fin 0)) L
  have hmem_iff : ∀ γ : M.subgroup, ∃ k : ℤ, γ.1 = lorentzBoost ((k : ℝ) * L) := by
    intro ⟨γ, hγ⟩; obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hγ
    exact ⟨k, by dsimp only; rw [coe_lorentzBoostSO, lorentzBoost_zpow_zero]⟩
  have hdist_k : ∀ k : ℤ,
      dist o (lorentzBoost (E := EuclideanSpace ℝ (Fin 0)) ((k : ℝ) * L) • o) =
        |(k : ℝ)| * L := fun k ↦ by
    rw [dist_origin_lorentzBoost_smul, abs_mul, abs_of_pos hL]
  have hcount_neg : ClosedHypManifold.latticeCount M (-1) o o = 0 :=
    hypLatticeCount_of_neg M.subgroup (by norm_num) o o
  have hcount_zero : ClosedHypManifold.latticeCount M 0 o o = 1 := by
    rw [ClosedHypManifold.latticeCount_def, hypLatticeCount_def]
    have hset : {γ : M.subgroup | dist o (γ.1 • o) ≤ 0} = {1} := by
      ext γ; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      refine ⟨fun hle ↦ ?_, fun h ↦ by subst h; simp⟩
      obtain ⟨k, hk⟩ := hmem_iff γ; rw [hk, hdist_k] at hle
      have hk0 : k = 0 := by
        by_contra hkne
        have hpos : 0 < |(k : ℝ)| * L := mul_pos (abs_pos.mpr (Int.cast_ne_zero.mpr hkne)) hL
        linarith
      subst hk0; exact Subtype.ext (by rw [hk]; simp [lorentzBoost_zero])
    rw [hset, Set.ncard_singleton]
  have hcount_L : ClosedHypManifold.latticeCount M L o o = 3 := by
    rw [ClosedHypManifold.latticeCount_def, hypLatticeCount_def]
    let f : ℤ → M.subgroup := fun k ↦ ⟨g₀ ^ k, Subgroup.zpow_mem_zpowers g₀ k⟩
    have hf_inj : Function.Injective f := fun k₁ k₂ heq ↦ by
      have h1 : (g₀ : OrthochronousLorentz (HypVec 0)) ^ k₁ =
          (g₀ : OrthochronousLorentz (HypVec 0)) ^ k₂ := congrArg Subtype.val heq
      simp only [g₀, coe_lorentzBoostSO, lorentzBoost_zpow_zero] at h1
      exact Int.cast_inj.mp (mul_right_cancel₀ hL.ne' (lorentzBoost_injective_zero h1))
    have hf_dist : ∀ k : ℤ, dist o ((f k).1 • o) = |(k : ℝ)| * L := fun k ↦ by
      have hg : (f k).1 = lorentzBoost ((k : ℝ) * L) := by
        change g₀ ^ k = _; simp [g₀, coe_lorentzBoostSO, lorentzBoost_zpow_zero]
      rw [hg, hdist_k]
    have hset : {γ : M.subgroup | dist o (γ.1 • o) ≤ L} = f '' ({-1, 0, 1} : Set ℤ) := by
      ext γ
      simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · intro hle
        obtain ⟨k, hk⟩ := hmem_iff γ
        have hk_eq : f k = γ := Subtype.ext (by
          change g₀ ^ k = γ.1; simp [g₀, coe_lorentzBoostSO, lorentzBoost_zpow_zero, ← hk])
        rw [hk, hdist_k] at hle
        have hle1 : |(k : ℝ)| ≤ 1 := by
          by_contra hgt
          have h2 : L < |(k : ℝ)| * L := lt_mul_of_one_lt_left hL (not_le.mp hgt)
          linarith
        rcases abs_le.mp (by exact_mod_cast hle1 : |k| ≤ 1) with ⟨h1, h2⟩
        exact ⟨k, by omega, hk_eq⟩
      · rintro ⟨k, hk | hk | hk, rfl⟩ <;> rw [hf_dist, hk] <;> simp [hL.le]
    rw [hset, Set.ncard_image_of_injective _ hf_inj]
    norm_num [Set.ncard_insert_of_notMem]
  have hcount_X : ClosedHypManifold.latticeCountX M (2 * Real.cosh L) o o = 3 := by
    rw [ClosedHypManifold.latticeCountX_def, hypLatticeCountX_def,
      mul_div_cancel_left₀ _ two_ne_zero, Real.arcosh_cosh hL.le,
      ← ClosedHypManifold.latticeCount_def]
    exact hcount_L
  exact ⟨hcount_neg, hcount_zero, hcount_L, hcount_X, by omega⟩

end Witnesses

end PaperLib.HyperbolicLattice

end
