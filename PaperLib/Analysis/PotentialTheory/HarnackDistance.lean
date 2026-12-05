/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic

import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.InnerProductSpace.Harmonic.Dilation
import TauCeti.Analysis.InnerProductSpace.Harmonic.Isometry
import TauCeti.Analysis.PDE.Harnack.Basic
import TauCeti.Analysis.PDE.Harnack.Planar

/-!
# Harnack's Inequality and Harnack Distance on Domains

This module develops quantitative ball and planar-disk Harnack inequalities, compact-set and
two-point Harnack inequalities on open preconnected domains in finite-dimensional real inner product
spaces, the zero--positivity dichotomy for nonnegative harmonic functions, and the theory of the
Harnack distance $d_D(z, w)$ and logarithmic Harnack pseudometric $\rho_D(z, w) = \log d_D(z, w)$,
proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.PotentialTheory.admissibleHarnackConstants`: the set $\mathcal{H}_D(z, w)$ of
  positive constants $d > 0$ satisfying $d^{-1} h(w) \le h(z) \le d\, h(w)$ for all positive
  harmonic functions $h$ on $D$.
* `PaperLib.PotentialTheory.harnackDist`: the Harnack distance
  $d_D(z, w) = \inf \mathcal{H}_D(z, w)$ on $D \subseteq E$.
* `PaperLib.PotentialTheory.logHarnackDist`: the logarithmic Harnack pseudometric
  $\rho_D(z, w) = \log d_D(z, w)$.
* `PaperLib.PotentialTheory.harnackRatioSet`: the ratio set
  $\mathcal{R}_D(z, w) = \{\max(h(z)/h(w), h(w)/h(z)) : h \text{ harmonic, } h > 0 \text{ on } D\}$.

## Main results

* `PaperLib.PotentialTheory.harnack_ball_le`, `PaperLib.PotentialTheory.harnack_complex_ball`:
  quantitative Harnack inequalities on Euclidean balls in arbitrary finite dimension and on planar
  complex disks.
* `PaperLib.PotentialTheory.local_harnack_comparison`,
  `PaperLib.PotentialTheory.local_harnack_two_pow`: two-sided local Harnack comparisons on
  $B(y, R/4)$ when $B(y, R) \subseteq D$.
* `PaperLib.PotentialTheory.harnack_isCompact`, `PaperLib.PotentialTheory.harnack_two_point`:
  compact-set and two-point Harnack inequalities on open preconnected domains.
* `PaperLib.PotentialTheory.eqOn_zero_of_harmonicOnNhd_nonneg_of_eq_zero`,
  `PaperLib.PotentialTheory.harmonicOnNhd_nonneg_eq_zero_or_pos`: zero--positivity dichotomy for
  nonnegative harmonic functions on open preconnected sets.
* `PaperLib.PotentialTheory.one_le_of_mem_admissibleHarnackConstants`,
  `PaperLib.PotentialTheory.nonempty_admissibleHarnackConstants`,
  `PaperLib.PotentialTheory.mem_admissibleHarnackConstants_iff_nonneg`,
  `PaperLib.PotentialTheory.mem_admissibleHarnackConstants_iff_mul`: structural properties of
  $\mathcal{H}_D(z, w)$ and equivalence between positive and nonnegative harmonic test functions.
* `PaperLib.PotentialTheory.one_le_harnackDist`,
  `PaperLib.PotentialTheory.harnackDist_mem_admissibleHarnackConstants`,
  `PaperLib.PotentialTheory.harnackDist_ineq_of_nonneg`,
  `PaperLib.PotentialTheory.harnackDist_le_iff`,
  `PaperLib.PotentialTheory.harnackDist_eq_sSup_harnackRatioSet`: attainment of the infimum,
  membership characterization, and supremum formula for $d_D(z, w)$.
* `PaperLib.PotentialTheory.harnackDist_self`, `PaperLib.PotentialTheory.harnackDist_comm`,
  `PaperLib.PotentialTheory.harnackDist_mul_triangle`,
  `PaperLib.PotentialTheory.logHarnackDist_nonneg`,
  `PaperLib.PotentialTheory.logHarnackDist_self`,
  `PaperLib.PotentialTheory.logHarnackDist_comm`,
  `PaperLib.PotentialTheory.logHarnackDist_triangle`,
  `PaperLib.PotentialTheory.harnackDist_anti_domain`,
  `PaperLib.PotentialTheory.logHarnackDist_anti_domain`: metric-like axioms for $d_D$,
  pseudometric axioms for $\rho_D$, and domain monotonicity.
* `PaperLib.PotentialTheory.harnackDist_le_of_mem_ball_quarter`,
  `PaperLib.PotentialTheory.tendsto_harnackDist_left`,
  `PaperLib.PotentialTheory.continuousOn_harnackDist`,
  `PaperLib.PotentialTheory.continuousOn_logHarnackDist`: local oscillation estimate and joint
  continuity on $D \times D$.
* `PaperLib.PotentialTheory.harnackDist_image_add_right`,
  `PaperLib.PotentialTheory.harnackDist_smul`,
  `PaperLib.PotentialTheory.harnackDist_linearIsometryEquiv`,
  `PaperLib.PotentialTheory.harnackDist_complex_affine`: translation, dilation, linear-isometry,
  and complex-affine invariance of Harnack distance.
* `PaperLib.PotentialTheory.eq_of_harmonicOnNhd_univ_bddBelow`,
  `PaperLib.PotentialTheory.harnackDist_univ`,
  `PaperLib.PotentialTheory.logHarnackDist_univ`,
  `PaperLib.PotentialTheory.harnackDist_complex_ball_center`,
  `PaperLib.PotentialTheory.logHarnackDist_complex_ball_center`: Liouville rigidity, triviality
  on the whole space, and the exact planar disk formula.
* `PaperLib.PotentialTheory.harnackDist_unitDisk_zero_half`,
  `PaperLib.PotentialTheory.harnackDist_ball_two_zero_half`,
  `PaperLib.PotentialTheory.harnackDist_complex_univ_zero_one`,
  `PaperLib.PotentialTheory.admissibleHarnackConstants_two_balls_eq_empty`,
  `PaperLib.PotentialTheory.harnackDist_two_balls_eq_zero`: explicit evaluations and sharpness
  boundary examples.

## References

* T. Ransford, *Potential Theory in the Complex Plane*, Cambridge University Press, 1995, §1.3,
  DOI `10.1017/cbo9780511623776`.
* D. H. Armitage and S. J. Gardiner, *Classical Potential Theory*, Springer London, 2001,
  DOI `10.1007/978-1-4471-0233-5`.
* L. C. Evans, *Partial Differential Equations*, 2nd ed., American Mathematical Society, 2010,
  DOI `10.1090/gsm/019`.
-/

public section

noncomputable section

namespace PaperLib.PotentialTheory

open Filter InnerProductSpace Metric Set Topology

section BallAndDomainHarnack

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Quantitative Euclidean ball Harnack inequality** in arbitrary finite dimension:
if `h` is harmonic on `closedBall y s` and nonnegative on `ball y s`, and `0 < r` with
`r + ‖x - y‖ ≤ s`, then `h x ≤ (s / r) ^ Module.finrank ℝ E * h y`. -/
theorem harnack_ball_le {y x : E} {r s : ℝ} {h : E → ℝ}
    (hh : HarmonicOnNhd h (closedBall y s)) (hnonneg : ∀ z ∈ ball y s, 0 ≤ h z)
    (hr : 0 < r) (hxy : r + ‖x - y‖ ≤ s) :
    h x ≤ (s / r) ^ Module.finrank ℝ E * h y :=
  hh.le_div_pow_mul_of_nonneg hnonneg hr (by simpa [dist_eq_norm] using hxy)

/-- **Sharp planar disk Harnack inequality**: if `h : ℂ → ℝ` is harmonic and nonnegative on
`ball z₀ R`, then for every `z ∈ ball z₀ R`,
`(R - ‖z - z₀‖) / (R + ‖z - z₀‖) * h z₀ ≤ h z ≤ (R + ‖z - z₀‖) / (R - ‖z - z₀‖) * h z₀`. -/
theorem harnack_complex_ball {z₀ z : ℂ} {R : ℝ} {h : ℂ → ℝ}
    (hh : HarmonicOnNhd h (ball z₀ R)) (hnonneg : ∀ ζ ∈ ball z₀ R, 0 ≤ h ζ)
    (hz : z ∈ ball z₀ R) :
    (R - ‖z - z₀‖) / (R + ‖z - z₀‖) * h z₀ ≤ h z ∧
      h z ≤ (R + ‖z - z₀‖) / (R - ‖z - z₀‖) * h z₀ :=
  hh.harnack_inequality_center hnonneg hz

/-- **Two-sided local Harnack comparison** on `ball y (R / 4)` inside `ball y R ⊆ D` for any
nonnegative harmonic function `h` on `D`. -/
theorem local_harnack_comparison {D : Set E} {y x : E} {R : ℝ}
    (hBR : ball y R ⊆ D) (hx : x ∈ ball y (R / 4))
    {h : E → ℝ} (hh : HarmonicOnNhd h D) (hnonneg : ∀ z ∈ D, 0 ≤ h z) :
    ((R / 2 - ‖x - y‖) / (R / 2)) ^ Module.finrank ℝ E * h y ≤ h x ∧
      h x ≤ ((R / 2) / (R / 2 - ‖x - y‖)) ^ Module.finrank ℝ E * h y := by
  have hx_norm : ‖x - y‖ < R / 4 := by simpa [mem_ball, dist_eq_norm] using hx
  have hR_pos : 0 < R := by linarith [norm_nonneg (x - y)]
  set δ : ℝ := ‖x - y‖
  set s : ℝ := R / 2
  set r : ℝ := R / 2 - δ
  have hr_gt : R / 4 < r := by dsimp [r]; linarith
  have hr_pos : 0 < r := by linarith
  have hs_pos : 0 < s := by dsimp [s]; linarith
  have hclosed_y : closedBall y s ⊆ ball y R := closedBall_subset_ball (by dsimp [s]; linarith)
  have hclosed_x : closedBall x s ⊆ ball y R := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    rw [mem_ball, dist_eq_norm]
    calc
      ‖z - y‖ = ‖(z - x) + (x - y)‖ := by abel_nf
      _ ≤ ‖z - x‖ + ‖x - y‖ := norm_add_le _ _
      _ ≤ s + δ := add_le_add hz le_rfl
      _ < R := by dsimp [s, δ]; linarith
  have h_upper : h x ≤ (s / r) ^ Module.finrank ℝ E * h y := by
    apply harnack_ball_le (hh.mono (hclosed_y.trans hBR))
    · intro z hz
      exact hnonneg z (hBR (ball_subset_closedBall.trans hclosed_y hz))
    · exact hr_pos
    · dsimp [r, s, δ]; linarith
  have h_swap : h y ≤ (s / r) ^ Module.finrank ℝ E * h x := by
    apply harnack_ball_le (hh.mono (hclosed_x.trans hBR))
    · intro z hz
      exact hnonneg z (hBR (ball_subset_closedBall.trans hclosed_x hz))
    · exact hr_pos
    · rw [norm_sub_rev]; dsimp [r, s, δ]; linarith
  have h_lower : (r / s) ^ Module.finrank ℝ E * h y ≤ h x := by
    have hmul := mul_le_mul_of_nonneg_left h_swap
      (pow_nonneg (div_nonneg hr_pos.le hs_pos.le) (Module.finrank ℝ E))
    have hcancel : (r / s) ^ Module.finrank ℝ E * (s / r) ^ Module.finrank ℝ E = 1 := by
      rw [← mul_pow]
      have hrs : r / s * (s / r) = 1 := by field_simp [hr_pos.ne', hs_pos.ne']
      rw [hrs, one_pow]
    calc
      (r / s) ^ Module.finrank ℝ E * h y
        ≤ (r / s) ^ Module.finrank ℝ E * ((s / r) ^ Module.finrank ℝ E * h x) := hmul
      _ = ((r / s) ^ Module.finrank ℝ E * (s / r) ^ Module.finrank ℝ E) * h x := by ring
      _ = h x := by rw [hcancel, one_mul]
  exact ⟨h_lower, h_upper⟩

/-- **Local two-power Harnack comparison** on `ball y (R / 4)` inside `ball y R ⊆ D`:
`2⁻¹ ^ n * h y ≤ h x ≤ 2 ^ n * h y`, where `n = Module.finrank ℝ E`. -/
theorem local_harnack_two_pow {D : Set E} {y x : E} {R : ℝ}
    (hBR : ball y R ⊆ D) (hx : x ∈ ball y (R / 4))
    {h : E → ℝ} (hh : HarmonicOnNhd h D) (hnonneg : ∀ z ∈ D, 0 ≤ h z) :
    (2 : ℝ)⁻¹ ^ Module.finrank ℝ E * h y ≤ h x ∧
      h x ≤ (2 : ℝ) ^ Module.finrank ℝ E * h y := by
  have hx_norm : ‖x - y‖ < R / 4 := by simpa [mem_ball, dist_eq_norm] using hx
  have hR_pos : 0 < R := by linarith [norm_nonneg (x - y)]
  have hden_pos : 0 < R / 2 - ‖x - y‖ := by linarith
  have hs_pos : 0 < R / 2 := by linarith
  have h_comp := local_harnack_comparison hBR hx hh hnonneg
  have hy_nonneg : 0 ≤ h y := hnonneg y (hBR (mem_ball_self hR_pos))
  have h_ratio_le : (R / 2) / (R / 2 - ‖x - y‖) ≤ 2 := by
    rw [div_le_iff₀ hden_pos]
    linarith
  have h_inv_le : (2 : ℝ)⁻¹ ≤ (R / 2 - ‖x - y‖) / (R / 2) := by
    rw [le_div_iff₀ hs_pos]
    linarith
  have h_pow_le :
      ((R / 2) / (R / 2 - ‖x - y‖)) ^ Module.finrank ℝ E ≤ (2 : ℝ) ^ Module.finrank ℝ E :=
    pow_le_pow_left₀ (div_nonneg hs_pos.le hden_pos.le) h_ratio_le _
  have h_inv_pow_le :
      (2 : ℝ)⁻¹ ^ Module.finrank ℝ E ≤ ((R / 2 - ‖x - y‖) / (R / 2)) ^ Module.finrank ℝ E :=
    pow_le_pow_left₀ (by positivity) h_inv_le _
  refine ⟨?_, ?_⟩
  · exact le_trans (mul_le_mul_of_nonneg_right h_inv_pow_le hy_nonneg) h_comp.1
  · exact le_trans h_comp.2 (mul_le_mul_of_nonneg_right h_pow_le hy_nonneg)

/-- **Harnack's inequality on compact subsets of an open preconnected set**:
for every compact `K ⊆ D`, there exists `C ≥ 1` such that `C⁻¹ * h y ≤ h x ≤ C * h y` for all
nonnegative harmonic functions `h` on `D` and all `x, y ∈ K`. -/
theorem harnack_isCompact {D K : Set E} (hD : IsOpen D) (hDc : IsPreconnected D)
    (hK : IsCompact K) (hKD : K ⊆ D) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {h : E → ℝ}, HarmonicOnNhd h D → (∀ z ∈ D, 0 ≤ h z) →
        ∀ x ∈ K, ∀ y ∈ K, C⁻¹ * h y ≤ h x ∧ h x ≤ C * h y := by
  obtain ⟨C₀, _, hC₀⟩ := hK.harnack_inequality hD hDc hKD
  refine ⟨max C₀ 1, le_max_right _ _, ?_⟩
  intro h hh hnonneg x hx y hy
  have hC_pos : 0 < max C₀ 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hxy : h x ≤ max C₀ 1 * h y :=
    le_trans (hC₀ h hh hnonneg x hx y hy)
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (hnonneg y (hKD hy)))
  have hyx : h y ≤ max C₀ 1 * h x :=
    le_trans (hC₀ h hh hnonneg y hy x hx)
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (hnonneg x (hKD hx)))
  refine ⟨?_, hxy⟩
  have hmul := mul_le_mul_of_nonneg_left hyx (inv_nonneg.mpr hC_pos.le)
  rwa [← mul_assoc, inv_mul_cancel₀ hC_pos.ne', one_mul] at hmul

/-- **Two-point Harnack inequality** on an open preconnected set `D`: for all `z, w ∈ D`, there
exists `d ≥ 1` such that `d⁻¹ * h w ≤ h z ≤ d * h w` for every harmonic `h ≥ 0` on `D`. -/
theorem harnack_two_point {D : Set E} (hD : IsOpen D) (hDc : IsPreconnected D)
    {z w : E} (hz : z ∈ D) (hw : w ∈ D) :
    ∃ d : ℝ, 1 ≤ d ∧
      ∀ {h : E → ℝ}, HarmonicOnNhd h D → (∀ ζ ∈ D, 0 ≤ h ζ) →
        d⁻¹ * h w ≤ h z ∧ h z ≤ d * h w := by
  have hK : IsCompact ({z, w} : Set E) := isCompact_singleton.union isCompact_singleton
  have hKD : ({z, w} : Set E) ⊆ D := Set.pair_subset hz hw
  obtain ⟨d, hd, h_ineq⟩ := harnack_isCompact hD hDc hK hKD
  refine ⟨d, hd, fun {h} hh hnonneg ↦ h_ineq hh hnonneg z (by simp) w (by simp)⟩

/-- **Zero-vanishing principle** for nonnegative harmonic functions on an open preconnected set:
if `h ≥ 0` is harmonic on `D` and vanishes at some `z₀ ∈ D`, then `h` vanishes on all of `D`. -/
theorem eqOn_zero_of_harmonicOnNhd_nonneg_of_eq_zero {D : Set E}
    (hD : IsOpen D) (hDc : IsPreconnected D) {h : E → ℝ}
    (hh : HarmonicOnNhd h D) (hnonneg : ∀ ζ ∈ D, 0 ≤ h ζ)
    {z₀ : E} (hz₀ : z₀ ∈ D) (hhz₀ : h z₀ = 0) :
    ∀ z ∈ D, h z = 0 := by
  intro z hz
  obtain ⟨d, _, hd_ineq⟩ := harnack_two_point hD hDc hz hz₀
  have hle : h z ≤ 0 := by
    have := (hd_ineq hh hnonneg).2
    rwa [hhz₀, mul_zero] at this
  exact le_antisymm hle (hnonneg z hz)

/-- **Zero--positivity dichotomy** for nonnegative harmonic functions on an open preconnected set:
either `h` vanishes identically on `D` or `h` is strictly positive everywhere on `D`. -/
theorem harmonicOnNhd_nonneg_eq_zero_or_pos {D : Set E}
    (hD : IsOpen D) (hDc : IsPreconnected D) {h : E → ℝ}
    (hh : HarmonicOnNhd h D) (hnonneg : ∀ ζ ∈ D, 0 ≤ h ζ) :
    (∀ ζ ∈ D, h ζ = 0) ∨ (∀ ζ ∈ D, 0 < h ζ) := by
  by_cases hzero : ∃ z₀ ∈ D, h z₀ = 0
  · obtain ⟨z₀, hz₀, hhz₀⟩ := hzero
    exact Or.inl (eqOn_zero_of_harmonicOnNhd_nonneg_of_eq_zero hD hDc hh hnonneg hz₀ hhz₀)
  · push Not at hzero
    exact Or.inr fun ζ hζ ↦ lt_of_le_of_ne (hnonneg ζ hζ) (Ne.symm (hzero ζ hζ))

end BallAndDomainHarnack

section HarnackDistance

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The set $\mathcal{H}_D(z, w)$ of admissible positive Harnack constants comparing `z` and `w`
over all strictly positive harmonic functions on `D`. -/
def admissibleHarnackConstants (D : Set E) (z w : E) : Set ℝ :=
  {d : ℝ | 0 < d ∧ ∀ h : E → ℝ, HarmonicOnNhd h D → (∀ ζ ∈ D, 0 < h ζ) →
    d⁻¹ * h w ≤ h z ∧ h z ≤ d * h w}

/-- Definitional expansion of `admissibleHarnackConstants`. -/
theorem admissibleHarnackConstants_def (D : Set E) (z w : E) :
    admissibleHarnackConstants D z w =
      {d : ℝ | 0 < d ∧ ∀ h : E → ℝ, HarmonicOnNhd h D → (∀ ζ ∈ D, 0 < h ζ) →
        d⁻¹ * h w ≤ h z ∧ h z ≤ d * h w} := by
  rw [admissibleHarnackConstants]

/-- Membership characterization for `admissibleHarnackConstants`. -/
theorem mem_admissibleHarnackConstants_iff {D : Set E} {z w : E} {d : ℝ} :
    d ∈ admissibleHarnackConstants D z w ↔
      0 < d ∧ ∀ h : E → ℝ, HarmonicOnNhd h D → (∀ ζ ∈ D, 0 < h ζ) →
        d⁻¹ * h w ≤ h z ∧ h z ≤ d * h w := by
  rw [admissibleHarnackConstants_def]
  rfl

/-- The **Harnack distance** $d_D(z, w) = \inf \mathcal{H}_D(z, w)$ on `D ⊆ E` (returning `0`
under the totalized real infimum when $\mathcal{H}_D(z, w) = \emptyset$). -/
def harnackDist (D : Set E) (z w : E) : ℝ :=
  sInf (admissibleHarnackConstants D z w)

/-- Definitional formula for `harnackDist`. -/
theorem harnackDist_def (D : Set E) (z w : E) :
    harnackDist D z w = sInf (admissibleHarnackConstants D z w) := by
  rw [harnackDist]

/-- The **logarithmic Harnack pseudometric** $\rho_D(z, w) = \log d_D(z, w)$. -/
def logHarnackDist (D : Set E) (z w : E) : ℝ :=
  Real.log (harnackDist D z w)

/-- Definitional formula for `logHarnackDist`. -/
theorem logHarnackDist_def (D : Set E) (z w : E) :
    logHarnackDist D z w = Real.log (harnackDist D z w) := by
  rw [logHarnackDist]

/-- Every admissible Harnack constant satisfies `1 ≤ d` (tested against `h ≡ 1`). -/
theorem one_le_of_mem_admissibleHarnackConstants {D : Set E} {z w : E} {d : ℝ}
    (hd : d ∈ admissibleHarnackConstants D z w) : 1 ≤ d := by
  have h1 := hd.2 (fun _ ↦ (1 : ℝ)) (harmonicOnNhd_const (1 : ℝ)) (fun _ _ ↦ zero_lt_one)
  simpa using h1.2

/-- `admissibleHarnackConstants D z w` is always bounded below by `1`. -/
theorem bddBelow_admissibleHarnackConstants (D : Set E) (z w : E) :
    BddBelow (admissibleHarnackConstants D z w) :=
  ⟨1, fun _ hd ↦ one_le_of_mem_admissibleHarnackConstants hd⟩

/-- For an open preconnected set `D` and `z, w ∈ D`, `admissibleHarnackConstants D z w` is
nonempty. -/
theorem nonempty_admissibleHarnackConstants {D : Set E} (hD : IsOpen D)
    (hDc : IsPreconnected D) {z w : E} (hz : z ∈ D) (hw : w ∈ D) :
    (admissibleHarnackConstants D z w).Nonempty := by
  obtain ⟨d, hd, h_ineq⟩ := harnack_two_point hD hDc hz hw
  exact ⟨d, lt_of_lt_of_le zero_lt_one hd, fun h hh hpos ↦
    h_ineq hh (fun ζ hζ ↦ (hpos ζ hζ).le)⟩

/-- For `d > 0`, membership in `admissibleHarnackConstants D z w` is equivalent to the symmetric
nonnegative-multiplicative condition `h z ≤ d * h w ∧ h w ≤ d * h z` over positive harmonic
functions on `D`. -/
theorem mem_admissibleHarnackConstants_iff_mul {D : Set E} {z w : E} {d : ℝ} (hd : 0 < d) :
    d ∈ admissibleHarnackConstants D z w ↔
      ∀ h : E → ℝ, HarmonicOnNhd h D → (∀ ζ ∈ D, 0 < h ζ) →
        h z ≤ d * h w ∧ h w ≤ d * h z := by
  rw [mem_admissibleHarnackConstants_iff]
  refine ⟨fun ⟨_, H⟩ h hh hpos ↦ ?_, fun H ↦ ⟨hd, fun h hh hpos ↦ ?_⟩⟩
  · have h1 := H h hh hpos
    refine ⟨h1.2, ?_⟩
    have hmul := mul_le_mul_of_nonneg_left h1.1 hd.le
    rwa [← mul_assoc, mul_inv_cancel₀ hd.ne', one_mul] at hmul
  · have h1 := H h hh hpos
    refine ⟨?_, h1.1⟩
    have hmul := mul_le_mul_of_nonneg_left h1.2 (inv_nonneg.mpr hd.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hd.ne', one_mul] at hmul

/-- On an open preconnected set `D` with `z, w ∈ D`, testing against strictly positive harmonic
functions in `admissibleHarnackConstants D z w` is equivalent to testing against all nonnegative
harmonic functions on `D`. -/
theorem mem_admissibleHarnackConstants_iff_nonneg {D : Set E}
    (hD : IsOpen D) (hDc : IsPreconnected D) {z w : E} (hz : z ∈ D) (hw : w ∈ D)
    {d : ℝ} (hd : 0 < d) :
    d ∈ admissibleHarnackConstants D z w ↔
      ∀ h : E → ℝ, HarmonicOnNhd h D → (∀ ζ ∈ D, 0 ≤ h ζ) →
        d⁻¹ * h w ≤ h z ∧ h z ≤ d * h w := by
  refine ⟨fun hmem h hh hnonneg ↦ ?_,
    fun H ↦ ⟨hd, fun h hh hpos ↦ H h hh (fun ζ hζ ↦ (hpos ζ hζ).le)⟩⟩
  rcases harmonicOnNhd_nonneg_eq_zero_or_pos hD hDc hh hnonneg with hzero | hpos
  · rw [hzero z hz, hzero w hw, mul_zero, mul_zero]
    exact ⟨le_rfl, le_rfl⟩
  · exact hmem.2 h hh hpos

/-- For `z, w ∈ D` in an open preconnected set `D`, `1 ≤ harnackDist D z w`. -/
theorem one_le_harnackDist {D : Set E} (hD : IsOpen D) (hDc : IsPreconnected D)
    {z w : E} (hz : z ∈ D) (hw : w ∈ D) : 1 ≤ harnackDist D z w :=
  le_csInf (nonempty_admissibleHarnackConstants hD hDc hz hw)
    fun _ hd ↦ one_le_of_mem_admissibleHarnackConstants hd

/-- For `z, w ∈ D` in an open preconnected set `D`, `0 < harnackDist D z w`. -/
theorem harnackDist_pos {D : Set E} (hD : IsOpen D) (hDc : IsPreconnected D)
    {z w : E} (hz : z ∈ D) (hw : w ∈ D) : 0 < harnackDist D z w :=
  lt_of_lt_of_le zero_lt_one (one_le_harnackDist hD hDc hz hw)

/-- **Attainment of the infimum**: for `z, w ∈ D` in an open preconnected set `D`,
`harnackDist D z w ∈ admissibleHarnackConstants D z w`. -/
theorem harnackDist_mem_admissibleHarnackConstants {D : Set E}
    (hD : IsOpen D) (hDc : IsPreconnected D) {z w : E} (hz : z ∈ D) (hw : w ∈ D) :
    harnackDist D z w ∈ admissibleHarnackConstants D z w := by
  have hd_pos : 0 < harnackDist D z w := harnackDist_pos hD hDc hz hw
  rw [mem_admissibleHarnackConstants_iff_mul hd_pos]
  intro h hh hpos
  have hne := nonempty_admissibleHarnackConstants hD hDc hz hw
  have hzw : h z / h w ≤ harnackDist D z w := by
    apply le_csInf hne
    intro d hd
    exact (div_le_iff₀ (hpos w hw)).2 (hd.2 h hh hpos).2
  have hwz : h w / h z ≤ harnackDist D z w := by
    apply le_csInf hne
    intro d hd
    have hmul := ((mem_admissibleHarnackConstants_iff_mul hd.1).1 hd h hh hpos).2
    exact (div_le_iff₀ (hpos z hz)).2 hmul
  exact ⟨(div_le_iff₀ (hpos w hw)).1 hzw, (div_le_iff₀ (hpos z hz)).1 hwz⟩

/-- **Optimal Harnack inequality** for all nonnegative harmonic functions on an open preconnected
set `D`: `(harnackDist D z w)⁻¹ * h w ≤ h z ≤ harnackDist D z w * h w`. -/
theorem harnackDist_ineq_of_nonneg {D : Set E} (hD : IsOpen D) (hDc : IsPreconnected D)
    {z w : E} (hz : z ∈ D) (hw : w ∈ D) {h : E → ℝ}
    (hh : HarmonicOnNhd h D) (hnonneg : ∀ ζ ∈ D, 0 ≤ h ζ) :
    (harnackDist D z w)⁻¹ * h w ≤ h z ∧ h z ≤ harnackDist D z w * h w :=
  (mem_admissibleHarnackConstants_iff_nonneg hD hDc hz hw (harnackDist_pos hD hDc hz hw)).1
    (harnackDist_mem_admissibleHarnackConstants hD hDc hz hw) h hh hnonneg

/-- **Membership characterization**: for `z, w ∈ D` in an open preconnected set `D` and `d : ℝ`,
`harnackDist D z w ≤ d ↔ d ∈ admissibleHarnackConstants D z w`. -/
theorem harnackDist_le_iff {D : Set E} (hD : IsOpen D) (hDc : IsPreconnected D)
    {z w : E} (hz : z ∈ D) (hw : w ∈ D) {d : ℝ} :
    harnackDist D z w ≤ d ↔ d ∈ admissibleHarnackConstants D z w := by
  refine ⟨fun hle ↦ ?_, fun hmem ↦ csInf_le (bddBelow_admissibleHarnackConstants D z w) hmem⟩
  have hd_ge_one : 1 ≤ d := le_trans (one_le_harnackDist hD hDc hz hw) hle
  have hd_pos : 0 < d := lt_of_lt_of_le zero_lt_one hd_ge_one
  have h_att := harnackDist_mem_admissibleHarnackConstants hD hDc hz hw
  rw [mem_admissibleHarnackConstants_iff_mul hd_pos]
  rw [mem_admissibleHarnackConstants_iff_mul (harnackDist_pos hD hDc hz hw)] at h_att
  intro h hh hpos
  have h1 := h_att h hh hpos
  exact ⟨le_trans h1.1 (mul_le_mul_of_nonneg_right hle (hpos w hw).le),
    le_trans h1.2 (mul_le_mul_of_nonneg_right hle (hpos z hz).le)⟩

/-- The **Harnack ratio set**
$\mathcal{R}_D(z, w) = \{\max(h(z)/h(w), h(w)/h(z)) : h \text{ harmonic, } h > 0\}$. -/
def harnackRatioSet (D : Set E) (z w : E) : Set ℝ :=
  {r : ℝ | ∃ h : E → ℝ, HarmonicOnNhd h D ∧ (∀ ζ ∈ D, 0 < h ζ) ∧
    r = max (h z / h w) (h w / h z)}

/-- Definitional formula for `harnackRatioSet`. -/
theorem harnackRatioSet_def (D : Set E) (z w : E) :
    harnackRatioSet D z w =
      {r : ℝ | ∃ h : E → ℝ, HarmonicOnNhd h D ∧ (∀ ζ ∈ D, 0 < h ζ) ∧
        r = max (h z / h w) (h w / h z)} := by
  rw [harnackRatioSet]

/-- `1 ∈ harnackRatioSet D z w`, so `harnackRatioSet D z w` is nonempty. -/
theorem nonempty_harnackRatioSet (D : Set E) (z w : E) :
    (harnackRatioSet D z w).Nonempty :=
  ⟨1, fun _ ↦ (1 : ℝ), harmonicOnNhd_const 1, fun _ _ ↦ zero_lt_one, by simp⟩

/-- On an open preconnected set `D` with `z, w ∈ D`, `harnackRatioSet D z w` is bounded above by
`harnackDist D z w`. -/
theorem bddAbove_harnackRatioSet {D : Set E} (hD : IsOpen D) (hDc : IsPreconnected D)
    {z w : E} (hz : z ∈ D) (hw : w ∈ D) : BddAbove (harnackRatioSet D z w) := by
  refine ⟨harnackDist D z w, ?_⟩
  rintro r ⟨h, hh, hpos, rfl⟩
  have h_att := (mem_admissibleHarnackConstants_iff_mul (harnackDist_pos hD hDc hz hw)).1
    (harnackDist_mem_admissibleHarnackConstants hD hDc hz hw) h hh hpos
  exact max_le ((div_le_iff₀ (hpos w hw)).2 h_att.1) ((div_le_iff₀ (hpos z hz)).2 h_att.2)

/-- **Supremum characterization**: on an open preconnected set `D` with `z, w ∈ D`,
`harnackDist D z w = sSup (harnackRatioSet D z w)`. -/
theorem harnackDist_eq_sSup_harnackRatioSet {D : Set E}
    (hD : IsOpen D) (hDc : IsPreconnected D) {z w : E} (hz : z ∈ D) (hw : w ∈ D) :
    harnackDist D z w = sSup (harnackRatioSet D z w) := by
  have hne := nonempty_harnackRatioSet D z w
  have hbdd := bddAbove_harnackRatioSet hD hDc hz hw
  refine le_antisymm ?_ (csSup_le hne ?_)
  · set M : ℝ := sSup (harnackRatioSet D z w)
    have hM_ge_one : 1 ≤ M := le_csSup hbdd ⟨fun _ ↦ 1, harmonicOnNhd_const 1,
      fun _ _ ↦ zero_lt_one, by simp⟩
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge_one
    rw [harnackDist_le_iff hD hDc hz hw, mem_admissibleHarnackConstants_iff_mul hM_pos]
    intro h hh hpos
    have hr_le : max (h z / h w) (h w / h z) ≤ M :=
      le_csSup hbdd ⟨h, hh, hpos, rfl⟩
    exact ⟨(div_le_iff₀ (hpos w hw)).1 (le_trans (le_max_left _ _) hr_le),
      (div_le_iff₀ (hpos z hz)).1 (le_trans (le_max_right _ _) hr_le)⟩
  · rintro r ⟨h, hh, hpos, rfl⟩
    have h_att := (mem_admissibleHarnackConstants_iff_mul (harnackDist_pos hD hDc hz hw)).1
      (harnackDist_mem_admissibleHarnackConstants hD hDc hz hw) h hh hpos
    exact max_le ((div_le_iff₀ (hpos w hw)).2 h_att.1) ((div_le_iff₀ (hpos z hz)).2 h_att.2)

end HarnackDistance

section MetricAxiomsAndMonotonicity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Diagonal normalization**: for `z ∈ D` in an open preconnected set `D`,
`harnackDist D z z = 1`. -/
theorem harnackDist_self {D : Set E} (hD : IsOpen D) (hDc : IsPreconnected D)
    {z : E} (hz : z ∈ D) : harnackDist D z z = 1 := by
  refine le_antisymm ?_ (one_le_harnackDist hD hDc hz hz)
  rw [harnackDist_le_iff hD hDc hz hz, mem_admissibleHarnackConstants_iff_mul zero_lt_one]
  intro h _ _
  simp

/-- **Symmetry of Harnack distance**: `harnackDist D z w = harnackDist D w z` for arbitrary
`D ⊆ E` and `z, w ∈ E`. -/
theorem harnackDist_comm (D : Set E) (z w : E) :
    harnackDist D z w = harnackDist D w z := by
  have hset : admissibleHarnackConstants D z w = admissibleHarnackConstants D w z := by
    ext d
    by_cases hd : 0 < d
    · rw [mem_admissibleHarnackConstants_iff_mul hd, mem_admissibleHarnackConstants_iff_mul hd]
      constructor <;> intro H h hh hpos <;> exact (H h hh hpos).symm
    · simp [mem_admissibleHarnackConstants_iff, hd]
  simp only [harnackDist_def, hset]

/-- **Multiplicative triangle inequality** for Harnack distance on an open preconnected set `D`. -/
theorem harnackDist_mul_triangle {D : Set E} (hD : IsOpen D) (hDc : IsPreconnected D)
    {z w ζ : E} (hz : z ∈ D) (hw : w ∈ D) (hζ : ζ ∈ D) :
    harnackDist D z ζ ≤ harnackDist D z w * harnackDist D w ζ := by
  have hd1_pos : 0 < harnackDist D z w := harnackDist_pos hD hDc hz hw
  have hd2_pos : 0 < harnackDist D w ζ := harnackDist_pos hD hDc hw hζ
  have hd12_pos : 0 < harnackDist D z w * harnackDist D w ζ := mul_pos hd1_pos hd2_pos
  rw [harnackDist_le_iff hD hDc hz hζ, mem_admissibleHarnackConstants_iff_mul hd12_pos]
  have h1 := (mem_admissibleHarnackConstants_iff_mul hd1_pos).1
    (harnackDist_mem_admissibleHarnackConstants hD hDc hz hw)
  have h2 := (mem_admissibleHarnackConstants_iff_mul hd2_pos).1
    (harnackDist_mem_admissibleHarnackConstants hD hDc hw hζ)
  intro h hh hpos
  have hz_le := (h1 h hh hpos).1
  have hw_le := (h2 h hh hpos).1
  have hw_ge := (h1 h hh hpos).2
  have hζ_ge := (h2 h hh hpos).2
  refine ⟨?_, ?_⟩
  · calc
      h z ≤ harnackDist D z w * h w := hz_le
      _ ≤ harnackDist D z w * (harnackDist D w ζ * h ζ) :=
        mul_le_mul_of_nonneg_left hw_le hd1_pos.le
      _ = harnackDist D z w * harnackDist D w ζ * h ζ := by ring
  · calc
      h ζ ≤ harnackDist D w ζ * h w := hζ_ge
      _ ≤ harnackDist D w ζ * (harnackDist D z w * h z) :=
        mul_le_mul_of_nonneg_left hw_ge hd2_pos.le
      _ = harnackDist D z w * harnackDist D w ζ * h z := by ring

/-- Nonnegativity of `logHarnackDist` on `D × D` for open preconnected `D`. -/
theorem logHarnackDist_nonneg {D : Set E} (hD : IsOpen D) (hDc : IsPreconnected D)
    {z w : E} (hz : z ∈ D) (hw : w ∈ D) : 0 ≤ logHarnackDist D z w :=
  Real.log_nonneg (one_le_harnackDist hD hDc hz hw)

/-- Diagonal vanishing of `logHarnackDist` on an open preconnected set `D`. -/
theorem logHarnackDist_self {D : Set E} (hD : IsOpen D) (hDc : IsPreconnected D)
    {z : E} (hz : z ∈ D) : logHarnackDist D z z = 0 := by
  simp [logHarnackDist_def, harnackDist_self hD hDc hz]

/-- Symmetry of `logHarnackDist`. -/
theorem logHarnackDist_comm (D : Set E) (z w : E) :
    logHarnackDist D z w = logHarnackDist D w z := by
  simp only [logHarnackDist_def, harnackDist_comm]

/-- Triangle inequality for `logHarnackDist` on an open preconnected set `D`. -/
theorem logHarnackDist_triangle {D : Set E} (hD : IsOpen D) (hDc : IsPreconnected D)
    {z w ζ : E} (hz : z ∈ D) (hw : w ∈ D) (hζ : ζ ∈ D) :
    logHarnackDist D z ζ ≤ logHarnackDist D z w + logHarnackDist D w ζ := by
  have hd1_pos : 0 < harnackDist D z w := harnackDist_pos hD hDc hz hw
  have hd2_pos : 0 < harnackDist D w ζ := harnackDist_pos hD hDc hw hζ
  have hd_pos : 0 < harnackDist D z ζ := harnackDist_pos hD hDc hz hζ
  rw [logHarnackDist_def, logHarnackDist_def, logHarnackDist_def,
    ← Real.log_mul hd1_pos.ne' hd2_pos.ne']
  exact Real.log_le_log hd_pos (harnackDist_mul_triangle hD hDc hz hw hζ)

/-- **Domain monotonicity of Harnack distance**: if `D₁ ⊆ D₂` with `D₁` open and preconnected and
`z, w ∈ D₁`, then `harnackDist D₂ z w ≤ harnackDist D₁ z w`. -/
theorem harnackDist_anti_domain {D₁ D₂ : Set E} (hsub : D₁ ⊆ D₂)
    (hD₁ : IsOpen D₁) (hD₁c : IsPreconnected D₁) {z w : E} (hz : z ∈ D₁) (hw : w ∈ D₁) :
    harnackDist D₂ z w ≤ harnackDist D₁ z w := by
  have h_sub_const : admissibleHarnackConstants D₁ z w ⊆ admissibleHarnackConstants D₂ z w := by
    intro d hd
    refine ⟨hd.1, fun h hh hpos ↦ hd.2 h (hh.mono hsub) (fun ζ hζ ↦ hpos ζ (hsub hζ))⟩
  exact csInf_le_csInf (bddBelow_admissibleHarnackConstants D₂ z w)
    (nonempty_admissibleHarnackConstants hD₁ hD₁c hz hw) h_sub_const

/-- **Domain monotonicity of logarithmic Harnack pseudometric**: if `D₁ ⊆ D₂` with `D₁` open and
preconnected and `z, w ∈ D₁`, then `logHarnackDist D₂ z w ≤ logHarnackDist D₁ z w`. -/
theorem logHarnackDist_anti_domain {D₁ D₂ : Set E} (hsub : D₁ ⊆ D₂)
    (hD₁ : IsOpen D₁) (hD₁c : IsPreconnected D₁) {z w : E} (hz : z ∈ D₁) (hw : w ∈ D₁) :
    logHarnackDist D₂ z w ≤ logHarnackDist D₁ z w := by
  have hne₁ := nonempty_admissibleHarnackConstants hD₁ hD₁c hz hw
  have h_sub_const : admissibleHarnackConstants D₁ z w ⊆ admissibleHarnackConstants D₂ z w :=
    fun _ hd ↦ ⟨hd.1, fun h hh hpos ↦ hd.2 h (hh.mono hsub) (fun ζ hζ ↦ hpos ζ (hsub hζ))⟩
  have h1_le_d2 : 1 ≤ harnackDist D₂ z w :=
    le_csInf (hne₁.mono h_sub_const) fun _ hd ↦ one_le_of_mem_admissibleHarnackConstants hd
  exact Real.log_le_log (lt_of_lt_of_le zero_lt_one h1_le_d2)
    (harnackDist_anti_domain hsub hD₁ hD₁c hz hw)

end MetricAxiomsAndMonotonicity

section ContinuityAndInvariance

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Quantitative local oscillation bound**: for `ball y R ⊆ D` and `x ∈ ball y (R / 4)`,
`harnackDist D x y ≤ ((R / 2) / (R / 2 - ‖x - y‖)) ^ Module.finrank ℝ E`. -/
theorem harnackDist_le_of_mem_ball_quarter {D : Set E} (hD : IsOpen D)
    (hDc : IsPreconnected D) {y x : E} {R : ℝ}
    (hBR : ball y R ⊆ D) (hx : x ∈ ball y (R / 4)) :
    harnackDist D x y ≤ ((R / 2) / (R / 2 - ‖x - y‖)) ^ Module.finrank ℝ E := by
  have hx_norm : ‖x - y‖ < R / 4 := by simpa [mem_ball, dist_eq_norm] using hx
  have hR_pos : 0 < R := by linarith [norm_nonneg (x - y)]
  have hxD : x ∈ D := hBR (ball_subset_ball (by linarith) hx)
  have hyD : y ∈ D := hBR (mem_ball_self hR_pos)
  have hden_pos : 0 < R / 2 - ‖x - y‖ := by linarith
  have hratio_ge : 1 ≤ (R / 2) / (R / 2 - ‖x - y‖) := by
    rw [one_le_div hden_pos]
    linarith [norm_nonneg (x - y)]
  have hd_pos : 0 < ((R / 2) / (R / 2 - ‖x - y‖)) ^ Module.finrank ℝ E :=
    pow_pos (lt_of_lt_of_le zero_lt_one hratio_ge) _
  rw [harnackDist_le_iff hD hDc hxD hyD, mem_admissibleHarnackConstants_iff]
  refine ⟨hd_pos, fun h hh hpos ↦ ?_⟩
  have h_comp := local_harnack_comparison hBR hx hh (fun z hz ↦ (hpos z hz).le)
  refine ⟨?_, h_comp.2⟩
  rw [← inv_pow, inv_div]
  exact h_comp.1

/-- **Local convergence to `1`**: for `y ∈ D` in an open preconnected set `D`,
`harnackDist D x y → 1` as `x → y`. -/
theorem tendsto_harnackDist_left {D : Set E} (hD : IsOpen D) (hDc : IsPreconnected D)
    {y : E} (hy : y ∈ D) :
    Tendsto (fun x ↦ harnackDist D x y) (𝓝 y) (𝓝 1) := by
  obtain ⟨R, hR_pos, hBR⟩ := Metric.isOpen_iff.mp hD y hy
  have h_upper_tendsto :
      Tendsto (fun x : E ↦ ((R / 2) / (R / 2 - ‖x - y‖)) ^ Module.finrank ℝ E)
        (𝓝 y) (𝓝 1) := by
    have hnorm : Tendsto (fun x : E ↦ ‖x - y‖) (𝓝 y) (𝓝 0) := by
      have hc : Continuous (fun x : E ↦ ‖x - y‖) :=
        (continuous_id.sub (continuous_const : Continuous (fun _ : E ↦ y))).norm
      simpa using (hc.continuousAt (x := y)).tendsto
    have hden : Tendsto (fun x : E ↦ R / 2 - ‖x - y‖) (𝓝 y) (𝓝 (R / 2)) := by
      simpa using tendsto_const_nhds.sub hnorm
    have hquot : Tendsto (fun x : E ↦ (R / 2) / (R / 2 - ‖x - y‖)) (𝓝 y) (𝓝 1) := by
      have hdiv : Tendsto (fun x : E ↦ (R / 2) / (R / 2 - ‖x - y‖)) (𝓝 y)
          (𝓝 ((R / 2) / (R / 2))) :=
        (tendsto_const_nhds : Tendsto (fun _ : E ↦ R / 2) (𝓝 y) (𝓝 (R / 2))).div hden
          (by positivity)
      simpa [div_self (by positivity : R / 2 ≠ 0)] using hdiv
    simpa using hquot.pow (Module.finrank ℝ E)
  have h_ev : ∀ᶠ x in 𝓝 y, x ∈ ball y (R / 4) :=
    Metric.ball_mem_nhds y (by positivity)
  have h_ev_le : ∀ᶠ x in 𝓝 y, (1 : ℝ) ≤ harnackDist D x y := by
    filter_upwards [h_ev] with x hx
    have hxD : x ∈ D := hBR (ball_subset_ball (by linarith) hx)
    exact one_le_harnackDist hD hDc hxD hy
  have h_ev_ge : ∀ᶠ x in 𝓝 y,
      harnackDist D x y ≤ ((R / 2) / (R / 2 - ‖x - y‖)) ^ Module.finrank ℝ E := by
    filter_upwards [h_ev] with x hx
    exact harnackDist_le_of_mem_ball_quarter hD hDc hBR hx
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_upper_tendsto
    h_ev_le h_ev_ge

/-- **Joint continuity of `harnackDist`** on `D ×ˢ D` for any open preconnected set `D`. -/
theorem continuousOn_harnackDist {D : Set E} (hD : IsOpen D) (hDc : IsPreconnected D) :
    ContinuousOn (fun p : E × E ↦ harnackDist D p.1 p.2) (D ×ˢ D) := by
  intro p hp
  rcases p with ⟨z₀, w₀⟩
  rcases hp with ⟨hz₀, hw₀⟩
  have hDD_open : IsOpen (D ×ˢ D) := hD.prod hD
  refine ContinuousAt.continuousWithinAt ?_
  have h_left : Tendsto (fun p : E × E ↦ harnackDist D p.1 z₀) (𝓝 (z₀, w₀)) (𝓝 1) :=
    (tendsto_harnackDist_left hD hDc hz₀).comp continuous_fst.continuousAt
  have h_right : Tendsto (fun p : E × E ↦ harnackDist D w₀ p.2) (𝓝 (z₀, w₀)) (𝓝 1) := by
    have hcomp : (fun p : E × E ↦ harnackDist D w₀ p.2) =
        fun p : E × E ↦ harnackDist D p.2 w₀ := by
      funext p
      exact harnackDist_comm D w₀ p.2
    rw [hcomp]
    exact (tendsto_harnackDist_left hD hDc hw₀).comp continuous_snd.continuousAt
  have h_prod : Tendsto (fun p : E × E ↦ harnackDist D p.1 z₀ * harnackDist D w₀ p.2)
      (𝓝 (z₀, w₀)) (𝓝 1) := by
    simpa using h_left.mul h_right
  have h_upper : Tendsto (fun p : E × E ↦
      harnackDist D p.1 z₀ * harnackDist D w₀ p.2 * harnackDist D z₀ w₀)
      (𝓝 (z₀, w₀)) (𝓝 (harnackDist D z₀ w₀)) := by
    simpa using h_prod.mul_const (harnackDist D z₀ w₀)
  have h_lower : Tendsto (fun p : E × E ↦
      (harnackDist D p.1 z₀ * harnackDist D w₀ p.2)⁻¹ * harnackDist D z₀ w₀)
      (𝓝 (z₀, w₀)) (𝓝 (harnackDist D z₀ w₀)) := by
    simpa using (h_prod.inv₀ one_ne_zero).mul_const (harnackDist D z₀ w₀)
  have h_ev : ∀ᶠ p : E × E in 𝓝 (z₀, w₀), p ∈ D ×ˢ D := hDD_open.mem_nhds ⟨hz₀, hw₀⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h_lower h_upper ?_ ?_
  · filter_upwards [h_ev] with p ⟨hp1, hp2⟩
    have h1 := harnackDist_mul_triangle hD hDc hz₀ hp1 hw₀
    have h2 := harnackDist_mul_triangle hD hDc hp1 hp2 hw₀
    have hd1_pos : 0 < harnackDist D p.1 z₀ := harnackDist_pos hD hDc hp1 hz₀
    have hd2_pos : 0 < harnackDist D w₀ p.2 := harnackDist_pos hD hDc hw₀ hp2
    have hprod_pos : 0 < harnackDist D p.1 z₀ * harnackDist D w₀ p.2 := mul_pos hd1_pos hd2_pos
    have h_tri : harnackDist D z₀ w₀ ≤
        harnackDist D p.1 z₀ * harnackDist D w₀ p.2 * harnackDist D p.1 p.2 := by
      calc
        harnackDist D z₀ w₀
          ≤ harnackDist D z₀ p.1 * harnackDist D p.1 w₀ := h1
        _ ≤ harnackDist D z₀ p.1 * (harnackDist D p.1 p.2 * harnackDist D p.2 w₀) :=
          mul_le_mul_of_nonneg_left h2 (harnackDist_pos hD hDc hz₀ hp1).le
        _ = harnackDist D p.1 z₀ * harnackDist D w₀ p.2 * harnackDist D p.1 p.2 := by
          rw [harnackDist_comm D z₀ p.1, harnackDist_comm D p.2 w₀]; ring
    have hmul := mul_le_mul_of_nonneg_left h_tri (inv_nonneg.mpr hprod_pos.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hprod_pos.ne', one_mul] at hmul
  · filter_upwards [h_ev] with p ⟨hp1, hp2⟩
    have h1 := harnackDist_mul_triangle hD hDc hp1 hz₀ hp2
    have h2 := harnackDist_mul_triangle hD hDc hz₀ hw₀ hp2
    calc
      harnackDist D p.1 p.2
        ≤ harnackDist D p.1 z₀ * harnackDist D z₀ p.2 := h1
      _ ≤ harnackDist D p.1 z₀ * (harnackDist D z₀ w₀ * harnackDist D w₀ p.2) :=
        mul_le_mul_of_nonneg_left h2 (harnackDist_pos hD hDc hp1 hz₀).le
      _ = harnackDist D p.1 z₀ * harnackDist D w₀ p.2 * harnackDist D z₀ w₀ := by ring

/-- **Joint continuity of `logHarnackDist`** on `D ×ˢ D` for any open preconnected set `D`. -/
theorem continuousOn_logHarnackDist {D : Set E} (hD : IsOpen D) (hDc : IsPreconnected D) :
    ContinuousOn (fun p : E × E ↦ logHarnackDist D p.1 p.2) (D ×ˢ D) := by
  have hlog : ContinuousOn Real.log ((fun p : E × E ↦ harnackDist D p.1 p.2) '' (D ×ˢ D)) :=
    Real.continuousOn_log.mono (by
      rintro _ ⟨⟨z, w⟩, ⟨hz, hw⟩, rfl⟩
      exact (harnackDist_pos hD hDc hz hw).ne')
  exact hlog.comp (continuousOn_harnackDist hD hDc) (Set.mapsTo_image _ _)

/-- **Translation invariance** of Harnack distance: `harnackDist ((· + v) '' D) (z + v) (w + v) =
harnackDist D z w`. -/
theorem harnackDist_image_add_right (D : Set E) (z w v : E) :
    harnackDist ((fun x ↦ x + v) '' D) (z + v) (w + v) = harnackDist D z w := by
  have hset : admissibleHarnackConstants ((fun x ↦ x + v) '' D) (z + v) (w + v) =
      admissibleHarnackConstants D z w := by
    ext d
    simp only [mem_admissibleHarnackConstants_iff]
    constructor
    · rintro ⟨hd, H⟩
      refine ⟨hd, fun h hh hpos ↦ ?_⟩
      have hh' : HarmonicOnNhd (fun y ↦ h (y - v)) ((fun x ↦ x + v) '' D) := by
        rw [← TauCeti.harmonicOnNhd_comp_add_right_iff v]
        have hpre : ((fun y ↦ y + v) ⁻¹' ((fun x ↦ x + v) '' D)) = D := by
          ext y; simp
        have hcomp : (fun y ↦ h (y + v - v)) = h := by funext y; simp
        rw [hpre]
        simpa [hcomp] using hh
      have hpos' : ∀ ζ ∈ (fun x ↦ x + v) '' D, 0 < h (ζ - v) := by
        rintro _ ⟨x, hx, rfl⟩
        simpa using hpos x hx
      simpa using H (fun y ↦ h (y - v)) hh' hpos'
    · rintro ⟨hd, H⟩
      refine ⟨hd, fun h hh hpos ↦ ?_⟩
      have hh' : HarmonicOnNhd (fun y ↦ h (y + v)) D := by
        have hpre : ((fun y ↦ y + v) ⁻¹' ((fun x ↦ x + v) '' D)) = D := by
          ext y; simp
        rw [← hpre]
        exact (TauCeti.harmonicOnNhd_comp_add_right_iff v).2 hh
      have hpos' : ∀ ζ ∈ D, 0 < h (ζ + v) := fun ζ hζ ↦ hpos (ζ + v) ⟨ζ, hζ, rfl⟩
      exact H (fun y ↦ h (y + v)) hh' hpos'
  simp only [harnackDist_def, hset]

/-- **Nonzero scalar dilation invariance** of Harnack distance:
`harnackDist ((c • ·) '' D) (c • z) (c • w) = harnackDist D z w` for `c ≠ 0`. -/
theorem harnackDist_smul (D : Set E) (z w : E) {c : ℝ} (hc : c ≠ 0) :
    harnackDist ((c • ·) '' D) (c • z) (c • w) = harnackDist D z w := by
  have hset : admissibleHarnackConstants ((c • ·) '' D) (c • z) (c • w) =
      admissibleHarnackConstants D z w := by
    ext d
    simp only [mem_admissibleHarnackConstants_iff]
    constructor
    · rintro ⟨hd, H⟩
      refine ⟨hd, fun h hh hpos ↦ ?_⟩
      have hpre : ((fun y ↦ c • y) ⁻¹' ((c • ·) '' D)) = D := by
        ext y
        simp only [mem_preimage, mem_image]
        exact ⟨fun ⟨x, hx, hxy⟩ ↦ by rwa [← smul_right_inj hc |>.mp hxy],
          fun hy ↦ ⟨y, hy, rfl⟩⟩
      have hh' : HarmonicOnNhd (fun y ↦ h (c⁻¹ • y)) ((c • ·) '' D) := by
        rw [← TauCeti.harmonicOnNhd_comp_smul_right_iff c hc]
        simpa [hpre, smul_smul, inv_mul_cancel₀ hc] using hh
      have hpos' : ∀ ζ ∈ (c • ·) '' D, 0 < h (c⁻¹ • ζ) := by
        rintro _ ⟨x, hx, rfl⟩
        simpa [smul_smul, inv_mul_cancel₀ hc] using hpos x hx
      simpa [smul_smul, inv_mul_cancel₀ hc] using H (fun y ↦ h (c⁻¹ • y)) hh' hpos'
    · rintro ⟨hd, H⟩
      refine ⟨hd, fun h hh hpos ↦ ?_⟩
      have hpre : ((fun y ↦ c • y) ⁻¹' ((c • ·) '' D)) = D := by
        ext y
        simp only [mem_preimage, mem_image]
        exact ⟨fun ⟨x, hx, hxy⟩ ↦ by rwa [← smul_right_inj hc |>.mp hxy],
          fun hy ↦ ⟨y, hy, rfl⟩⟩
      have hh' : HarmonicOnNhd (fun y ↦ h (c • y)) D := by
        rw [← hpre]
        exact (TauCeti.harmonicOnNhd_comp_smul_right_iff c hc).2 hh
      have hpos' : ∀ ζ ∈ D, 0 < h (c • ζ) := fun ζ hζ ↦ hpos (c • ζ) ⟨ζ, hζ, rfl⟩
      exact H (fun y ↦ h (c • y)) hh' hpos'
  simp only [harnackDist_def, hset]

/-- **Linear-isometry invariance** of Harnack distance: for any `T : E ≃ₗᵢ[ℝ] E'`,
`harnackDist (T '' D) (T z) (T w) = harnackDist D z w`. -/
theorem harnackDist_linearIsometryEquiv
    {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
    (D : Set E) (z w : E) (T : E ≃ₗᵢ[ℝ] E') :
    harnackDist (T '' D) (T z) (T w) = harnackDist D z w := by
  have hset : admissibleHarnackConstants (T '' D) (T z) (T w) =
      admissibleHarnackConstants D z w := by
    ext d
    simp only [mem_admissibleHarnackConstants_iff]
    constructor
    · rintro ⟨hd, H⟩
      refine ⟨hd, fun h hh hpos ↦ ?_⟩
      have hpre : (⇑T ⁻¹' (T '' D)) = D := T.injective.preimage_image D
      have hh' : HarmonicOnNhd (h ∘ ⇑T.symm) (T '' D) := by
        rw [← TauCeti.harmonicOnNhd_comp_linearIsometryEquiv_right_iff T]
        have hcomp : (h ∘ ⇑T.symm) ∘ ⇑T = h := by funext x; simp
        simpa [hpre, hcomp] using hh
      have hpos' : ∀ ζ ∈ T '' D, 0 < (h ∘ ⇑T.symm) ζ := by
        rintro _ ⟨x, hx, rfl⟩
        simpa using hpos x hx
      simpa using H (h ∘ ⇑T.symm) hh' hpos'
    · rintro ⟨hd, H⟩
      refine ⟨hd, fun h hh hpos ↦ ?_⟩
      have hpre : (⇑T ⁻¹' (T '' D)) = D := T.injective.preimage_image D
      have hh' : HarmonicOnNhd (h ∘ ⇑T) D := by
        rw [← hpre]
        exact (TauCeti.harmonicOnNhd_comp_linearIsometryEquiv_right_iff T).2 hh
      have hpos' : ∀ ζ ∈ D, 0 < (h ∘ ⇑T) ζ := fun ζ hζ ↦ hpos (T ζ) ⟨ζ, hζ, rfl⟩
      exact H (h ∘ ⇑T) hh' hpos'
  simp only [harnackDist_def, hset]

private noncomputable def unitComplexLinearIsometryEquiv (u : ℂ) (hu : ‖u‖ = 1) :
    ℂ ≃ₗᵢ[ℝ] ℂ where
  toFun := (u * ·)
  invFun := (u⁻¹ * ·)
  left_inv z := by
    have hu0 : u ≠ 0 := by intro h; simp [h] at hu
    simp [← mul_assoc, inv_mul_cancel₀ hu0]
  right_inv z := by
    have hu0 : u ≠ 0 := by intro h; simp [h] at hu
    simp [← mul_assoc, mul_inv_cancel₀ hu0]
  map_add' x y := mul_add u x y
  map_smul' r x := by
    change u * ((r : ℂ) * x) = (r : ℂ) * (u * x)
    ring
  norm_map' x := by simp [hu]

/-- **Complex-affine similarity invariance** of Harnack distance on `ℂ`:
for `a ≠ 0` and `b : ℂ`, `harnackDist ((fun x ↦ a * x + b) '' D) (a * z + b) (a * w + b) =
harnackDist D z w`. -/
theorem harnackDist_complex_affine (D : Set ℂ) (z w : ℂ) {a : ℂ} (ha : a ≠ 0) (b : ℂ) :
    harnackDist ((fun x ↦ a * x + b) '' D) (a * z + b) (a * w + b) = harnackDist D z w := by
  have hna_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  set u : ℂ := a / (‖a‖ : ℂ)
  have hu : ‖u‖ = 1 := by
    simp [u, Complex.norm_real, div_self hna_pos.ne']
  set T := unitComplexLinearIsometryEquiv u hu
  have h_decomp : ∀ x : ℂ, a * x + b = ‖a‖ • T x + b := by
    intro x
    change a * x + b = (‖a‖ : ℂ) * (u * x) + b
    have : (‖a‖ : ℂ) * u = a := by
      dsimp [u]
      exact mul_div_cancel₀ a (Complex.ofReal_ne_zero.mpr hna_pos.ne')
    rw [← mul_assoc, this]
  have himg : (fun x ↦ a * x + b) '' D =
      (fun x ↦ x + b) '' ((‖a‖ • ·) '' (T '' D)) := by
    ext y
    simp only [mem_image, exists_exists_and_eq_and]
    constructor <;> rintro ⟨x, hx, rfl⟩ <;> exact ⟨x, hx, by simp [h_decomp]⟩
  rw [himg, h_decomp z, h_decomp w, harnackDist_image_add_right,
    harnackDist_smul _ _ _ hna_pos.ne', harnackDist_linearIsometryEquiv]

end ContinuityAndInvariance

section EvaluationsAndWitnesses

/-- **Liouville rigidity (bounded below)**: every entire harmonic function on a finite-dimensional
real inner product space `E` that is bounded below is constant. -/
theorem eq_of_harmonicOnNhd_univ_bddBelow {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {h : E → ℝ}
    (hh : HarmonicOnNhd h Set.univ) {c : ℝ} (hc : ∀ ζ : E, c ≤ h ζ)
    (x y : E) : h x = h y := by
  set u : E → ℝ := fun ζ ↦ h ζ - c
  have hu_harm : HarmonicOnNhd u Set.univ := hh.sub (harmonicOnNhd_const c)
  have hu_nonneg : ∀ ζ, 0 ≤ u ζ := fun ζ ↦ sub_nonneg.mpr (hc ζ)
  have h_le : ∀ a b : E, u a ≤ u b := by
    intro a b
    have h_bound : ∀ᶠ s : ℝ in atTop,
        u a ≤ (s / (s - ‖a - b‖)) ^ Module.finrank ℝ E * u b := by
      filter_upwards [eventually_gt_atTop ‖a - b‖] with s hs
      have hr_pos : 0 < s - ‖a - b‖ := sub_pos.mpr hs
      exact harnack_ball_le (hu_harm.mono (subset_univ _)) (fun z _ ↦ hu_nonneg z)
        hr_pos (by linarith)
    have h_tendsto :
        Tendsto (fun s : ℝ ↦ (s / (s - ‖a - b‖)) ^ Module.finrank ℝ E * u b)
          atTop (𝓝 (1 * u b)) := by
      have hdiv : Tendsto (fun s : ℝ ↦ s / (s - ‖a - b‖)) atTop (𝓝 1) := by
        have h1 : Tendsto (fun s : ℝ ↦ 1 - ‖a - b‖ / s) atTop (𝓝 1) := by
          have hdiv0 :=
            (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ ‖a - b‖) atTop (𝓝 ‖a - b‖)).div_atTop
              tendsto_id
          simpa using tendsto_const_nhds.sub hdiv0
        have h2 : Tendsto (fun s : ℝ ↦ (1 - ‖a - b‖ / s)⁻¹) atTop (𝓝 1) := by
          simpa using h1.inv₀ one_ne_zero
        refine h2.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
        field_simp [hs.ne']
      simpa using (hdiv.pow (Module.finrank ℝ E)).mul_const (u b)
    have h_le_lim : u a ≤ 1 * u b := ge_of_tendsto h_tendsto h_bound
    simpa using h_le_lim
  have hu_eq : u x = u y := le_antisymm (h_le x y) (h_le y x)
  dsimp [u] at hu_eq
  linarith

/-- On the whole space `E`, `harnackDist Set.univ z w = 1` for all `z, w : E`. -/
@[simp]
theorem harnackDist_univ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (z w : E) :
    harnackDist (Set.univ : Set E) z w = 1 := by
  have h1 : (1 : ℝ) ∈ admissibleHarnackConstants (Set.univ : Set E) z w := by
    refine ⟨zero_lt_one, fun h hh hpos ↦ ?_⟩
    have hzw : h z = h w :=
      eq_of_harmonicOnNhd_univ_bddBelow hh (fun ζ ↦ (hpos ζ (mem_univ ζ)).le) z w
    simp [hzw]
  exact le_antisymm (csInf_le (bddBelow_admissibleHarnackConstants _ z w) h1)
    (one_le_harnackDist isOpen_univ isPreconnected_univ (mem_univ z) (mem_univ w))

/-- On the whole space `E`, `logHarnackDist Set.univ z w = 0` for all `z, w : E`. -/
@[simp]
theorem logHarnackDist_univ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (z w : E) :
    logHarnackDist (Set.univ : Set E) z w = 0 := by
  simp [logHarnackDist_def, harnackDist_univ]

/-- **Planar disk center formula**: for `z ∈ ball z₀ R ⊂ ℂ`,
`harnackDist (ball z₀ R) z₀ z = (R + ‖z - z₀‖) / (R - ‖z - z₀‖)`. -/
theorem harnackDist_complex_ball_center {z₀ z : ℂ} {R : ℝ} (hz : z ∈ ball z₀ R) :
    harnackDist (ball z₀ R) z₀ z = (R + ‖z - z₀‖) / (R - ‖z - z₀‖) := by
  set r : ℝ := ‖z - z₀‖
  have hr_nonneg : 0 ≤ r := norm_nonneg _
  have hr_lt : r < R := by simpa [mem_ball, dist_eq_norm] using hz
  have hR_pos : 0 < R := lt_of_le_of_lt hr_nonneg hr_lt
  have h_sub_pos : 0 < R - r := sub_pos.mpr hr_lt
  have h_add_pos : 0 < R + r := by linarith
  set d₀ : ℝ := (R + r) / (R - r)
  have hd₀_ge_one : 1 ≤ d₀ := by
    rw [one_le_div h_sub_pos]
    linarith
  have hd₀_pos : 0 < d₀ := lt_of_lt_of_le zero_lt_one hd₀_ge_one
  have hz₀_mem : z₀ ∈ ball z₀ R := mem_ball_self hR_pos
  have h_conn : IsPreconnected (ball z₀ R) := (convex_ball z₀ R).isPreconnected
  have h_le : harnackDist (ball z₀ R) z₀ z ≤ d₀ := by
    rw [harnackDist_le_iff isOpen_ball h_conn hz₀_mem hz, mem_admissibleHarnackConstants_iff]
    refine ⟨hd₀_pos, fun h hh hpos ↦ ?_⟩
    have h_disk := harnack_complex_ball hh (fun ζ hζ ↦ (hpos ζ hζ).le) hz
    have hinv_eq : d₀⁻¹ = (R - r) / (R + r) := by simp [d₀]
    have h_lower : (R - r) / (R + r) * h z₀ ≤ h z := h_disk.1
    have h_upper : h z ≤ d₀ * h z₀ := h_disk.2
    have hz_ge : d₀⁻¹ * h z ≤ h z₀ := by
      rw [hinv_eq]
      have hmul := mul_le_mul_of_nonneg_left h_upper (div_nonneg h_sub_pos.le h_add_pos.le)
      have hcancel : (R - r) / (R + r) * d₀ = 1 := by
        dsimp [d₀]
        field_simp [h_sub_pos.ne', h_add_pos.ne']
      calc
        (R - r) / (R + r) * h z
          ≤ (R - r) / (R + r) * (d₀ * h z₀) := hmul
        _ = ((R - r) / (R + r) * d₀) * h z₀ := by ring
        _ = h z₀ := by rw [hcancel, one_mul]
    have hz_le : h z₀ ≤ d₀ * h z := by
      have hmul := mul_le_mul_of_nonneg_left h_lower hd₀_pos.le
      have hcancel : d₀ * ((R - r) / (R + r)) = 1 := by
        dsimp [d₀]
        field_simp [h_sub_pos.ne', h_add_pos.ne']
      calc
        h z₀ = (d₀ * ((R - r) / (R + r))) * h z₀ := by rw [hcancel, one_mul]
        _ = d₀ * ((R - r) / (R + r) * h z₀) := by ring
        _ ≤ d₀ * h z := hmul
    exact ⟨hz_ge, hz_le⟩
  by_cases hzz₀ : z = z₀
  · subst hzz₀
    rw [harnackDist_self isOpen_ball h_conn hz₀_mem]
    simp only [d₀, r, sub_self, norm_zero, add_zero, sub_zero, div_self hR_pos.ne']
  · have hr_pos : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr hzz₀)
    set ζ : ℂ := ((R / r : ℝ) : ℂ) * (z - z₀)
    have hRr_nonneg : 0 ≤ R / r := (div_pos hR_pos hr_pos).le
    have hζ_norm : ‖ζ‖ = R := by
      dsimp [ζ]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hRr_nonneg]
      exact div_mul_cancel₀ R hr_pos.ne'
    have hζ_ne : ζ ≠ 0 := norm_pos_iff.mp (by rw [hζ_norm]; exact hR_pos)
    set f : ℂ → ℂ := fun w ↦ (ζ + (w - z₀)) / (ζ - (w - z₀))
    set h : ℂ → ℝ := fun w ↦ (f w).re
    have h_den_ne : ∀ w ∈ ball z₀ R, ζ - (w - z₀) ≠ 0 := by
      intro w hw heq
      have hw_norm : ‖w - z₀‖ < R := by simpa [mem_ball, dist_eq_norm] using hw
      have : ζ = w - z₀ := sub_eq_zero.mp heq
      rw [this] at hζ_norm
      linarith
    have hh : HarmonicOnNhd h (ball z₀ R) := by
      intro w hw
      have hnum : AnalyticAt ℂ (fun w : ℂ ↦ ζ + (w - z₀)) w :=
        analyticAt_const.add (analyticAt_id.sub analyticAt_const)
      have hden : AnalyticAt ℂ (fun w : ℂ ↦ ζ - (w - z₀)) w :=
        analyticAt_const.sub (analyticAt_id.sub analyticAt_const)
      exact (hnum.div hden (h_den_ne w hw)).harmonicAt_re
    have hh_formula : ∀ w ∈ ball z₀ R,
        h w = (R ^ 2 - ‖w - z₀‖ ^ 2) / ‖ζ - (w - z₀)‖ ^ 2 := by
      intro w hw
      dsimp [h, f]
      rw [Complex.div_re, Complex.normSq_eq_norm_sq]
      have h_mul :
          (ζ + (w - z₀)).re * (ζ - (w - z₀)).re + (ζ + (w - z₀)).im * (ζ - (w - z₀)).im =
            R ^ 2 - ‖w - z₀‖ ^ 2 := by
        have h1 : Complex.normSq ζ = R ^ 2 := by
          rw [Complex.normSq_eq_norm_sq, hζ_norm]
        have h2 : Complex.normSq (w - z₀) = ‖w - z₀‖ ^ 2 := Complex.normSq_eq_norm_sq _
        rw [← h1, ← h2, Complex.normSq_apply, Complex.normSq_apply]
        simp only [Complex.add_re, Complex.sub_re, Complex.add_im, Complex.sub_im]
        ring
      rw [← add_div, h_mul]
    have hpos : ∀ w ∈ ball z₀ R, 0 < h w := by
      intro w hw
      rw [hh_formula w hw]
      have hw_norm : ‖w - z₀‖ < R := by simpa [mem_ball, dist_eq_norm] using hw
      have hnum_pos : 0 < R ^ 2 - ‖w - z₀‖ ^ 2 :=
        sub_pos.mpr (sq_lt_sq' (by linarith [norm_nonneg (w - z₀)]) hw_norm)
      have hden_pos : 0 < ‖ζ - (w - z₀)‖ ^ 2 :=
        sq_pos_of_pos (norm_pos_iff.mpr (h_den_ne w hw))
      exact div_pos hnum_pos hden_pos
    have hz₀_val : h z₀ = 1 := by
      rw [hh_formula z₀ hz₀_mem]
      simp [hζ_norm, hR_pos.ne']
    have hz_val : h z = d₀ := by
      rw [hh_formula z hz]
      have h_sub_eq : ζ - (z - z₀) = (((1 - r / R : ℝ)) : ℂ) * ζ := by
        have h_zsub : z - z₀ = (((r / R : ℝ)) : ℂ) * ζ := by
          dsimp [ζ]
          push_cast
          field_simp [hR_pos.ne', hr_pos.ne']
        rw [h_zsub]
        push_cast
        ring
      have h_den_norm : ‖ζ - (z - z₀)‖ = R - r := by
        rw [h_sub_eq, norm_mul, Complex.norm_real, hζ_norm,
          Real.norm_of_nonneg (sub_nonneg.mpr (div_le_one_of_le₀ hr_lt.le hR_pos.le))]
        field_simp [hR_pos.ne']
      rw [h_den_norm]
      change (R ^ 2 - r ^ 2) / (R - r) ^ 2 = (R + r) / (R - r)
      field_simp [h_sub_pos.ne']
      ring
    have h_att := (harnackDist_ineq_of_nonneg isOpen_ball h_conn hz₀_mem hz
      hh (fun w hw ↦ (hpos w hw).le)).1
    have hd_pos : 0 < harnackDist (ball z₀ R) z₀ z :=
      harnackDist_pos isOpen_ball h_conn hz₀_mem hz
    have hmul := mul_le_mul_of_nonneg_left h_att hd_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ hd_pos.ne', one_mul, hz₀_val, hz_val, mul_one] at hmul
    exact le_antisymm h_le hmul

/-- **Planar disk center formula** for the logarithmic Harnack pseudometric. -/
theorem logHarnackDist_complex_ball_center {z₀ z : ℂ} {R : ℝ} (hz : z ∈ ball z₀ R) :
    logHarnackDist (ball z₀ R) z₀ z = Real.log ((R + ‖z - z₀‖) / (R - ‖z - z₀‖)) := by
  rw [logHarnackDist_def, harnackDist_complex_ball_center hz]

/-- Explicit evaluation on the unit disk: `harnackDist (ball (0 : ℂ) 1) 0 (1 / 2) = 3`. -/
theorem harnackDist_unitDisk_zero_half :
    harnackDist (ball (0 : ℂ) 1) 0 (1 / 2) = 3 := by
  have hz : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball, dist_zero_right]
    norm_num
  rw [harnackDist_complex_ball_center hz]
  norm_num

/-- Strict domain monotonicity witness: `harnackDist (ball (0 : ℂ) 2) 0 (1 / 2) = 5 / 3 < 3`. -/
theorem harnackDist_ball_two_zero_half :
    harnackDist (ball (0 : ℂ) 2) 0 (1 / 2) = 5 / 3 ∧
      harnackDist (ball (0 : ℂ) 2) 0 (1 / 2) < harnackDist (ball (0 : ℂ) 1) 0 (1 / 2) := by
  have hz : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 2 := by
    rw [mem_ball, dist_zero_right]
    norm_num
  have hval : harnackDist (ball (0 : ℂ) 2) 0 (1 / 2) = 5 / 3 := by
    rw [harnackDist_complex_ball_center hz]
    norm_num
  refine ⟨hval, ?_⟩
  rw [hval, harnackDist_unitDisk_zero_half]
  norm_num

/-- Non-separability witness on the whole complex plane: `harnackDist Set.univ 0 1 = 1` despite
`0 ≠ 1`. -/
theorem harnackDist_complex_univ_zero_one :
    harnackDist (Set.univ : Set ℂ) 0 1 = 1 :=
  harnackDist_univ 0 1

/-- Sharpness of connectedness: on the disconnected union `ball (0 : ℂ) 1 ∪ ball 4 1`,
`admissibleHarnackConstants` between `0` and `4` is empty. -/
theorem admissibleHarnackConstants_two_balls_eq_empty :
    admissibleHarnackConstants (ball (0 : ℂ) 1 ∪ ball 4 1 : Set ℂ) 0 4 = ∅ := by
  ext d
  simp only [mem_empty_iff_false, iff_false]
  intro hd
  set h : ℂ → ℝ := fun ζ ↦ if ζ.re < 2 then d + 1 else 1
  have hh : HarmonicOnNhd h (ball (0 : ℂ) 1 ∪ ball 4 1) := by
    rintro ζ (hζ | hζ)
    · have hev : h =ᶠ[𝓝 ζ] fun _ ↦ d + 1 := by
        filter_upwards [isOpen_ball.mem_nhds hζ] with w hw
        have hre : w.re < 2 := by
          have : w.re ≤ ‖w‖ := Complex.re_le_norm w
          have hw' : ‖w‖ < 1 := by simpa [mem_ball, dist_zero_right] using hw
          linarith
        simp [h, hre]
      exact (harmonicAt_congr_nhds hev).2 (harmonicAt_const (d + 1) : HarmonicAt _ ζ)
    · have hev : h =ᶠ[𝓝 ζ] fun _ ↦ 1 := by
        filter_upwards [isOpen_ball.mem_nhds hζ] with w hw
        have hre : ¬ w.re < 2 := by
          have hw' : ‖w - 4‖ < 1 := by simpa [mem_ball, dist_eq_norm] using hw
          have hsub : |(4 - w).re| ≤ ‖4 - w‖ := Complex.abs_re_le_norm (4 - w)
          have h4w : ‖4 - w‖ < 1 := by rwa [norm_sub_rev]
          have h4re : (4 - w).re < 1 := by linarith [le_abs_self (4 - w).re]
          have : (4 : ℝ) - w.re = (4 - w).re := by simp
          linarith
        simp [h, hre]
      exact (harmonicAt_congr_nhds hev).2 (harmonicAt_const (1 : ℝ) : HarmonicAt _ ζ)
  have hpos : ∀ ζ ∈ (ball (0 : ℂ) 1 ∪ ball 4 1 : Set ℂ), 0 < h ζ := by
    intro ζ _
    dsimp [h]
    split_ifs <;> linarith [hd.1]
  have hineq := (hd.2 h hh hpos).2
  have h0 : h 0 = d + 1 := by simp [h]
  have h4 : h 4 = 1 := by
    dsimp [h]
    rw [ite_eq_right]
    intro hlt
    exfalso
    revert hlt
    norm_num
  rw [h0, h4, mul_one] at hineq
  linarith

/-- Sharpness of connectedness: on `ball (0 : ℂ) 1 ∪ ball 4 1`, `harnackDist` between `0` and `4`
collapses to `0 < 1` under the totalized real infimum. -/
theorem harnackDist_two_balls_eq_zero :
    harnackDist (ball (0 : ℂ) 1 ∪ ball 4 1 : Set ℂ) 0 4 = 0 := by
  rw [harnackDist_def, admissibleHarnackConstants_two_balls_eq_empty, Real.sInf_empty]

end EvaluationsAndWitnesses

end PaperLib.PotentialTheory

end
