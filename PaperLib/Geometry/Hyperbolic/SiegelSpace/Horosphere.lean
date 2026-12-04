/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Hyperbolic.SiegelSpace.Metric
public import PaperLib.Geometry.Metric.Busemann
public import Mathlib.Analysis.SpecialFunctions.Arsinh

/-!
# Horospheres, Vertical Geodesic, Busemann Function, and Uniformly Translating Parabolics

This module develops horospherical geometry on Siegel complex hyperbolic space
`ComplexHyperbolic.SiegelSpace E`: the horospheres centered at $\infty$
(`PaperLib.ComplexHyperbolic.horosphere`), the unit-speed vertical geodesic line
(`PaperLib.ComplexHyperbolic.verticalGeodesic`), closest-point horospherical projection
(`PaperLib.ComplexHyperbolic.horosphereProj`), the closed-form Busemann function
(`PaperLib.ComplexHyperbolic.busemannRay_verticalGeodesic`), simple transitivity and
equivariance of the Siegel Heisenberg group on each horosphere, and the sharp central
characterization of uniformly translating parabolics
(`PaperLib.ComplexHyperbolic.hasConstantDisplacementOn_iff_horiz_eq_zero`,
`PaperLib.ComplexHyperbolic.hasConstantDisplacementOn_iff_mem_center`).

All results are proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.ComplexHyperbolic.horosphere`: horosphere $\mathcal{H}_s = \{p \mid h(p) = s\}$
  centered at $\infty$.
- `PaperLib.ComplexHyperbolic.verticalGeodesic`: unit-speed vertical geodesic line
  $\gamma_\infty(t) = (\tfrac{1}{2} e^{2t}, 0)$.
- `PaperLib.ComplexHyperbolic.horosphereProj`: closest-point projection $\pi_s$ onto
  $\mathcal{H}_s$ ($s > 0$).
- `PaperLib.ComplexHyperbolic.HasConstantDisplacementOn`: predicate asserting that a Heisenberg
  element $\zeta$ translates every point of $\mathcal{H}_s$ by the same distance.

## Main results

- `PaperLib.ComplexHyperbolic.mem_horosphere_iff`,
  `PaperLib.ComplexHyperbolic.horosphere_nonempty_of_pos`,
  `PaperLib.ComplexHyperbolic.nonempty_horosphere_iff`,
  `PaperLib.ComplexHyperbolic.horosphere_eq_empty_of_nonpos`,
  `PaperLib.ComplexHyperbolic.disjoint_horosphere`: basic properties of horospheres.
- `PaperLib.ComplexHyperbolic.height_verticalGeodesic`,
  `PaperLib.ComplexHyperbolic.dist_verticalGeodesic`,
  `PaperLib.ComplexHyperbolic.isIsometricLine_verticalGeodesic`,
  `PaperLib.ComplexHyperbolic.verticalGeodesic_injective`: vertical geodesic calibration and
  isometric line theorem.
- `PaperLib.ComplexHyperbolic.horosphereProj_mem_horosphere`,
  `PaperLib.ComplexHyperbolic.horosphereProj_of_mem`,
  `PaperLib.ComplexHyperbolic.horosphereProj_eq_self_iff`,
  `PaperLib.ComplexHyperbolic.horosphereProj_horosphereProj`,
  `PaperLib.ComplexHyperbolic.horosphereProj_verticalGeodesic`,
  `PaperLib.ComplexHyperbolic.horosphereProj_smul`,
  `PaperLib.ComplexHyperbolic.half_abs_log_div_height_le_dist`,
  `PaperLib.ComplexHyperbolic.dist_horosphereProj`,
  `PaperLib.ComplexHyperbolic.dist_horosphereProj_le`,
  `PaperLib.ComplexHyperbolic.dist_eq_dist_horosphereProj_iff`: closest-point projection and
  height-ratio distance lower bound.
- `PaperLib.ComplexHyperbolic.smul_mem_horosphere_iff`,
  `PaperLib.ComplexHyperbolic.existsUnique_smul_eq_of_mem_horosphere`,
  `PaperLib.ComplexHyperbolic.cosh_dist_smul_of_mem_horosphere`,
  `PaperLib.ComplexHyperbolic.busemannRay_verticalGeodesic_smul`,
  `PaperLib.ComplexHyperbolic.busemannRay_verticalGeodesic`,
  `PaperLib.ComplexHyperbolic.mem_horosphere_iff_busemannRay_eq`: Heisenberg transitivity and
  closed-form Busemann function evaluation.
- `PaperLib.ComplexHyperbolic.hasConstantDisplacementOn_of_nonpos`,
  `PaperLib.ComplexHyperbolic.hasConstantDisplacementOn_one`,
  `PaperLib.ComplexHyperbolic.hasConstantDisplacementOn_inv_iff`,
  `PaperLib.ComplexHyperbolic.dist_vertical_smul_of_mem_horosphere`,
  `PaperLib.ComplexHyperbolic.exists_lt_dist_smul_of_horiz_ne_zero`,
  `PaperLib.ComplexHyperbolic.hasConstantDisplacementOn_iff_horiz_eq_zero`,
  `PaperLib.ComplexHyperbolic.hasConstantDisplacementOn_iff_mem_center`,
  `PaperLib.ComplexHyperbolic.exists_ne_one_hasConstantDisplacementOn`,
  `PaperLib.ComplexHyperbolic.exists_not_hasConstantDisplacementOn`: central characterization of
  uniformly translating parabolic elements.

## References

* M. R. Bridson and A. Haefliger, *Metric Spaces of Non-Positive Curvature* (1999), Springer-Verlag,
  Berlin, Chapter II.8, ISBN 978-3-540-64324-1.
* W. M. Goldman, *Complex Hyperbolic Geometry* (1999), Oxford University Press, Chapters 3–4, ISBN
  0-19-853793-X.

## Tags

complex hyperbolic space, Siegel domain, horosphere, Busemann function, Heisenberg group, parabolic
-/

public section

namespace PaperLib.ComplexHyperbolic

open Filter Set
open _root_.ComplexHyperbolic
open scoped ComplexConjugate InnerProductSpace Topology

private lemma ofReal_sq_re (r : ℝ) : ((r : ℂ) ^ 2).re = r ^ 2 := by
  rw [← Complex.ofReal_pow, Complex.ofReal_re]

private lemma ofReal_sq_im (r : ℝ) : ((r : ℂ) ^ 2).im = 0 := by
  rw [← Complex.ofReal_pow, Complex.ofReal_im]

private lemma siegelSpace_height_eq {E : Type*} [SeminormedAddCommGroup E] (p : SiegelSpace E) :
    p.height = 2 * p.toDomain.1.1.re - ‖p.toDomain.1.2‖ ^ 2 := by
  rw [SiegelSpace.height_def, horosphereHeight_def]

section HorospheresDefs

/-- Horosphere $\mathcal{H}_s = \{p \in \mathcal{S}(E) \mid h(p) = s\}$ centered at $\infty$. -/
def horosphere (E : Type*) [SeminormedAddCommGroup E] (s : ℝ) : Set (SiegelSpace E) :=
  {p : SiegelSpace E | p.height = s}

variable {E : Type*} [SeminormedAddCommGroup E]

/-- Membership in `horosphere E s` means `p.height = s`. -/
@[simp, grind =] theorem mem_horosphere_iff {p : SiegelSpace E} {s : ℝ} :
    p ∈ horosphere E s ↔ p.height = s := Iff.rfl

/-- Every horosphere `horosphere E s` of positive height $s > 0$ is nonempty. -/
theorem horosphere_nonempty_of_pos {s : ℝ} (hs : 0 < s) : (horosphere E s).Nonempty :=
  ⟨SiegelSpace.ofDomain ⟨(((s / 2 : ℝ) : ℂ), 0), by
      rw [mem_siegelDomain_iff_horosphereHeight_pos, horosphereHeight_mk, Complex.ofReal_re,
        norm_zero]; linarith⟩,
    by rw [mem_horosphere_iff, SiegelSpace.height_ofDomain, horosphereHeight_mk,
         Complex.ofReal_re, norm_zero]; ring⟩

/-- A horosphere of nonpositive height $s \le 0$ is empty since every point of `SiegelSpace E`
has strictly positive height. -/
@[simp] theorem horosphere_eq_empty_of_nonpos {s : ℝ} (hs : s ≤ 0) : horosphere E s = ∅ := by
  ext p
  simp only [mem_horosphere_iff, mem_empty_iff_false, iff_false]
  linarith [p.height_pos]

/-- `horosphere E s` is nonempty if and only if $s > 0$. -/
@[simp] theorem nonempty_horosphere_iff {s : ℝ} : (horosphere E s).Nonempty ↔ 0 < s := by
  refine ⟨fun ⟨p, hp⟩ ↦ ?_, horosphere_nonempty_of_pos⟩
  rw [mem_horosphere_iff] at hp
  exact hp ▸ p.height_pos

/-- Distinct heights determine disjoint horospheres. -/
theorem disjoint_horosphere {s s' : ℝ} (h : s ≠ s') :
    Disjoint (horosphere E s) (horosphere E s') :=
  Set.disjoint_left.mpr fun _ hp hp' ↦ h ((mem_horosphere_iff.mp hp).symm.trans hp')

/-- Unit-speed vertical geodesic line $\gamma_\infty(t) = (\tfrac{1}{2} e^{2t}, 0)$. -/
noncomputable def verticalGeodesic (t : ℝ) : SiegelSpace E :=
  SiegelSpace.ofDomain ⟨(((Real.exp (2 * t) / 2 : ℝ) : ℂ), 0), by
    rw [mem_siegelDomain_iff_horosphereHeight_pos, horosphereHeight_mk, Complex.ofReal_re,
      norm_zero]; linarith [Real.exp_pos (2 * t)]⟩

/-- Domain coordinate representation of `verticalGeodesic t`. -/
@[simp, grind =] theorem toDomain_val_verticalGeodesic (t : ℝ) :
    (verticalGeodesic t : SiegelSpace E).toDomain.1 =
      (((Real.exp (2 * t) / 2 : ℝ) : ℂ), 0) := by rfl

/-- The vertical geodesic line satisfies $h(\gamma_\infty(t)) = e^{2t}$. -/
@[simp, grind =] theorem height_verticalGeodesic (t : ℝ) :
    (verticalGeodesic (E := E) t).height = Real.exp (2 * t) := by
  rw [SiegelSpace.height_def, toDomain_val_verticalGeodesic, horosphereHeight_mk,
    Complex.ofReal_re, norm_zero]; ring

/-- For every $t \in \mathbb{R}$, `verticalGeodesic t` lies in `horosphere E (Real.exp (2 * t))`.
-/
theorem verticalGeodesic_mem_horosphere (t : ℝ) :
    verticalGeodesic (E := E) t ∈ horosphere E (Real.exp (2 * t)) :=
  height_verticalGeodesic t

/-- Closest-point projection $\pi_s(z_0, w) = (z_0 + \tfrac{1}{2}(s - h(z_0, w)), w)$. -/
noncomputable def horosphereProj {s : ℝ} (hs : 0 < s) (p : SiegelSpace E) : SiegelSpace E :=
  SiegelSpace.ofDomain ⟨(p.toDomain.1.1 + (((s - p.height) / 2 : ℝ) : ℂ), p.toDomain.1.2), by
    rw [mem_siegelDomain_iff_horosphereHeight_pos, horosphereHeight_mk, Complex.add_re,
      Complex.ofReal_re]
    have hp := siegelSpace_height_eq p
    linarith⟩

/-- Domain coordinate representation of `horosphereProj hs p`. -/
@[simp, grind =] theorem toDomain_val_horosphereProj {s : ℝ} (hs : 0 < s) (p : SiegelSpace E) :
    (horosphereProj hs p).toDomain.1 =
      (p.toDomain.1.1 + (((s - p.height) / 2 : ℝ) : ℂ), p.toDomain.1.2) := by rfl

/-- `horosphereProj hs p` lies in `horosphere E s`. -/
theorem horosphereProj_mem_horosphere {s : ℝ} (hs : 0 < s) (p : SiegelSpace E) :
    horosphereProj hs p ∈ horosphere E s := by
  rw [mem_horosphere_iff, SiegelSpace.height_def, toDomain_val_horosphereProj, horosphereHeight_mk,
    Complex.add_re, Complex.ofReal_re]
  have hp := siegelSpace_height_eq p
  linarith

/-- The horospherical height of `horosphereProj hs p` equals `s`. -/
@[simp, grind =] theorem height_horosphereProj {s : ℝ} (hs : 0 < s) (p : SiegelSpace E) :
    (horosphereProj hs p).height = s := horosphereProj_mem_horosphere hs p

/-- `horosphereProj hs` fixes every point already in `horosphere E s`. -/
@[simp] theorem horosphereProj_of_mem {s : ℝ} (hs : 0 < s) {p : SiegelSpace E}
    (hp : p ∈ horosphere E s) : horosphereProj hs p = p := by
  apply SiegelSpace.ext
  rw [toDomain_val_horosphereProj, mem_horosphere_iff.mp hp, sub_self, zero_div,
    Complex.ofReal_zero, add_zero]

/-- `horosphereProj hs p = p` if and only if $p \in \mathcal{H}_s$. -/
theorem horosphereProj_eq_self_iff {s : ℝ} (hs : 0 < s) {p : SiegelSpace E} :
    horosphereProj hs p = p ↔ p ∈ horosphere E s :=
  ⟨fun h ↦ h ▸ horosphereProj_mem_horosphere hs p, horosphereProj_of_mem hs⟩

/-- Iterated horospherical projection collapses to the outer height $s$. -/
@[simp] theorem horosphereProj_horosphereProj {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (p : SiegelSpace E) : horosphereProj hs (horosphereProj ht p) = horosphereProj hs p := by
  apply SiegelSpace.ext
  simp only [toDomain_val_horosphereProj, height_horosphereProj]
  refine Prod.ext ?_ rfl
  push_cast
  ring

/-- Projecting `verticalGeodesic s` onto height $e^{2t}$ yields `verticalGeodesic t`. -/
theorem horosphereProj_verticalGeodesic (s t : ℝ) :
    horosphereProj (Real.exp_pos (2 * t)) (verticalGeodesic (E := E) s) =
      verticalGeodesic t := by
  apply SiegelSpace.ext
  rw [toDomain_val_horosphereProj, toDomain_val_verticalGeodesic, height_verticalGeodesic,
    toDomain_val_verticalGeodesic]
  exact Prod.ext
    (Complex.ext (by simp only [Complex.add_re, Complex.ofReal_re]; ring)
      (by simp only [Complex.add_im, Complex.ofReal_im, add_zero]))
    rfl

end HorospheresDefs

section HorospheresAndParabolics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The action of `SiegelHeisenberg E` preserves every horosphere `horosphere E s`. -/
theorem smul_mem_horosphere_iff {p : SiegelSpace E} {s : ℝ} (ζ : SiegelHeisenberg E) :
    ζ • p ∈ horosphere E s ↔ p ∈ horosphere E s := by
  rw [mem_horosphere_iff, mem_horosphere_iff, SiegelSpace.height_smul]

/-- Simple transitivity of `SiegelHeisenberg E` on any horosphere $\mathcal{H}_s$. -/
theorem existsUnique_smul_eq_of_mem_horosphere {s : ℝ} {p q : SiegelSpace E}
    (hp : p ∈ horosphere E s) (hq : q ∈ horosphere E s) :
    ∃! ζ : SiegelHeisenberg E, ζ • p = q := by
  have hheight : horosphereHeight p.toDomain.1 = horosphereHeight q.toDomain.1 := by
    rw [← SiegelSpace.height_def, ← SiegelSpace.height_def, mem_horosphere_iff.mp hp,
      mem_horosphere_iff.mp hq]
  obtain ⟨ζ, hζ, huniq⟩ := existsUnique_smul_eq_of_horosphereHeight_eq hheight
  exact ⟨ζ, SiegelSpace.ext hζ, fun ζ' hζ' ↦ huniq ζ' (congrArg (fun x ↦ x.toDomain.1) hζ')⟩

/-- `horosphereProj hs` commutes with the horospherical translation action of
`SiegelHeisenberg E`. -/
theorem horosphereProj_smul {s : ℝ} (hs : 0 < s) (ζ : SiegelHeisenberg E) (p : SiegelSpace E) :
    horosphereProj hs (ζ • p) = ζ • horosphereProj hs p := by
  apply SiegelSpace.ext
  rw [toDomain_val_horosphereProj, SiegelSpace.toDomain_val_smul, SiegelSpace.toDomain_val_smul,
    toDomain_val_horosphereProj, SiegelSpace.height_smul]
  refine Prod.ext ?_ ?_
  · simp only [fst_smul_ambient]; ring
  · simp only [snd_smul_ambient]

private lemma cosh_half_abs_log_div {s s' : ℝ} (hs : 0 < s) (hs' : 0 < s') :
    Real.cosh ((1 / 2) * |Real.log (s / s')|) = (s + s') / (2 * Real.sqrt (s * s')) := by
  rw [show (1 / 2 : ℝ) * |Real.log (s / s')| = |(1 / 2 : ℝ) * Real.log (s / s')| by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)], Real.cosh_abs]
  set a := Real.sqrt s
  set b := Real.sqrt s'
  have ha := Real.sqrt_pos.mpr hs
  have hb := Real.sqrt_pos.mpr hs'
  rw [show (1 / 2 : ℝ) * Real.log (s / s') = Real.log (a / b) by
      rw [Real.log_div ha.ne' hb.ne', Real.log_sqrt hs.le, Real.log_sqrt hs'.le,
        Real.log_div hs.ne' hs'.ne']; ring,
    Real.cosh_eq, ← Real.log_inv, inv_div, Real.exp_log (div_pos ha hb),
    Real.exp_log (div_pos hb ha), Real.sqrt_mul hs.le s']
  calc (a / b + b / a) / 2 = (a ^ 2 + b ^ 2) / (2 * (a * b)) := by field_simp [ha.ne', hb.ne']
    _ = (s + s') / (2 * (a * b)) := by rw [Real.sq_sqrt hs.le, Real.sq_sqrt hs'.le]

private lemma neg_re_siegelForm_siegelLift_eq (p q : SiegelSpace E) :
    -(siegelForm (siegelLift p.toDomain.1) (siegelLift q.toDomain.1)).re =
      (p.height + q.height + ‖p.toDomain.1.2 - q.toDomain.1.2‖ ^ 2) / 2 := by
  rw [siegelForm_siegelLift]
  have hsub : ‖p.toDomain.1.2 - q.toDomain.1.2‖ ^ 2 =
      ‖p.toDomain.1.2‖ ^ 2 - 2 * (⟪p.toDomain.1.2, q.toDomain.1.2⟫_ℂ).re +
        ‖q.toDomain.1.2‖ ^ 2 := by
    rw [norm_sub_sq (𝕜 := ℂ)]
    simp only [RCLike.re_to_complex]
  have hp := siegelSpace_height_eq p
  have hq := siegelSpace_height_eq q
  simp only [Complex.add_re, Complex.neg_re, Complex.star_def, Complex.conj_re]
  linarith

/-- Horospherical height-ratio lower bound
$\tfrac{1}{2}\bigl|\log(h(p)/h(q))\bigr| \le d(p, q)$. -/
theorem half_abs_log_div_height_le_dist (p q : SiegelSpace E) :
    (1 / 2) * |Real.log (p.height / q.height)| ≤ dist p q := by
  have hp := p.height_pos
  have hq := q.height_pos
  have hsqrt := Real.sqrt_pos.mpr (mul_pos hp hq)
  have hnorm : (p.height + q.height) / 2 ≤
      ‖siegelForm (siegelLift p.toDomain.1) (siegelLift q.toDomain.1)‖ := by
    have hre := neg_re_siegelForm_siegelLift_eq p q
    have habs := Complex.abs_re_le_norm
      (siegelForm (siegelLift p.toDomain.1) (siegelLift q.toDomain.1))
    linarith [neg_le_abs (siegelForm (siegelLift p.toDomain.1) (siegelLift q.toDomain.1)).re,
      sq_nonneg ‖p.toDomain.1.2 - q.toDomain.1.2‖]
  have hcosh_le : Real.cosh ((1 / 2) * |Real.log (p.height / q.height)|) ≤
      Real.cosh (dist p q) := by
    rw [cosh_half_abs_log_div hp hq, SiegelSpace.cosh_dist]
    exact (by ring : (p.height + q.height) / (2 * Real.sqrt (p.height * q.height)) =
      ((p.height + q.height) / 2) / Real.sqrt (p.height * q.height)).trans_le
      (div_le_div_of_nonneg_right hnorm hsqrt.le)
  have har := (Real.arcosh_le_arcosh (Real.cosh_pos _) (Real.cosh_pos _)).mpr hcosh_le
  have hd_nn : 0 ≤ dist p q := dist_nonneg
  rwa [Real.arcosh_cosh (by positivity), Real.arcosh_cosh hd_nn] at har

/-- Exact distance $d(p, \pi_s(p)) = \tfrac{1}{2}\bigl|\log(h(p)/s)\bigr|$. -/
theorem dist_horosphereProj {s : ℝ} (hs : 0 < s) (p : SiegelSpace E) :
    dist p (horosphereProj hs p) = (1 / 2) * |Real.log (p.height / s)| := by
  have hp := p.height_pos
  have hform : siegelForm (siegelLift p.toDomain.1)
      (siegelLift (horosphereProj hs p).toDomain.1) = -(((p.height + s) / 2 : ℝ) : ℂ) := by
    rw [siegelForm_siegelLift, toDomain_val_horosphereProj]
    refine Complex.ext ?_ (by simp [ofReal_sq_im])
    have hp_def := siegelSpace_height_eq p
    simp only [Complex.add_re, Complex.neg_re, Complex.star_def, Complex.conj_re,
      Complex.ofReal_re, inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap, ofReal_sq_re]
    linarith
  have hd_nn : 0 ≤ dist p (horosphereProj hs p) := dist_nonneg
  have hnn : (0 : ℝ) ≤ (1 / 2) * |Real.log (p.height / s)| := by positivity
  refine Real.cosh_injOn hd_nn hnn ?_
  rw [SiegelSpace.cosh_dist, height_horosphereProj, hform, norm_neg, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), cosh_half_abs_log_div hp hs]
  ring

/-- `horosphereProj hs p` minimizes distance from $p$ among all points $q \in \mathcal{H}_s$. -/
theorem dist_horosphereProj_le {s : ℝ} (hs : 0 < s) (p : SiegelSpace E) {q : SiegelSpace E}
    (hq : q ∈ horosphere E s) : dist p (horosphereProj hs p) ≤ dist p q := by
  rw [dist_horosphereProj hs p, ← mem_horosphere_iff.mp hq]
  exact half_abs_log_div_height_le_dist p q

/-- Unique closest-point characterization of `horosphereProj hs p` on $\mathcal{H}_s$. -/
theorem dist_eq_dist_horosphereProj_iff {s : ℝ} (hs : 0 < s) (p : SiegelSpace E)
    {q : SiegelSpace E} (hq : q ∈ horosphere E s) :
    dist p q = dist p (horosphereProj hs p) ↔ q = horosphereProj hs p := by
  refine ⟨fun hd ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hp := p.height_pos
  have hqh : q.height = s := hq
  have hsqrt := Real.sqrt_pos.mpr (mul_pos hp hs)
  -- Step 1: Equate `cosh` distances to force `‖Z‖ = (p.height + s) / 2`.
  have hcosh := congrArg Real.cosh hd
  rw [SiegelSpace.cosh_dist, hqh, dist_horosphereProj hs p, cosh_half_abs_log_div hp hs] at hcosh
  set Z := siegelForm (siegelLift p.toDomain.1) (siegelLift q.toDomain.1)
  have hnorm : ‖Z‖ = (p.height + s) / 2 := by
    have hmul := congrArg (· * Real.sqrt (p.height * s)) hcosh
    rw [div_mul_cancel₀ _ hsqrt.ne'] at hmul
    exact hmul.trans (by field_simp [hsqrt.ne'])
  -- Step 2: Deduce `Z.im = 0` and horizontal equality `q.2 = p.2`.
  have hZ_sq : Z.re ^ 2 + Z.im ^ 2 = ((p.height + s) / 2) ^ 2 := by
    rw [← hnorm, Complex.sq_norm, Complex.normSq_apply]; ring
  have hZ_re : -Z.re = (p.height + s + ‖p.toDomain.1.2 - q.toDomain.1.2‖ ^ 2) / 2 := by
    simpa only [hqh] using neg_re_siegelForm_siegelLift_eq p q
  have hpos : 0 < (p.height + s) / 2 := by positivity
  have him_zero : Z.im = 0 := sq_eq_zero_iff.mp
    (by nlinarith [sq_nonneg Z.im, sq_nonneg ‖p.toDomain.1.2 - q.toDomain.1.2‖])
  have hw_eq : q.toDomain.1.2 = p.toDomain.1.2 :=
    (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [him_zero])))).symm
  -- Step 3: Match imaginary and real parts of the first coordinate.
  have hZ_im : Z.im = p.toDomain.1.1.im - q.toDomain.1.1.im := by
    dsimp only [Z]
    rw [siegelForm_siegelLift, hw_eq, inner_self_eq_norm_sq_to_K]
    simp only [Complex.coe_algebraMap, Complex.add_im, Complex.neg_im, Complex.star_def,
      Complex.conj_im, ofReal_sq_im]
    ring
  have hq_re : q.toDomain.1.1.re = p.toDomain.1.1.re + (s - p.height) / 2 := by
    have hp_def := siegelSpace_height_eq p
    have hq_def := siegelSpace_height_eq q
    rw [hqh, hw_eq] at hq_def
    linarith
  apply SiegelSpace.ext
  rw [toDomain_val_horosphereProj]
  refine Prod.ext (Complex.ext (by simp [hq_re]) ?_) hw_eq
  simp only [Complex.add_im, Complex.ofReal_im, add_zero]
  linarith

/-- Distance formula along `verticalGeodesic`:
$d(\gamma_\infty(s), \gamma_\infty(t)) = |s - t|$. -/
theorem dist_verticalGeodesic (s t : ℝ) :
    dist (verticalGeodesic (E := E) s) (verticalGeodesic (E := E) t) = |s - t| := by
  rw [← horosphereProj_verticalGeodesic s t, dist_horosphereProj (Real.exp_pos (2 * t)),
    height_verticalGeodesic, ← Real.exp_sub, show 2 * s - 2 * t = 2 * (s - t) by ring,
    Real.log_exp, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  ring

/-- The vertical curve $\gamma_\infty$ is a unit-speed isometric geodesic line. -/
theorem isIsometricLine_verticalGeodesic :
    Metric.IsIsometricLine (verticalGeodesic (E := E)) :=
  Metric.isIsometricLine_iff.mpr (dist_verticalGeodesic (E := E))

/-- The vertical geodesic line $\gamma_\infty : \mathbb{R} \to \mathcal{S}(E)$ is injective. -/
theorem verticalGeodesic_injective : Function.Injective (verticalGeodesic (E := E)) :=
  (Metric.isIsometricLine_iff_isometry.mp (isIsometricLine_verticalGeodesic (E := E))).injective

/-- Exact horospherical displacement formula on $\mathcal{H}_s$. -/
theorem cosh_dist_smul_of_mem_horosphere {s : ℝ} {p : SiegelSpace E}
    (hp : p ∈ horosphere E s) (ζ : SiegelHeisenberg E) :
    Real.cosh (dist p (ζ • p)) =
      Real.sqrt ((s + (1 / 2) * ‖ζ.horiz‖ ^ 2) ^ 2 +
        (2 * (⟪p.toDomain.1.2, ζ.horiz⟫_ℂ).im - ζ.vert) ^ 2) / s := by
  have hs : 0 < s := hp ▸ p.height_pos
  rw [SiegelSpace.cosh_dist, SiegelSpace.height_smul, mem_horosphere_iff.mp hp,
    Real.sqrt_mul_self hs.le]
  congr 1
  set Z := siegelForm (siegelLift p.toDomain.1) (siegelLift (ζ • p).toDomain.1)
  have hZ_re : Z.re = -(s + (1 / 2) * ‖ζ.horiz‖ ^ 2) := by
    dsimp only [Z]
    rw [SiegelSpace.toDomain_val_smul, siegelForm_siegelLift, fst_smul_ambient, snd_smul_ambient,
      inner_add_right]
    have hs_eq : 2 * p.toDomain.1.1.re - ‖p.toDomain.1.2‖ ^ 2 = s := by
      rw [← siegelSpace_height_eq p]; exact hp
    simp only [Complex.add_re, Complex.neg_re, Complex.star_def, Complex.conj_re,
      Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap,
      ← inner_conj_symm (𝕜 := ℂ) ζ.horiz p.toDomain.1.2, ofReal_sq_re, ofReal_sq_im]
    norm_num
    linarith
  have hZ_im : Z.im = 2 * (⟪p.toDomain.1.2, ζ.horiz⟫_ℂ).im - ζ.vert := by
    dsimp only [Z]
    rw [SiegelSpace.toDomain_val_smul, siegelForm_siegelLift, fst_smul_ambient, snd_smul_ambient,
      inner_add_right, inner_self_eq_norm_sq_to_K]
    simp only [Complex.add_im, Complex.neg_im, Complex.star_def, Complex.conj_im,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.coe_algebraMap, ← inner_conj_symm (𝕜 := ℂ) ζ.horiz p.toDomain.1.2,
      ofReal_sq_im]
    norm_num
    ring
  rw [← Real.sqrt_sq (norm_nonneg Z), Complex.sq_norm, Complex.normSq_apply,
    show Z.re * Z.re + Z.im * Z.im = Z.re ^ 2 + Z.im ^ 2 by ring, hZ_re, hZ_im, neg_sq]

private lemma tendsto_dist_verticalGeodesic_smul (ξ : SiegelHeisenberg E) :
    Tendsto (fun t : ℝ ↦ dist (verticalGeodesic (E := E) t) (ξ • verticalGeodesic (E := E) t))
      atTop (𝓝 0) := by
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-2 * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0))
  have harg : Tendsto (fun t : ℝ ↦ Real.sqrt ((1 + (1 / 2 * ‖ξ.horiz‖ ^ 2) *
      Real.exp (-2 * t)) ^ 2 + (ξ.vert * Real.exp (-2 * t)) ^ 2)) atTop (𝓝 1) := by
    have h1 := ((tendsto_const_nhds (x := (1 : ℝ)).add
      ((tendsto_const_nhds (x := 1 / 2 * ‖ξ.horiz‖ ^ 2)).mul hexp)).pow 2).add
      (((tendsto_const_nhds (x := ξ.vert)).mul hexp).pow 2)
    simpa using h1.sqrt
  have hc : ContinuousWithinAt Real.arcosh (Ici 1) 1 :=
    Real.continuousOn_arcosh 1 (mem_Ici.mpr le_rfl)
  have har := hc.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ harg
    (Eventually.of_forall fun t ↦ by
      change 1 ≤ Real.sqrt _
      have hnn : 0 ≤ 1 / 2 * ‖ξ.horiz‖ ^ 2 * Real.exp (-2 * t) := by positivity
      exact Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt (by
        nlinarith [sq_nonneg (1 / 2 * ‖ξ.horiz‖ ^ 2 * Real.exp (-2 * t)),
          sq_nonneg (ξ.vert * Real.exp (-2 * t))]))))
  rw [Real.arcosh_zero] at har
  refine har.congr fun t ↦ ?_
  have hd_nn : 0 ≤ dist (verticalGeodesic (E := E) t) (ξ • verticalGeodesic (E := E) t) :=
    dist_nonneg
  rw [← Real.arcosh_cosh hd_nn,
    cosh_dist_smul_of_mem_horosphere (height_verticalGeodesic (E := E) t) ξ]
  simp only [toDomain_val_verticalGeodesic, inner_zero_left, Complex.zero_im, mul_zero,
    zero_sub, neg_sq]
  refine congrArg Real.arcosh ((eq_div_iff (Real.exp_pos (2 * t)).ne').mpr ?_)
  have he1 : Real.exp (2 * t) * Real.exp (-2 * t) = 1 := by
    rw [← Real.exp_add, show 2 * t + -2 * t = 0 by ring, Real.exp_zero]
  calc Real.sqrt ((1 + 1 / 2 * ‖ξ.horiz‖ ^ 2 * Real.exp (-2 * t)) ^ 2 +
          (ξ.vert * Real.exp (-2 * t)) ^ 2) * Real.exp (2 * t)
    _ = Real.sqrt (((1 + 1 / 2 * ‖ξ.horiz‖ ^ 2 * Real.exp (-2 * t)) ^ 2 +
          (ξ.vert * Real.exp (-2 * t)) ^ 2) * Real.exp (2 * t) ^ 2) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (Real.exp_pos (2 * t)).le]
    _ = Real.sqrt ((Real.exp (2 * t) + 1 / 2 * ‖ξ.horiz‖ ^ 2) ^ 2 + ξ.vert ^ 2) :=
        congrArg Real.sqrt <| by
          calc ((1 + 1 / 2 * ‖ξ.horiz‖ ^ 2 * Real.exp (-2 * t)) ^ 2 +
                  (ξ.vert * Real.exp (-2 * t)) ^ 2) * Real.exp (2 * t) ^ 2
            _ = (Real.exp (2 * t) * 1 + 1 / 2 * ‖ξ.horiz‖ ^ 2 *
                  (Real.exp (2 * t) * Real.exp (-2 * t))) ^ 2 +
                (ξ.vert * (Real.exp (2 * t) * Real.exp (-2 * t))) ^ 2 := by ring
            _ = (Real.exp (2 * t) + 1 / 2 * ‖ξ.horiz‖ ^ 2) ^ 2 + ξ.vert ^ 2 := by
                rw [he1]; ring

/-- The Busemann function of `verticalGeodesic` is invariant under the left action of
`SiegelHeisenberg E`. -/
theorem busemannRay_verticalGeodesic_smul (ζ : SiegelHeisenberg E) (p : SiegelSpace E) :
    Metric.busemannRay (verticalGeodesic (E := E)) (ζ • p) =
      Metric.busemannRay (verticalGeodesic (E := E)) p := by
  have hline := isIsometricLine_verticalGeodesic (E := E)
  have h_le : ∀ (ξ : SiegelHeisenberg E) (q : SiegelSpace E),
      Metric.busemannRay (verticalGeodesic (E := E)) (ξ • q) ≤
        Metric.busemannRay (verticalGeodesic (E := E)) q := fun ξ q ↦ by
    have hsum : Tendsto
        (fun t : ℝ ↦ (dist q (verticalGeodesic (E := E) t) - t) +
          dist (verticalGeodesic (E := E) t) (ξ • verticalGeodesic (E := E) t))
        atTop (𝓝 (Metric.busemannRay (verticalGeodesic (E := E)) q)) := by
      simpa only [add_zero] using
        (Metric.tendsto_dist_sub_busemannRay hline.isIsometricRay q).add
          (tendsto_dist_verticalGeodesic_smul (E := E) ξ)
    refine le_of_tendsto_of_tendsto
      (Metric.tendsto_dist_sub_busemannRay hline.isIsometricRay (ξ • q))
      hsum (Eventually.of_forall fun t ↦ ?_)
    have htri := dist_triangle (ξ • q) (ξ • verticalGeodesic (E := E) t)
      (verticalGeodesic (E := E) t)
    rw [dist_smul, dist_comm (ξ • verticalGeodesic (E := E) t)] at htri
    linarith
  exact le_antisymm (h_le ζ p) (by simpa only [inv_smul_smul] using h_le ζ⁻¹ (ζ • p))

/-- Closed-form evaluation of the Busemann function of `verticalGeodesic` on `SiegelSpace E`:
$b_{\gamma_\infty}(p) = -\tfrac{1}{2}\log h(p)$. -/
theorem busemannRay_verticalGeodesic (p : SiegelSpace E) :
    Metric.busemannRay (verticalGeodesic (E := E)) p = -(1 / 2) * Real.log p.height := by
  have hline := isIsometricLine_verticalGeodesic (E := E)
  set s := p.height
  have hs := p.height_pos
  set u := (1 / 2 : ℝ) * Real.log s
  -- Step 1: Identify `p` on `horosphere E s` with a Heisenberg translate of `γ_∞(u)`.
  have hgu : verticalGeodesic (E := E) u ∈ horosphere E s := by
    rw [mem_horosphere_iff, height_verticalGeodesic, show 2 * u = Real.log s by dsimp [u]; ring,
      Real.exp_log hs]
  obtain ⟨ζ, hζ, -⟩ := existsUnique_smul_eq_of_mem_horosphere hgu (rfl : p ∈ horosphere E s)
  -- Step 2: Apply Heisenberg invariance and calibration along `verticalGeodesic`.
  rw [← hζ, busemannRay_verticalGeodesic_smul, ← Metric.busemannPos_def,
    Metric.busemannPos_apply_line hline]
  dsimp only [u]
  ring

/-- For $s > 0$, `horosphere E s` coincides with the level set
$\{p \in \mathcal{S}(E) \mid b_{\gamma_\infty}(p) = -\tfrac{1}{2}\log s\}$. -/
theorem mem_horosphere_iff_busemannRay_eq {s : ℝ} (hs : 0 < s) {p : SiegelSpace E} :
    p ∈ horosphere E s ↔
      Metric.busemannRay (verticalGeodesic (E := E)) p = -(1 / 2) * Real.log s := by
  rw [mem_horosphere_iff, busemannRay_verticalGeodesic]
  refine ⟨fun h ↦ by rw [h], fun h ↦ ?_⟩
  have hlog : Real.log p.height = Real.log s := by linarith
  exact (Real.log_injOn_pos p.height_pos hs) hlog

/-- $\zeta \in \mathfrak{N}(E)$ has constant displacement on $\mathcal{H}_s$ if
$d(p, \zeta \cdot p) = d(q, \zeta \cdot q)$ for all $p, q \in \mathcal{H}_s$. -/
def HasConstantDisplacementOn (ζ : SiegelHeisenberg E) (s : ℝ) : Prop :=
  ∀ ⦃p : SiegelSpace E⦄, p ∈ horosphere E s →
    ∀ ⦃q : SiegelSpace E⦄, q ∈ horosphere E s → dist p (ζ • p) = dist q (ζ • q)

/-- Logical characterization of `HasConstantDisplacementOn`. -/
@[grind =] theorem hasConstantDisplacementOn_iff {ζ : SiegelHeisenberg E} {s : ℝ} :
    HasConstantDisplacementOn ζ s ↔
      ∀ ⦃p : SiegelSpace E⦄, p ∈ horosphere E s →
        ∀ ⦃q : SiegelSpace E⦄, q ∈ horosphere E s → dist p (ζ • p) = dist q (ζ • q) := Iff.rfl

/-- Every $\zeta \in \mathfrak{N}(E)$ vacuously has constant displacement on $\mathcal{H}_s$ when
$s \le 0$ (since $\mathcal{H}_s = \emptyset$). -/
theorem hasConstantDisplacementOn_of_nonpos {s : ℝ} (hs : s ≤ 0) (ζ : SiegelHeisenberg E) :
    HasConstantDisplacementOn ζ s := by
  intro p hp
  rw [horosphere_eq_empty_of_nonpos hs] at hp
  exact False.elim hp

/-- The identity element `1 : SiegelHeisenberg E` has constant displacement on every horosphere. -/
@[simp] theorem hasConstantDisplacementOn_one (s : ℝ) :
    HasConstantDisplacementOn (1 : SiegelHeisenberg E) s := by
  intro p _ q _
  simp only [one_smul, dist_self]

/-- Constant displacement on $\mathcal{H}_s$ is invariant under inversion in
`SiegelHeisenberg E`. -/
@[simp] theorem hasConstantDisplacementOn_inv_iff (ζ : SiegelHeisenberg E) (s : ℝ) :
    HasConstantDisplacementOn ζ⁻¹ s ↔ HasConstantDisplacementOn ζ s := by
  have hdist (x : SiegelSpace E) : dist x (ζ⁻¹ • x) = dist x (ζ • x) := by
    rw [← dist_smul ζ x (ζ⁻¹ • x), smul_inv_smul, dist_comm]
  simp only [hasConstantDisplacementOn_iff, hdist]

/-- Vertical elements $(0, t) \in \mathfrak{N}(E)$ translate $\mathcal{H}_s$ uniformly by
$\mathrm{arsinh}(|t|/s)$. -/
theorem dist_vertical_smul_of_mem_horosphere {s : ℝ} {p : SiegelSpace E}
    (hp : p ∈ horosphere E s) (t : ℝ) :
    dist p ((⟨0, t⟩ : SiegelHeisenberg E) • p) = Real.arsinh (|t| / s) := by
  have hs : 0 < s := hp ▸ p.height_pos
  have hd_nn : 0 ≤ dist p ((⟨0, t⟩ : SiegelHeisenberg E) • p) := dist_nonneg
  refine Real.cosh_injOn hd_nn (Real.arsinh_nonneg_iff.mpr (by positivity)) ?_
  rw [cosh_dist_smul_of_mem_horosphere hp, Real.cosh_arsinh]
  simp only [norm_zero, inner_zero_right, Complex.zero_im, mul_zero, zero_sub, neg_sq]
  rw [show (s + 1 / 2 * (0 : ℝ) ^ 2) ^ 2 + t ^ 2 = s ^ 2 + t ^ 2 by ring,
    show 1 + (|t| / s) ^ 2 = (s ^ 2 + t ^ 2) / s ^ 2 by rw [div_pow, sq_abs]; field_simp [hs.ne'],
    Real.sqrt_div (by positivity), Real.sqrt_sq hs.le]

/-- Whenever $\zeta_{\mathrm{horiz}} \ne 0$, $p \mapsto d(p, \zeta \cdot p)$ is unbounded above on
$\mathcal{H}_s$ ($s > 0$). -/
theorem exists_lt_dist_smul_of_horiz_ne_zero {s : ℝ} (hs : 0 < s) {ζ : SiegelHeisenberg E}
    (hζ : ζ.horiz ≠ 0) (R : ℝ) : ∃ p ∈ horosphere E s, R < dist p (ζ • p) := by
  set b := ζ.horiz
  set t := ζ.vert
  have hb : 0 < ‖b‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hζ)
  -- Step 1: Choose `r` so `(2 r ‖b‖^2 + t)^2 ≥ (s M)^2` on `p := ((s + r^2 ‖b‖^2)/2, (i r) b)`.
  set M := Real.cosh (max R 0) + 1
  have hM_pos : 0 < M := by linarith [Real.cosh_pos (max R 0)]
  set r := (s * M + |t|) / (2 * ‖b‖ ^ 2)
  have hw_norm : ‖(Complex.I * (r : ℂ)) • b‖ ^ 2 = r ^ 2 * ‖b‖ ^ 2 := by
    rw [norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs,
      sq_abs]
  set p : SiegelSpace E :=
    SiegelSpace.ofDomain ⟨((((s + r ^ 2 * ‖b‖ ^ 2) / 2 : ℝ) : ℂ), (Complex.I * (r : ℂ)) • b), by
      rw [mem_siegelDomain_iff_horosphereHeight_pos, horosphereHeight_mk, Complex.ofReal_re,
        hw_norm]
      linarith⟩
  have hp_horo : p ∈ horosphere E s := by
    rw [mem_horosphere_iff, SiegelSpace.height_ofDomain, horosphereHeight_mk, Complex.ofReal_re,
      hw_norm]
    ring
  refine ⟨p, hp_horo, ?_⟩
  -- Step 2: Lower-bound `cosh (dist p (ζ • p))` by `M > cosh (max R 0)`.
  have hinner_im : (⟪p.toDomain.1.2, b⟫_ℂ).im = -r * ‖b‖ ^ 2 := by
    change (⟪(Complex.I * (r : ℂ)) • b, b⟫_ℂ).im = -r * ‖b‖ ^ 2
    rw [inner_smul_left, inner_self_eq_norm_sq_to_K, map_mul, Complex.conj_I, Complex.conj_ofReal]
    simp only [Complex.coe_algebraMap, Complex.mul_im, Complex.neg_re, Complex.neg_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, ofReal_sq_re,
      ofReal_sq_im]
    ring
  have hlin : s * M ≤ 2 * r * ‖b‖ ^ 2 + t := by
    have hmul : 2 * r * ‖b‖ ^ 2 = s * M + |t| := by dsimp only [r]; field_simp [hb.ne']
    linarith [neg_abs_le t]
  have hcosh_ge : M ≤ Real.cosh (dist p (ζ • p)) := by
    rw [cosh_dist_smul_of_mem_horosphere hp_horo, hinner_im]
    have hpos : 0 < s * M := mul_pos hs hM_pos
    have hsq : (s * M) ^ 2 ≤ (s + (1 / 2) * ‖b‖ ^ 2) ^ 2 + (2 * (-r * ‖b‖ ^ 2) - t) ^ 2 := by
      rw [show (2 * (-r * ‖b‖ ^ 2) - t) ^ 2 = (2 * r * ‖b‖ ^ 2 + t) ^ 2 by ring]
      nlinarith [sq_nonneg (s + (1 / 2) * ‖b‖ ^ 2)]
    exact (by rw [Real.sqrt_sq hpos.le, mul_div_cancel_left₀ M hs.ne'] :
      M = Real.sqrt ((s * M) ^ 2) / s).trans_le
      (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hsq) hs.le)
  have har := (Real.arcosh_lt_arcosh (Real.cosh_pos _) (Real.cosh_pos _)).mpr
    ((lt_add_one (Real.cosh (max R 0))).trans_le hcosh_ge)
  have hd_nn : 0 ≤ dist p (ζ • p) := dist_nonneg
  rw [Real.arcosh_cosh (le_max_right R 0), Real.arcosh_cosh hd_nn] at har
  exact (le_max_left R 0).trans_lt har

/-- Sharp characterization of uniformly translating parabolics on $\mathcal{H}_s$ ($s > 0$):
$\zeta \in \mathfrak{N}(E)$ has constant displacement on $\mathcal{H}_s$ iff
$\zeta_{\mathrm{horiz}} = 0$. -/
theorem hasConstantDisplacementOn_iff_horiz_eq_zero {s : ℝ} (hs : 0 < s)
    {ζ : SiegelHeisenberg E} : HasConstantDisplacementOn ζ s ↔ ζ.horiz = 0 := by
  refine ⟨fun hconst ↦ ?_, fun h0 p hp q hq ↦ ?_⟩
  · by_contra hne
    obtain ⟨p₀, hp₀⟩ := horosphere_nonempty_of_pos (E := E) hs
    obtain ⟨p, hp, hlt⟩ := exists_lt_dist_smul_of_horiz_ne_zero hs hne (dist p₀ (ζ • p₀))
    linarith [hconst hp₀ hp]
  · have hζ : ζ = ⟨0, ζ.vert⟩ := SiegelHeisenberg.ext h0 rfl
    rw [hζ, dist_vertical_smul_of_mem_horosphere hp, dist_vertical_smul_of_mem_horosphere hq]

/-- On $\mathcal{H}_s$ ($s > 0$), $\zeta$ has constant displacement iff
$\zeta \in Z(\mathfrak{N}(E))$. -/
theorem hasConstantDisplacementOn_iff_mem_center {s : ℝ} (hs : 0 < s)
    {ζ : SiegelHeisenberg E} :
    HasConstantDisplacementOn ζ s ↔ ζ ∈ Subgroup.center (SiegelHeisenberg E) := by
  rw [hasConstantDisplacementOn_iff_horiz_eq_zero hs, SiegelHeisenberg.mem_center_iff]

/-- Non-identity vertical elements witness nontrivial constant displacement on $\mathcal{H}_s$. -/
theorem exists_ne_one_hasConstantDisplacementOn {s : ℝ} (hs : 0 < s) :
    ∃ ζ : SiegelHeisenberg E, ζ ≠ 1 ∧ HasConstantDisplacementOn ζ s :=
  ⟨⟨0, 1⟩, fun h ↦ by have hv := congrArg SiegelHeisenberg.vert h; norm_num at hv,
    (hasConstantDisplacementOn_iff_horiz_eq_zero hs).mpr rfl⟩

/-- When $E$ is nontrivial, some elements fail to have constant displacement on $\mathcal{H}_s$. -/
theorem exists_not_hasConstantDisplacementOn [Nontrivial E] {s : ℝ} (hs : 0 < s) :
    ∃ ζ : SiegelHeisenberg E, ¬ HasConstantDisplacementOn ζ s := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  exact ⟨⟨v, 0⟩, fun h ↦ hv ((hasConstantDisplacementOn_iff_horiz_eq_zero hs).mp h)⟩

-- Sanity checks on `SiegelSpace ℂ` for the vertical geodesic, horospherical projection,
-- Busemann calibration, and constant-displacement sharpness (including the `s ≤ 0` boundary).
example : verticalGeodesic (E := ℂ) 0 = SiegelSpace.origin := by
  apply SiegelSpace.ext
  simp

example :
    horosphereProj (zero_lt_one) (verticalGeodesic (E := ℂ) 1) = verticalGeodesic 0 := by
  simpa using horosphereProj_verticalGeodesic (E := ℂ) 1 0

example :
    HasConstantDisplacementOn (⟨0, 1⟩ : SiegelHeisenberg ℂ) 1 ∧
      ¬ HasConstantDisplacementOn (⟨1, 0⟩ : SiegelHeisenberg ℂ) 1 :=
  ⟨(hasConstantDisplacementOn_iff_horiz_eq_zero zero_lt_one).mpr rfl,
    fun h ↦ one_ne_zero ((hasConstantDisplacementOn_iff_horiz_eq_zero zero_lt_one).mp h)⟩

example : HasConstantDisplacementOn (⟨1, 0⟩ : SiegelHeisenberg ℂ) 0 :=
  hasConstantDisplacementOn_of_nonpos le_rfl ⟨1, 0⟩

end HorospheresAndParabolics

end PaperLib.ComplexHyperbolic
