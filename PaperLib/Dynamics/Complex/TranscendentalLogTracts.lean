/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Complex.BungeeStructure
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.UniformSpace.UniformApproximation
import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.Conformal.SimplyConnected
import TauCeti.Analysis.Convex.SimplyConnected
import TauCeti.Topology.Covering.Homeomorph
import TauCeti.Topology.Covering.Prod
import TauCeti.Topology.FilledHull

/-!
# Logarithmic Tracts, Eremenko--Lyubich Expansion, and RRRS Pullback Contraction

This module develops logarithmic coordinates for entire functions in the Eremenko--Lyubich class:
equivalence between universal-covering logarithmic tracts and biholomorphic lifts over right
half-planes, the Eremenko--Lyubich expansion bound via the Schwarz lemma, uniform contraction of
inverse branches on deep half-planes, and existence/uniqueness of dynamic ray tails.

## Main Definitions & Results

- `PaperLib.Dynamics.rightHalfPlane`, `PaperLib.Dynamics.horizStrip`: open right half-planes and
  horizontal strips in `ℂ`.
- `PaperLib.Dynamics.IsLogarithmicTract`, `PaperLib.Dynamics.isCoveringMap_exp_rightHalfPlane`,
  `PaperLib.Dynamics.IsLogarithmicTract.exists_log_lift`,
  `PaperLib.Dynamics.isLogarithmicTract_of_exists_log_lift`: universal-covering tracts over
  `{w : ℂ | R < ‖w‖}` and biholomorphic lift equivalence.
- `PaperLib.Dynamics.IsLogCoordTract`, `PaperLib.Dynamics.IsDisjointLogTractSystem`,
  `PaperLib.Dynamics.ExternalAddress`, `PaperLib.Dynamics.shiftAddress`,
  `PaperLib.Dynamics.IsDynamicRay`, `PaperLib.Dynamics.tractPullbackOp`,
  `PaperLib.Dynamics.iteratedTractPullback`: coordinate tracts and pullback operators.
- `PaperLib.Dynamics.norm_deriv_inv_le_of_mapsTo_horizStrip`,
  `PaperLib.Dynamics.IsLogCoordTract.norm_deriv_ge`,
  `PaperLib.Dynamics.IsLogCoordTract.lipschitzOn_inv_rightHalfPlane`: Schwarz--Pick bound,
  `((F z).re - r) / 4 ≤ ‖deriv F z‖`, and `(1 / λ)`-Lipschitz inverse contraction.
- `PaperLib.Dynamics.dist_tractPullbackOp_le`,
  `PaperLib.Dynamics.norm_iteratedPullback_sub_le`,
  `PaperLib.Dynamics.existsUnique_rayTail_of_uniformTract`,
  `PaperLib.Dynamics.exists_dynamicRay_of_uniformTract`: uniform pullback contraction and
  existence/uniqueness of dynamic rays.
- Witnesses and counterexamples: `PaperLib.Dynamics.isLogCoordTract_exp`,
  `PaperLib.Dynamics.isDisjointLogTractSystem_exp`, `PaperLib.Dynamics.isEremenkoLyubich_exp`,
  `PaperLib.Dynamics.isLogarithmicTract_exp`, `PaperLib.Dynamics.not_isLogarithmicTract_id`,
  `PaperLib.Dynamics.not_isLogarithmicTract_pow`, `PaperLib.Dynamics.exists_dynamicRay_shifted_exp`,
  `PaperLib.Dynamics.not_expansion_without_strip`.

## References

- Eremenko--Lyubich, Ann. Inst. Fourier **42** (1992), 989–1020, doi:10.5802/aif.1318.
- Rottenfusser--Rückert--Rempe--Schleicher, Ann. of Math. **173** (2011), 77–125,
  doi:10.4007/annals.2010.173.1.3.
- Rempe, Ergodic Theory Dynam. Systems **26** (2006), 1939–1975, doi:10.1017/s0143385706000435.
- Bergweiler, Bull. Amer. Math. Soc. **29** (1993), 151–188, doi:10.1090/s0273-0979-1993-00432-4.

All proofs in this module use only standard Lean axioms.
-/

public section

open _root_.Dynamics Filter Topology Set Metric

namespace PaperLib.Dynamics

/-! ### Section 1: Right Half-Planes, Horizontal Strips, and Logarithmic Tracts -/

/-- The open right half-plane `{z : ℂ | r < z.re}` in `ℂ`. -/
@[expose] def rightHalfPlane (r : ℝ) : Set ℂ :=
  {z : ℂ | r < z.re}

/-- Definitional unfolding of `PaperLib.Dynamics.rightHalfPlane`. -/
theorem rightHalfPlane_def (r : ℝ) : rightHalfPlane r = {z : ℂ | r < z.re} :=
  rfl

/-- Membership characterization for `PaperLib.Dynamics.rightHalfPlane`. -/
@[simp, grind =]
theorem mem_rightHalfPlane_iff {r : ℝ} {z : ℂ} : z ∈ rightHalfPlane r ↔ r < z.re :=
  Iff.rfl

/-- Every open right half-plane `rightHalfPlane r` is open in `ℂ`. -/
theorem isOpen_rightHalfPlane (r : ℝ) : IsOpen (rightHalfPlane r) :=
  isOpen_lt continuous_const Complex.continuous_re

/-- Every open right half-plane `rightHalfPlane r` is convex over `ℝ`. -/
theorem convex_rightHalfPlane (r : ℝ) : Convex ℝ (rightHalfPlane r) := by
  intro x hx y hy a b ha hb hab
  simp only [mem_rightHalfPlane_iff, Complex.add_re, Complex.real_smul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hx hy ⊢
  have hrab : r = (a + b) * r := by rw [hab, one_mul]
  rcases ha.eq_or_lt with rfl | ha' <;> nlinarith

/-- Every open right half-plane `rightHalfPlane r` is nonempty. -/
theorem rightHalfPlane_nonempty (r : ℝ) : (rightHalfPlane r).Nonempty :=
  ⟨((r + 1 : ℝ) : ℂ), by simp⟩

/-- Open right half-planes are antitone in the threshold `r`. -/
theorem rightHalfPlane_anti {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) :
    rightHalfPlane r₂ ⊆ rightHalfPlane r₁ :=
  fun _ hz ↦ lt_of_le_of_lt h hz

/-- Every point `w ∈ rightHalfPlane r` is the center of an open disk of radius `w.re - r`
contained in `rightHalfPlane r`. -/
theorem ball_subset_rightHalfPlane {r : ℝ} {w : ℂ} :
    Metric.ball w (w.re - r) ⊆ rightHalfPlane r := by
  intro z hz
  rw [Metric.mem_ball, dist_eq_norm] at hz
  have hlt := lt_of_le_of_lt (Complex.abs_re_le_norm (z - w)) hz
  rw [Complex.sub_re, abs_lt] at hlt
  rw [mem_rightHalfPlane_iff]; linarith

/-- The affine disk map `ζ ↦ w + (w.re - r) * ζ` sends the unit disk into `rightHalfPlane r`. -/
theorem add_mul_mem_rightHalfPlane {r : ℝ} {w ζ : ℂ} (hw : w ∈ rightHalfPlane r)
    (hζ : ζ ∈ Metric.ball (0 : ℂ) 1) :
    w + ((w.re - r : ℝ) : ℂ) * ζ ∈ rightHalfPlane r := by
  rw [Metric.mem_ball, dist_zero_right] at hζ
  have hδ : 0 < w.re - r := sub_pos.mpr hw
  have hlo : -1 < ζ.re := (abs_lt.mp (lt_of_le_of_lt (Complex.abs_re_le_norm ζ) hζ)).1
  rw [mem_rightHalfPlane_iff]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  nlinarith

/-- The closed right half-plane `{z : ℂ | r ≤ z.re}` is the closure of `rightHalfPlane r`. -/
theorem closure_rightHalfPlane (r : ℝ) : closure (rightHalfPlane r) = {z : ℂ | r ≤ z.re} := by
  refine Subset.antisymm
    ((isClosed_le continuous_const Complex.continuous_re).closure_subset_iff.mpr
      fun _ hz ↦ le_of_lt hz) fun z hz ↦ Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
  refine ⟨z + ((ε / 2 : ℝ) : ℂ), ?_, ?_⟩
  · rw [mem_rightHalfPlane_iff, Complex.add_re, Complex.ofReal_re]; linarith [mem_ofPred_eq.mp hz]
  · rw [dist_eq_norm, show z - (z + ((ε / 2 : ℝ) : ℂ)) = -((ε / 2 : ℝ) : ℂ) by ring,
      norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; linarith

/-- The frontier of `rightHalfPlane r` is the vertical line `{z : ℂ | z.re = r}`. -/
theorem frontier_rightHalfPlane (r : ℝ) : frontier (rightHalfPlane r) = {z : ℂ | z.re = r} := by
  rw [frontier, closure_rightHalfPlane, (isOpen_rightHalfPlane r).interior_eq]
  ext z; simp only [Set.mem_sdiff, Set.mem_ofPred_eq, mem_rightHalfPlane_iff, not_lt]
  exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h2 h1, fun h ↦ ⟨h.symm.le, h.le⟩⟩

/-- The open horizontal strip `{z : ℂ | |z.im - y₀| < h}` of center `y₀` and half-width `h`. -/
@[expose] def horizStrip (y₀ h : ℝ) : Set ℂ :=
  {z : ℂ | |z.im - y₀| < h}

/-- Definitional unfolding of `PaperLib.Dynamics.horizStrip`. -/
theorem horizStrip_def (y₀ h : ℝ) : horizStrip y₀ h = {z : ℂ | |z.im - y₀| < h} :=
  rfl

/-- Membership characterization for `PaperLib.Dynamics.horizStrip`. -/
@[simp, grind =]
theorem mem_horizStrip_iff {y₀ h : ℝ} {z : ℂ} : z ∈ horizStrip y₀ h ↔ |z.im - y₀| < h :=
  Iff.rfl

/-- Every horizontal strip `horizStrip y₀ h` is open in `ℂ`. -/
theorem isOpen_horizStrip (y₀ h : ℝ) : IsOpen (horizStrip y₀ h) :=
  isOpen_lt ((Complex.continuous_im.sub continuous_const).abs) continuous_const

/-- Every horizontal strip `horizStrip y₀ h` is convex over `ℝ`. -/
theorem convex_horizStrip (y₀ h : ℝ) : Convex ℝ (horizStrip y₀ h) := by
  intro x hx y hy a b ha hb hab
  simp only [mem_horizStrip_iff, Complex.add_im, Complex.real_smul, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at hx hy ⊢
  rw [show a * x.im + b * y.im - y₀ = a * (x.im - y₀) + b * (y.im - y₀) by
    linear_combination y₀ * hab]
  rcases abs_lt.mp hx with ⟨hx₁, hx₂⟩; rcases abs_lt.mp hy with ⟨hy₁, hy₂⟩
  have hhab : h = (a + b) * h := by rw [hab, one_mul]
  rcases ha.eq_or_lt with rfl | ha' <;> rw [abs_lt] <;> constructor <;> nlinarith

/-- Every horizontal strip of positive half-width `0 < h` is nonempty. -/
theorem horizStrip_nonempty {y₀ h : ℝ} (hh : 0 < h) : (horizStrip y₀ h).Nonempty :=
  ⟨Complex.I * (y₀ : ℂ), by simp [hh]⟩

/-- Horizontal strips are monotone in their half-width `h`. -/
theorem horizStrip_mono {y₀ h₁ h₂ : ℝ} (hh : h₁ ≤ h₂) :
    horizStrip y₀ h₁ ⊆ horizStrip y₀ h₂ :=
  fun _ hz ↦ lt_of_lt_of_le hz hh

/-- Every open right half-plane `rightHalfPlane r` is simply connected. -/
theorem isSimplyConnected_rightHalfPlane (r : ℝ) : IsSimplyConnected (rightHalfPlane r) :=
  (convex_rightHalfPlane r).isSimplyConnected (rightHalfPlane_nonempty r)

/-- For `0 < R`, `Complex.exp` maps `rightHalfPlane (Real.log R)` onto `{w : ℂ | R < ‖w‖}` as
a universal covering map. -/
theorem isCoveringMap_exp_rightHalfPlane {R : ℝ} (hR : 0 < R)
    (hmaps : Set.MapsTo Complex.exp (rightHalfPlane (Real.log R)) {w : ℂ | R < ‖w‖} :=
      fun _ hz ↦ show R < ‖Complex.exp _‖ by
        rwa [Complex.norm_exp, ← Real.exp_log hR, Real.exp_lt_exp]) :
    IsCoveringMap (hmaps.restrict Complex.exp (rightHalfPlane (Real.log R)) {w : ℂ | R < ‖w‖}) := by
  let H := rightHalfPlane (Real.log R)
  let B : Set ℂ := {w : ℂ | R < ‖w‖}
  let S := Set.Ioi (Real.log R)
  have hmem₁ : ∀ p : S × ℝ, (p.1.1 : ℂ) + (p.2 : ℂ) * Complex.I ∈ H := fun p ↦ by
    have hre : ((p.1.1 : ℂ) + (p.2 : ℂ) * Complex.I).re = p.1.1 := by simp
    rw [mem_rightHalfPlane_iff, hre]; exact p.1.2
  let e₁ : H ≃ₜ S × ℝ :=
    { toFun := fun z ↦ (⟨z.1.re, z.2⟩, z.1.im)
      invFun := fun p ↦ ⟨(p.1.1 : ℂ) + (p.2 : ℂ) * Complex.I, hmem₁ p⟩
      left_inv := fun z ↦ Subtype.ext (Complex.re_add_im z.1)
      right_inv := fun p ↦ Prod.ext (Subtype.ext (by simp)) (by simp)
      continuous_toFun :=
        (Continuous.subtype_mk (Complex.continuous_re.comp continuous_subtype_val) (·.2)).prodMk
          (Complex.continuous_im.comp continuous_subtype_val)
      continuous_invFun := Continuous.subtype_mk
        ((Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).add
          ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)) hmem₁ }
  have hmem₂ : ∀ p : S × Circle, (Real.exp p.1.1 : ℂ) * (p.2 : ℂ) ∈ B := fun p ↦ by
    rw [mem_ofPred_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      Circle.norm_coe, mul_one, ← Real.exp_log hR]
    exact Real.exp_lt_exp.mpr p.1.2
  let e₂ : S × Circle ≃ₜ B :=
    { toFun := fun p ↦ ⟨(Real.exp p.1.1 : ℂ) * (p.2 : ℂ), hmem₂ p⟩
      invFun := fun w ↦
        (⟨Real.log ‖w.1‖, Real.log_lt_log hR w.2⟩,
         ⟨w.1 / ‖w.1‖, mem_sphere_zero_iff_norm.mpr <| by
           rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (hR.trans w.2).le,
             div_self (hR.trans w.2).ne']⟩)
      left_inv := fun p ↦ by
        have hre : ‖(Real.exp p.1.1 : ℂ) * (p.2 : ℂ)‖ = Real.exp p.1.1 := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
            Circle.norm_coe, mul_one]
        refine Prod.ext (Subtype.ext ?_) (Circle.ext ?_)
        · change Real.log ‖(Real.exp p.1.1 : ℂ) * (p.2 : ℂ)‖ = p.1.1
          rw [hre, Real.log_exp]
        · change ((Real.exp p.1.1 : ℂ) * (p.2 : ℂ)) /
              (‖(Real.exp p.1.1 : ℂ) * (p.2 : ℂ)‖ : ℂ) = (p.2 : ℂ)
          rw [hre, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')]
      right_inv := fun w ↦ Subtype.ext <| by
        change (Real.exp (Real.log ‖w.1‖) : ℂ) * (w.1 / (‖w.1‖ : ℂ)) = w.1
        rw [Real.exp_log (hR.trans w.2),
          mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (hR.trans w.2).ne')]
      continuous_toFun := Continuous.subtype_mk
        ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp
          (continuous_subtype_val.comp continuous_fst))).mul
          (continuous_subtype_val.comp continuous_snd)) hmem₂
      continuous_invFun := by
        have hw_ne : ∀ w : B, ‖w.1‖ ≠ 0 := fun w ↦ (hR.trans w.2).ne'
        refine Continuous.prodMk (Continuous.subtype_mk
          ((continuous_norm.comp continuous_subtype_val).log hw_ne) _)
          (Continuous.subtype_mk (continuous_subtype_val.div
            (Complex.continuous_ofReal.comp (continuous_norm.comp continuous_subtype_val))
            fun w ↦ Complex.ofReal_ne_zero.mpr (hw_ne w)) _) }
  have hfun : hmaps.restrict Complex.exp H B = e₂ ∘ Prod.map (id : S → S) Circle.exp ∘ e₁ := by
    ext z
    change Complex.exp z.1 = (Real.exp z.1.re : ℂ) * (Circle.exp z.1.im : ℂ)
    rw [Circle.coe_exp, Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]
  rw [hfun]
  exact (((IsCoveringMap.id (X := S)).prodMap Circle.isCoveringMap_exp).comp_homeomorph
    e₁).homeomorph_comp e₂

/-- An unbounded open simply connected domain `T ⊆ ℂ` is a **logarithmic tract** of `f` over
`{w : ℂ | R < ‖w‖}` (with `0 < R`) if `f` is holomorphic on `T`, restricts to a universal
covering map `T → {w : ℂ | R < ‖w‖}`, and satisfies `‖f z‖ = R` on the frontier of `T`. -/
structure IsLogarithmicTract (f : ℂ → ℂ) (R : ℝ) (T : Set ℂ) : Prop where
  /-- The exterior radius `R` is strictly positive. -/
  radius_pos : 0 < R
  /-- A logarithmic tract `T` is open in `ℂ`. -/
  isOpen : IsOpen T
  /-- A logarithmic tract `T` is simply connected (and hence nonempty and connected). -/
  isSimplyConnected : IsSimplyConnected T
  /-- A logarithmic tract `T` is unbounded in `ℂ`. -/
  unbounded : ¬ Bornology.IsBounded T
  /-- `f` is holomorphic on `T`. -/
  differentiableOn : DifferentiableOn ℂ f T
  /-- `f` maps `T` onto `{w : ℂ | R < ‖w‖}`. -/
  image_eq : f '' T = {w : ℂ | R < ‖w‖}
  /-- `‖f z‖ = R` at every frontier point `z ∈ frontier T`. -/
  norm_eq_on_frontier : ∀ z ∈ frontier T, ‖f z‖ = R
  /-- `f` restricts to a covering map from `T` onto `{w : ℂ | R < ‖w‖}`. -/
  isCoveringMap : ∀ hmaps : Set.MapsTo f T {w : ℂ | R < ‖w‖},
    IsCoveringMap (hmaps.restrict f T {w : ℂ | R < ‖w‖})

/-- Characterization of `PaperLib.Dynamics.IsLogarithmicTract`. -/
@[grind =]
theorem isLogarithmicTract_iff {f : ℂ → ℂ} {R : ℝ} {T : Set ℂ} :
    IsLogarithmicTract f R T ↔
      0 < R ∧ IsOpen T ∧ IsSimplyConnected T ∧ ¬ Bornology.IsBounded T ∧
        DifferentiableOn ℂ f T ∧ f '' T = {w : ℂ | R < ‖w‖} ∧
        (∀ z ∈ frontier T, ‖f z‖ = R) ∧
        ∀ hmaps : Set.MapsTo f T {w : ℂ | R < ‖w‖},
          IsCoveringMap (hmaps.restrict f T {w : ℂ | R < ‖w‖}) :=
  ⟨fun h ↦ ⟨h.radius_pos, h.isOpen, h.isSimplyConnected, h.unbounded, h.differentiableOn,
      h.image_eq, h.norm_eq_on_frontier, h.isCoveringMap⟩,
   fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩⟩

/-- Definitional unfolding of `PaperLib.Dynamics.IsLogarithmicTract`. -/
theorem isLogarithmicTract_def (f : ℂ → ℂ) (R : ℝ) (T : Set ℂ) :
    IsLogarithmicTract f R T =
      (0 < R ∧ IsOpen T ∧ IsSimplyConnected T ∧ ¬ Bornology.IsBounded T ∧
        DifferentiableOn ℂ f T ∧ f '' T = {w : ℂ | R < ‖w‖} ∧
        (∀ z ∈ frontier T, ‖f z‖ = R) ∧
        ∀ hmaps : Set.MapsTo f T {w : ℂ | R < ‖w‖},
          IsCoveringMap (hmaps.restrict f T {w : ℂ | R < ‖w‖})) :=
  propext isLogarithmicTract_iff

/-- A logarithmic tract `T` is connected. -/
theorem IsLogarithmicTract.isConnected {f : ℂ → ℂ} {R : ℝ} {T : Set ℂ}
    (h : IsLogarithmicTract f R T) : IsConnected T := by
  have _ : SimplyConnectedSpace T := h.isSimplyConnected
  exact isPathConnected_iff_pathConnectedSpace.mpr inferInstance |>.isConnected

/-- A logarithmic tract `T` is preconnected. -/
theorem IsLogarithmicTract.isPreconnected {f : ℂ → ℂ} {R : ℝ} {T : Set ℂ}
    (h : IsLogarithmicTract f R T) : IsPreconnected T :=
  h.isConnected.isPreconnected

/-- A logarithmic tract `T` is nonempty. -/
theorem IsLogarithmicTract.nonempty {f : ℂ → ℂ} {R : ℝ} {T : Set ℂ}
    (h : IsLogarithmicTract f R T) : T.Nonempty :=
  h.isConnected.nonempty

/-- `f` maps a logarithmic tract `T` into `{w : ℂ | R < ‖w‖}`. -/
theorem IsLogarithmicTract.mapsTo {f : ℂ → ℂ} {R : ℝ} {T : Set ℂ}
    (h : IsLogarithmicTract f R T) : Set.MapsTo f T {w : ℂ | R < ‖w‖} :=
  fun _ hz ↦ h.image_eq ▸ Set.mem_image_of_mem f hz

/-- `f` restricts to a covering map from a logarithmic tract `T` onto `{w : ℂ | R < ‖w‖}`. -/
theorem IsLogarithmicTract.isCoveringMap_restrict {f : ℂ → ℂ} {R : ℝ} {T : Set ℂ}
    (h : IsLogarithmicTract f R T) :
    IsCoveringMap (h.mapsTo.restrict f T {w : ℂ | R < ‖w‖}) :=
  h.isCoveringMap h.mapsTo

private lemma differentiableOn_subtype_lift {A E B : Set ℂ} {p q : ℂ → ℂ}
    (hp_maps : Set.MapsTo p E B) (hq_maps : Set.MapsTo q A B)
    (hAo : IsOpen A) (hEo : IsOpen E) (hp_diff : DifferentiableOn ℂ p E)
    (hq_diff : DifferentiableOn ℂ q A) (hp_cov : IsCoveringMap (hp_maps.restrict p E B))
    (φ : C(A, E)) (hφ_lift : (hp_maps.restrict p E B) ∘ ⇑φ = hq_maps.restrict q A B)
    (e₀ : E) (F : ℂ → ℂ) (hF : ∀ z (hz : z ∈ A), F z = (φ ⟨z, hz⟩ : ℂ)) :
    DifferentiableOn ℂ F A := by
  classical
  intro z hz
  obtain ⟨V, hVo, heV, hVinj⟩ := hp_cov.isLocalHomeomorph.isLocallyInjective (φ ⟨z, hz⟩)
  let U : Set ℂ := Subtype.val '' V
  have hUo : IsOpen U := hEo.isOpenMap_subtype_val V hVo
  have hU_sub : U ⊆ E := by rintro _ ⟨a, -, rfl⟩; exact a.2
  have hU_inj : Set.InjOn p U := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
    exact congrArg Subtype.val (hVinj ha hb (Subtype.ext hab))
  have hU_im_open : IsOpen (p '' U) :=
    TauCeti.isOpen_image_of_differentiableOn_of_injOn hUo (hp_diff.mono hU_sub) hU_inj
  have hinv_diff : DifferentiableOn ℂ (Function.invFunOn p U) (p '' U) :=
    DifferentiableOn.invFunOn (hp_diff.mono hU_sub) hUo hU_inj
  have hgU : (φ ⟨z, hz⟩ : ℂ) ∈ U := ⟨φ ⟨z, hz⟩, heV, rfl⟩
  have hφ_eq : p (φ ⟨z, hz⟩ : ℂ) = q z := congrArg Subtype.val (congrFun hφ_lift ⟨z, hz⟩)
  have hinv_at : DifferentiableAt ℂ (Function.invFunOn p U) (q z) :=
    hinv_diff.differentiableAt (hU_im_open.mem_nhds ⟨φ ⟨z, hz⟩, hgU, hφ_eq⟩)
  let g₀ : ℂ → E := fun w ↦ if hw : w ∈ A then φ ⟨w, hw⟩ else e₀
  have hg₀_cont : ContinuousAt g₀ z := by
    refine ContinuousOn.continuousAt ?_ (hAo.mem_nhds hz)
    rw [continuousOn_iff_continuous_domRestrict]
    have hdom : A.domRestrict g₀ = φ := by ext w; simp [g₀, w.2]
    exact hdom ▸ φ.continuous
  have hg_ev : ∀ᶠ w in 𝓝 z, (g₀ w : ℂ) ∈ U :=
    (continuous_subtype_val.continuousAt.comp hg₀_cont).eventually_mem
      (hUo.mem_nhds (by simpa [g₀, hz] using hgU))
  have hda : DifferentiableAt ℂ (fun w ↦ (g₀ w : ℂ)) z := by
    refine (hinv_at.comp z (hq_diff.differentiableAt (hAo.mem_nhds hz))).congr_of_eventuallyEq ?_
    filter_upwards [hg_ev, hAo.mem_nhds hz] with w hwg hwa
    have hpw : p (g₀ w : ℂ) = q w := by
      simpa [g₀, hwa] using congrArg Subtype.val (congrFun hφ_lift ⟨w, hwa⟩)
    exact (hU_inj.leftInvOn_invFunOn hwg).symm.trans (congrArg _ hpw)
  refine hda.differentiableWithinAt.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with w hw
    simp [g₀, hw, hF w hw]
  · simp [g₀, hz, hF z hz]

private lemma comp_lift_eq_id {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [PreconnectedSpace X] {p : X → Z} {q : Y → Z}
    (hp_cov : IsCoveringMap p) (f : C(X, Y)) (g : C(Y, X))
    (hf : q ∘ ⇑f = p) (hg : p ∘ ⇑g = q) (x₀ : X) (y₀ : Y) (hf0 : f x₀ = y₀) (hg0 : g y₀ = x₀) :
    ∀ x : X, g (f x) = x := by
  have hcomp : p ∘ (fun x ↦ g (f x)) = p ∘ id :=
    funext fun x ↦ (congrFun hg (f x)).trans (congrFun hf x)
  exact congrFun <| hp_cov.eq_of_comp_eq
    (g.continuous.comp f.continuous) continuous_id hcomp x₀ (by simp [hf0, hg0])

/-- **Biholomorphic logarithmic lift**: every logarithmic tract `T` of `f` over `{w : ℂ | R < ‖w‖}`
admits mutually inverse holomorphic bijections `F : T → rightHalfPlane (Real.log R)` and
`G : rightHalfPlane (Real.log R) → T` lifting `f` through `Complex.exp`. -/
theorem IsLogarithmicTract.exists_log_lift {f : ℂ → ℂ} {R : ℝ} {T : Set ℂ}
    (h : IsLogarithmicTract f R T) :
    ∃ F G : ℂ → ℂ,
      DifferentiableOn ℂ F T ∧ DifferentiableOn ℂ G (rightHalfPlane (Real.log R)) ∧
      Set.MapsTo F T (rightHalfPlane (Real.log R)) ∧
      Set.MapsTo G (rightHalfPlane (Real.log R)) T ∧
      Set.LeftInvOn G F T ∧ Set.RightInvOn G F (rightHalfPlane (Real.log R)) ∧
      ∀ z ∈ T, Complex.exp (F z) = f z := by
  classical
  let H := rightHalfPlane (Real.log R)
  let B : Set ℂ := {w : ℂ | R < ‖w‖}
  have hHo : IsOpen H := isOpen_rightHalfPlane (Real.log R)
  have _ : SimplyConnectedSpace T := h.isSimplyConnected
  have _ : SimplyConnectedSpace H := isSimplyConnected_rightHalfPlane (Real.log R)
  have _ : LocallyPathConnectedSpace T := h.isOpen.locallyPathConnectedSpace
  have _ : LocallyPathConnectedSpace H := hHo.locallyPathConnectedSpace
  have _ : LocallyPathConnectedSpace B :=
    (isOpen_lt continuous_const continuous_norm).locallyPathConnectedSpace
  have hmaps_exp : Set.MapsTo Complex.exp H B := fun _ hz ↦ show R < ‖Complex.exp _‖ by
    rwa [Complex.norm_exp, ← Real.exp_log h.radius_pos, Real.exp_lt_exp]
  have hcovT : IsCoveringMap (h.mapsTo.restrict f T B) := h.isCoveringMap_restrict
  have hcovH : IsCoveringMap (hmaps_exp.restrict Complex.exp H B) :=
    isCoveringMap_exp_rightHalfPlane h.radius_pos hmaps_exp
  obtain ⟨z₀, hz₀⟩ := h.nonempty
  have hfz₀_B : R < ‖f z₀‖ := h.mapsTo hz₀
  have hfz₀_ne : f z₀ ≠ 0 := norm_ne_zero_iff.mp (h.radius_pos.trans hfz₀_B).ne'
  let u₀ : ℂ := Complex.log (f z₀)
  have hu₀ : u₀ ∈ H := by
    rw [mem_rightHalfPlane_iff, Complex.log_re]; exact Real.log_lt_log h.radius_pos hfz₀_B
  have heq0 : (hmaps_exp.restrict Complex.exp H B) ⟨u₀, hu₀⟩ =
      (h.mapsTo.restrict f T B) ⟨z₀, hz₀⟩ := Subtype.ext (Complex.exp_log hfz₀_ne)
  obtain ⟨Fc, ⟨hFc0, hFc_lift⟩, -⟩ := hcovH.existsUnique_continuousMap_lifts
    ⟨h.mapsTo.restrict f T B, hcovT.continuous⟩ ⟨z₀, hz₀⟩ ⟨u₀, hu₀⟩ heq0
  obtain ⟨Gc, ⟨hGc0, hGc_lift⟩, -⟩ := hcovT.existsUnique_continuousMap_lifts
    ⟨hmaps_exp.restrict Complex.exp H B, hcovH.continuous⟩ ⟨u₀, hu₀⟩ ⟨z₀, hz₀⟩ heq0.symm
  have hGF := comp_lift_eq_id hcovT Fc Gc hFc_lift hGc_lift ⟨z₀, hz₀⟩ ⟨u₀, hu₀⟩ hFc0 hGc0
  have hFG := comp_lift_eq_id hcovH Gc Fc hGc_lift hFc_lift ⟨u₀, hu₀⟩ ⟨z₀, hz₀⟩ hGc0 hFc0
  let F : ℂ → ℂ := fun z ↦ if hz : z ∈ T then (Fc ⟨z, hz⟩ : ℂ) else 0
  let G : ℂ → ℂ := fun u ↦ if hu : u ∈ H then (Gc ⟨u, hu⟩ : ℂ) else 0
  have hFeq : ∀ z (hz : z ∈ T), F z = (Fc ⟨z, hz⟩ : ℂ) := fun z hz ↦ dite_eq_left hz
  have hGeq : ∀ u (hu : u ∈ H), G u = (Gc ⟨u, hu⟩ : ℂ) := fun u hu ↦ dite_eq_left hu
  refine ⟨F, G,
    differentiableOn_subtype_lift hmaps_exp h.mapsTo h.isOpen hHo
      Complex.differentiable_exp.differentiableOn h.differentiableOn hcovH Fc hFc_lift ⟨u₀, hu₀⟩
      F hFeq,
    differentiableOn_subtype_lift h.mapsTo hmaps_exp hHo h.isOpen h.differentiableOn
      Complex.differentiable_exp.differentiableOn hcovT Gc hGc_lift ⟨z₀, hz₀⟩ G hGeq,
    fun z hz ↦ by rw [hFeq z hz]; exact (Fc ⟨z, hz⟩).2,
    fun u hu ↦ by rw [hGeq u hu]; exact (Gc ⟨u, hu⟩).2,
    fun z hz ↦ by rw [hFeq z hz, hGeq _ (Fc ⟨z, hz⟩).2]; exact congrArg Subtype.val (hGF ⟨z, hz⟩),
    fun u hu ↦ by rw [hGeq u hu, hFeq _ (Gc ⟨u, hu⟩).2]; exact congrArg Subtype.val (hFG ⟨u, hu⟩),
    fun z hz ↦ by rw [hFeq z hz]; exact congrArg Subtype.val (congrFun hFc_lift ⟨z, hz⟩)⟩

/-- Converse criterion: an unbounded open holomorphic domain `T` with `‖f z‖ = R` on `frontier T`
that admits a biholomorphic logarithmic lift `(F, G)` onto `rightHalfPlane (Real.log R)` with
`Complex.exp (F z) = f z` on `T` is a `PaperLib.Dynamics.IsLogarithmicTract`. -/
theorem isLogarithmicTract_of_exists_log_lift {f : ℂ → ℂ} {R : ℝ} {T : Set ℂ}
    (hR : 0 < R) (hTo : IsOpen T) (hTub : ¬ Bornology.IsBounded T)
    (hf_diff : DifferentiableOn ℂ f T) (hf_bd : ∀ z ∈ frontier T, ‖f z‖ = R)
    {F G : ℂ → ℂ} (hF_diff : DifferentiableOn ℂ F T)
    (hG_diff : DifferentiableOn ℂ G (rightHalfPlane (Real.log R)))
    (hF_maps : Set.MapsTo F T (rightHalfPlane (Real.log R)))
    (hG_maps : Set.MapsTo G (rightHalfPlane (Real.log R)) T)
    (hGF : Set.LeftInvOn G F T) (hFG : Set.RightInvOn G F (rightHalfPlane (Real.log R)))
    (hlift : ∀ z ∈ T, Complex.exp (F z) = f z) :
    IsLogarithmicTract f R T := by
  let H := rightHalfPlane (Real.log R)
  let B : Set ℂ := {w : ℂ | R < ‖w‖}
  let e : T ≃ₜ H :=
    { toFun := fun z ↦ ⟨F z.1, hF_maps z.2⟩
      invFun := fun u ↦ ⟨G u.1, hG_maps u.2⟩
      left_inv := fun z ↦ Subtype.ext (hGF z.2)
      right_inv := fun u ↦ Subtype.ext (hFG u.2)
      continuous_toFun :=
        Continuous.subtype_mk (hF_diff.continuousOn.comp_continuous continuous_subtype_val (·.2)) _
      continuous_invFun := Continuous.subtype_mk
        (hG_diff.continuousOn.comp_continuous continuous_subtype_val (·.2)) _ }
  have _ : SimplyConnectedSpace H := isSimplyConnected_rightHalfPlane (Real.log R)
  have hT_sc : IsSimplyConnected T := e.toHomotopyEquiv.simplyConnectedSpace
  have h_img : f '' T = B := by
    ext w; simp only [Set.mem_image, B, mem_ofPred_eq]; constructor
    · rintro ⟨z, hz, rfl⟩
      rw [← hlift z hz, Complex.norm_exp, ← Real.exp_log hR, Real.exp_lt_exp]
      exact hF_maps hz
    · intro hw
      have hw0 : w ≠ 0 := norm_ne_zero_iff.mp (hR.trans hw).ne'
      have hlog : Complex.log w ∈ H := by
        rw [mem_rightHalfPlane_iff, Complex.log_re]; exact Real.log_lt_log hR hw
      refine ⟨G (Complex.log w), hG_maps hlog, ?_⟩
      rw [← hlift _ (hG_maps hlog), hFG hlog, Complex.exp_log hw0]
  have hmaps_exp : Set.MapsTo Complex.exp H B := fun _ hz ↦ show R < ‖Complex.exp _‖ by
    rwa [Complex.norm_exp, ← Real.exp_log hR, Real.exp_lt_exp]
  refine ⟨hR, hTo, hT_sc, hTub, hf_diff, h_img, hf_bd, fun hmaps ↦ ?_⟩
  have hcomp : hmaps.restrict f T B = (hmaps_exp.restrict Complex.exp H B) ∘ e := by
    ext z; exact (hlift z.1 z.2).symm
  rw [hcomp]
  exact (isCoveringMap_exp_rightHalfPlane hR hmaps_exp).comp_homeomorph e

/-- A pair `(F, G)` forms a **logarithmic coordinate tract** over `rightHalfPlane r` inside the
strip `horizStrip y₀ Real.pi` if `T ⊆ horizStrip y₀ Real.pi` is open and `F`, `G` are mutually
inverse holomorphic bijections between `T` and `rightHalfPlane r`. -/
structure IsLogCoordTract (F G : ℂ → ℂ) (r y₀ : ℝ) (T : Set ℂ) : Prop where
  /-- Projection: a logarithmic coordinate tract `T` is open. -/
  isOpen : IsOpen T
  /-- Projection: a logarithmic coordinate tract `T` lies inside `horizStrip y₀ Real.pi`. -/
  subset_horizStrip : T ⊆ horizStrip y₀ Real.pi
  /-- Projection: `F` is holomorphic on `T`. -/
  differentiableOn_F : DifferentiableOn ℂ F T
  /-- Projection: `G` is holomorphic on `rightHalfPlane r`. -/
  differentiableOn_G : DifferentiableOn ℂ G (rightHalfPlane r)
  /-- Projection: `F` maps `T` into `rightHalfPlane r`. -/
  mapsTo_F : Set.MapsTo F T (rightHalfPlane r)
  /-- Projection: `G` maps `rightHalfPlane r` into `T`. -/
  mapsTo_G : Set.MapsTo G (rightHalfPlane r) T
  /-- Projection: `G` is a left inverse to `F` on `T`. -/
  leftInvOn : Set.LeftInvOn G F T
  /-- Projection: `G` is a right inverse to `F` on `rightHalfPlane r`. -/
  rightInvOn : Set.RightInvOn G F (rightHalfPlane r)

/-- Characterization of `PaperLib.Dynamics.IsLogCoordTract`. -/
@[grind =]
theorem isLogCoordTract_iff {F G : ℂ → ℂ} {r y₀ : ℝ} {T : Set ℂ} :
    IsLogCoordTract F G r y₀ T ↔
      IsOpen T ∧ T ⊆ horizStrip y₀ Real.pi ∧
        DifferentiableOn ℂ F T ∧ DifferentiableOn ℂ G (rightHalfPlane r) ∧
        Set.MapsTo F T (rightHalfPlane r) ∧ Set.MapsTo G (rightHalfPlane r) T ∧
        Set.LeftInvOn G F T ∧ Set.RightInvOn G F (rightHalfPlane r) :=
  ⟨fun h ↦ ⟨h.isOpen, h.subset_horizStrip, h.differentiableOn_F, h.differentiableOn_G,
      h.mapsTo_F, h.mapsTo_G, h.leftInvOn, h.rightInvOn⟩,
   fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩⟩

/-- Definitional unfolding of `PaperLib.Dynamics.IsLogCoordTract`. -/
theorem isLogCoordTract_def (F G : ℂ → ℂ) (r y₀ : ℝ) (T : Set ℂ) :
    IsLogCoordTract F G r y₀ T =
      (IsOpen T ∧ T ⊆ horizStrip y₀ Real.pi ∧
        DifferentiableOn ℂ F T ∧ DifferentiableOn ℂ G (rightHalfPlane r) ∧
        Set.MapsTo F T (rightHalfPlane r) ∧ Set.MapsTo G (rightHalfPlane r) T ∧
        Set.LeftInvOn G F T ∧ Set.RightInvOn G F (rightHalfPlane r)) :=
  propext isLogCoordTract_iff

/-- Every logarithmic tract contained in a horizontal strip `horizStrip y₀ Real.pi` admits a
logarithmic coordinate tract `(F, G)` over `rightHalfPlane (Real.log R)` lifting `f`. -/
theorem IsLogarithmicTract.exists_isLogCoordTract {f : ℂ → ℂ} {R y₀ : ℝ} {T : Set ℂ}
    (h : IsLogarithmicTract f R T) (hstrip : T ⊆ horizStrip y₀ Real.pi) :
    ∃ F G : ℂ → ℂ, IsLogCoordTract F G (Real.log R) y₀ T ∧ ∀ z ∈ T, Complex.exp (F z) = f z := by
  obtain ⟨F, G, hFd, hGd, hFm, hGm, hGF, hFG, hlift⟩ := h.exists_log_lift
  exact ⟨F, G, ⟨h.isOpen, hstrip, hFd, hGd, hFm, hGm, hGF, hFG⟩, hlift⟩

/-- On a logarithmic coordinate tract, `F` is a bijection from `T` onto `rightHalfPlane r`. -/
theorem IsLogCoordTract.bijOn_F {F G : ℂ → ℂ} {r y₀ : ℝ} {T : Set ℂ}
    (h : IsLogCoordTract F G r y₀ T) : Set.BijOn F T (rightHalfPlane r) :=
  ⟨h.mapsTo_F, h.leftInvOn.injOn, h.rightInvOn.surjOn h.mapsTo_G⟩

/-- On a logarithmic coordinate tract, `G` is a bijection from `rightHalfPlane r` onto `T`. -/
theorem IsLogCoordTract.bijOn_G {F G : ℂ → ℂ} {r y₀ : ℝ} {T : Set ℂ}
    (h : IsLogCoordTract F G r y₀ T) : Set.BijOn G (rightHalfPlane r) T :=
  ⟨h.mapsTo_G, h.rightInvOn.injOn, h.leftInvOn.surjOn h.mapsTo_F⟩

/-- Chain-rule identity `deriv G (F z) * deriv F z = 1` on a logarithmic coordinate tract. -/
theorem IsLogCoordTract.deriv_inv_mul_deriv {F G : ℂ → ℂ} {r y₀ : ℝ} {T : Set ℂ}
    (h : IsLogCoordTract F G r y₀ T) {z : ℂ} (hz : z ∈ T) :
    deriv G (F z) * deriv F z = 1 := by
  have hF : DifferentiableAt ℂ F z := h.differentiableOn_F.differentiableAt (h.isOpen.mem_nhds hz)
  have hG : DifferentiableAt ℂ G (F z) :=
    h.differentiableOn_G.differentiableAt ((isOpen_rightHalfPlane r).mem_nhds (h.mapsTo_F hz))
  have hcomp : deriv (G ∘ F) z = deriv G (F z) * deriv F z := deriv_comp z hG hF
  have hev : G ∘ F =ᶠ[𝓝 z] id :=
    Filter.eventually_of_mem (h.isOpen.mem_nhds hz) (fun x hx ↦ h.leftInvOn hx)
  rw [← hcomp, hev.deriv_eq, deriv_id]

/-- The derivative `deriv F z` is nonzero everywhere on a logarithmic coordinate tract `T`. -/
theorem IsLogCoordTract.deriv_ne_zero {F G : ℂ → ℂ} {r y₀ : ℝ} {T : Set ℂ}
    (h : IsLogCoordTract F G r y₀ T) {z : ℂ} (hz : z ∈ T) : deriv F z ≠ 0 := by
  intro h0
  have h1 := h.deriv_inv_mul_deriv hz
  rw [h0, mul_zero] at h1
  exact zero_ne_one h1

/-- A universe-polymorphic indexed family of pairwise disjoint logarithmic coordinate tracts over
`rightHalfPlane r`. -/
@[expose] def IsDisjointLogTractSystem {ι : Type*} (r : ℝ) (T : ι → Set ℂ)
    (F G : ι → ℂ → ℂ) (y₀ : ι → ℝ) : Prop :=
  Pairwise (fun i j ↦ Disjoint (T i) (T j)) ∧
    ∀ i : ι, IsLogCoordTract (F i) (G i) r (y₀ i) (T i)

/-- Definitional unfolding of `PaperLib.Dynamics.IsDisjointLogTractSystem`. -/
theorem isDisjointLogTractSystem_def {ι : Type*} (r : ℝ) (T : ι → Set ℂ)
    (F G : ι → ℂ → ℂ) (y₀ : ι → ℝ) :
    IsDisjointLogTractSystem r T F G y₀ =
      (Pairwise (fun i j ↦ Disjoint (T i) (T j)) ∧
        ∀ i : ι, IsLogCoordTract (F i) (G i) r (y₀ i) (T i)) :=
  rfl

/-- Characterization of `PaperLib.Dynamics.IsDisjointLogTractSystem`. -/
@[grind =]
theorem isDisjointLogTractSystem_iff {ι : Type*} {r : ℝ} {T : ι → Set ℂ}
    {F G : ι → ℂ → ℂ} {y₀ : ι → ℝ} :
    IsDisjointLogTractSystem r T F G y₀ ↔
      Pairwise (fun i j ↦ Disjoint (T i) (T j)) ∧
        ∀ i : ι, IsLogCoordTract (F i) (G i) r (y₀ i) (T i) :=
  Iff.rfl

/-! ### Section 2: Eremenko--Lyubich Expansion Estimate via the Schwarz Lemma -/

private lemma norm_cayley_lt_one {u u₀ : ℂ} (hu : 0 < u.re) (hu₀ : 0 < u₀.re) :
    ‖(u - u₀) / (u + starRingEnd ℂ u₀)‖ < 1 := by
  have hden_re : 0 < (u + starRingEnd ℂ u₀).re := by simp [hu, hu₀, add_pos]
  have hden_pos : 0 < ‖u + starRingEnd ℂ u₀‖ :=
    norm_pos_iff.mpr fun h0 ↦ by rw [h0, Complex.zero_re] at hden_re; exact lt_irrefl 0 hden_re
  rw [norm_div, div_lt_one hden_pos]
  have hsq : Complex.normSq (u - u₀) < Complex.normSq (u + starRingEnd ℂ u₀) := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
      Complex.add_im, Complex.conj_re, Complex.conj_im]
    nlinarith
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at hsq
  nlinarith [norm_nonneg (u - u₀), norm_nonneg (u + starRingEnd ℂ u₀)]

/-- **Schwarz--Pick derivative bound on a horizontal strip**: if `G : ℂ → ℂ` is holomorphic on
`rightHalfPlane r` and maps `rightHalfPlane r` into `horizStrip y₀ h` (`0 < h`), then for every
`w ∈ rightHalfPlane r`,
`‖deriv G w‖ ≤ (4 * h / Real.pi) / (w.re - r)`. -/
theorem norm_deriv_inv_le_of_mapsTo_horizStrip {G : ℂ → ℂ} {r y₀ h : ℝ} (hh : 0 < h)
    (hG_diff : DifferentiableOn ℂ G (rightHalfPlane r))
    (hG_maps : Set.MapsTo G (rightHalfPlane r) (horizStrip y₀ h))
    {w : ℂ} (hw : w ∈ rightHalfPlane r) :
    ‖deriv G w‖ ≤ (4 * h / Real.pi) / (w.re - r) := by
  set δ : ℝ := w.re - r with hδ_def; have hδ : 0 < δ := sub_pos.mpr hw
  set c : ℝ := Real.pi / (2 * h) with hc_def; have hc : 0 < c := by positivity
  let ψ : ℂ → ℂ := fun ζ ↦ Complex.exp ((c : ℂ) * (G (w + (δ : ℂ) * ζ) - Complex.I * (y₀ : ℂ)))
  have hψ_re_pos : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, 0 < (ψ ζ).re := fun ζ hζ ↦ by
    have hstrip : |(G (w + (δ : ℂ) * ζ)).im - y₀| < h := hG_maps (add_mul_mem_rightHalfPlane hw hζ)
    set s : ℂ := (c : ℂ) * (G (w + (δ : ℂ) * ζ) - Complex.I * (y₀ : ℂ))
    have habs : |s.im| < Real.pi / 2 := by
      have hsim : s.im = c * ((G (w + (δ : ℂ) * ζ)).im - y₀) := by simp [s, Complex.mul_im]
      rw [hsim, abs_mul, abs_of_pos hc]
      calc c * |(G (w + (δ : ℂ) * ζ)).im - y₀| < c * h := mul_lt_mul_of_pos_left hstrip hc
        _ = Real.pi / 2 := by rw [hc_def]; field_simp
    change 0 < (Complex.exp s).re; rw [Complex.exp_re]
    exact mul_pos (Real.exp_pos s.re) (Real.cos_pos_of_mem_Ioo (abs_lt.mp habs))
  set u₀ : ℂ := ψ 0 with hu₀_def; have hu₀ : 0 < u₀.re := hψ_re_pos 0 (by simp)
  let φ : ℂ → ℂ := fun u ↦ (u - u₀) / (u + starRingEnd ℂ u₀)
  have hφ_zero : (φ ∘ ψ) 0 = 0 := by simp [φ, hu₀_def]
  have hmaps : Set.MapsTo (φ ∘ ψ) (Metric.ball (0 : ℂ) 1) (Metric.closedBall ((φ ∘ ψ) 0) 1) :=
    fun ζ hζ ↦ by
      rw [hφ_zero, Metric.mem_closedBall, dist_zero_right]
      exact (norm_cayley_lt_one (hψ_re_pos ζ hζ) hu₀).le
  have hdiff : DifferentiableOn ℂ (φ ∘ ψ) (Metric.ball (0 : ℂ) 1) := fun ζ hζ ↦ by
    have haff : DifferentiableAt ℂ (fun ξ : ℂ ↦ w + (δ : ℂ) * ξ) ζ :=
      (differentiableAt_const w).add ((differentiableAt_const (δ : ℂ)).mul differentiableAt_id)
    have hG_at : DifferentiableAt ℂ G (w + (δ : ℂ) * ζ) := hG_diff.differentiableAt
      ((isOpen_rightHalfPlane r).mem_nhds (add_mul_mem_rightHalfPlane hw hζ))
    have hψ_at : DifferentiableAt ℂ ψ ζ :=
      ((differentiableAt_const (c : ℂ)).mul
        ((hG_at.comp ζ haff).sub (differentiableAt_const _))).cexp
    have hden_ne : ψ ζ + starRingEnd ℂ u₀ ≠ 0 := fun h0 ↦ by
      have hre : 0 < (ψ ζ + starRingEnd ℂ u₀).re := by simp [add_pos (hψ_re_pos ζ hζ) hu₀]
      rw [h0, Complex.zero_re] at hre; exact lt_irrefl 0 hre
    exact (((differentiableAt_id.sub (differentiableAt_const u₀)).div
      (differentiableAt_id.add (differentiableAt_const _)) hden_ne).comp ζ
      hψ_at).differentiableWithinAt
  have hschwarz : ‖deriv (φ ∘ ψ) 0‖ ≤ 1 :=
    Complex.norm_deriv_le_one_of_mapsTo_ball hdiff hmaps zero_lt_one
  have hG_at0 : HasDerivAt G (deriv G w) (w + (δ : ℂ) * (0 : ℂ)) := by
    simpa only [mul_zero, add_zero] using
      (hG_diff.differentiableAt ((isOpen_rightHalfPlane r).mem_nhds hw)).hasDerivAt
  have haff0 : HasDerivAt (fun ξ : ℂ ↦ w + (δ : ℂ) * ξ) (δ : ℂ) 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (δ : ℂ)).const_add w
  have hψ0 : HasDerivAt ψ (u₀ * ((c : ℂ) * (deriv G w * (δ : ℂ)))) 0 := by
    have hlin0 := ((hG_at0.comp (0 : ℂ) haff0).sub_const (Complex.I * (y₀ : ℂ))).const_mul (c : ℂ)
    simpa [ψ, hu₀_def, mul_comm, mul_left_comm, mul_assoc] using hlin0.cexp
  have hden0 : u₀ + starRingEnd ℂ u₀ = ((2 * u₀.re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [two_mul]
  have hden0_ne : u₀ + starRingEnd ℂ u₀ ≠ 0 := by
    rw [hden0]; exact Complex.ofReal_ne_zero.mpr (by linarith)
  have hφ0 : HasDerivAt φ (1 / ((2 * u₀.re : ℝ) : ℂ)) u₀ := by
    have hdiv := ((hasDerivAt_id u₀).sub_const u₀).div
      ((hasDerivAt_id u₀).add_const (starRingEnd ℂ u₀)) hden0_ne
    have hval : ((1 : ℂ) * (id u₀ + starRingEnd ℂ u₀) - (id u₀ - u₀) * 1) /
        (id u₀ + starRingEnd ℂ u₀) ^ 2 = 1 / ((2 * u₀.re : ℝ) : ℂ) := by
      simp only [id_eq, hden0, sub_self, zero_mul, sub_zero, one_mul, sq]
      have hne : ((2 * u₀.re : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
      field_simp [hne]
    exact hval ▸ hdiv
  rw [(hφ0.comp (0 : ℂ) hψ0).deriv] at hschwarz
  have hnorm_eq : ‖(1 / ((2 * u₀.re : ℝ) : ℂ)) * (u₀ * ((c : ℂ) * (deriv G w * (δ : ℂ))))‖ =
      (‖u₀‖ / (2 * u₀.re)) * c * ‖deriv G w‖ * δ := by
    simp only [norm_mul, norm_div, norm_one, Complex.norm_real,
      Real.norm_of_nonneg (show 0 ≤ 2 * u₀.re by linarith),
      Real.norm_of_nonneg hc.le, Real.norm_of_nonneg hδ.le]; ring
  rw [hnorm_eq] at hschwarz
  have hratio : (1 / 2 : ℝ) ≤ ‖u₀‖ / (2 * u₀.re) := by
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) (by linarith)]; linarith [Complex.re_le_norm u₀]
  have hstep : (1 / 2 : ℝ) * c * ‖deriv G w‖ * δ ≤ 1 :=
    (show (1 / 2 : ℝ) * c * ‖deriv G w‖ * δ ≤
      (‖u₀‖ / (2 * u₀.re)) * c * ‖deriv G w‖ * δ by gcongr).trans hschwarz
  rw [le_div_iff₀ hδ]
  have hkey : (Real.pi / (4 * h)) * (‖deriv G w‖ * δ) ≤ 1 := by
    rw [show (Real.pi / (4 * h)) * (‖deriv G w‖ * δ) = (1 / 2 : ℝ) * c * ‖deriv G w‖ * δ by
      rw [hc_def]; ring]
    exact hstep
  calc ‖deriv G w‖ * δ ≤ 1 / (Real.pi / (4 * h)) := by
        rw [le_div_iff₀ (by positivity : 0 < Real.pi / (4 * h))]; linarith [hkey]
    _ = 4 * h / Real.pi := by field_simp

/-- **Eremenko--Lyubich inverse derivative bound**: on any logarithmic coordinate tract
`T ⊆ horizStrip y₀ Real.pi`, the inverse branch `G` satisfies `‖deriv G w‖ ≤ 4 / (w.re - r)`
for all `w ∈ rightHalfPlane r`. -/
theorem IsLogCoordTract.norm_deriv_inv_le {F G : ℂ → ℂ} {r y₀ : ℝ} {T : Set ℂ}
    (h : IsLogCoordTract F G r y₀ T) {w : ℂ} (hw : w ∈ rightHalfPlane r) :
    ‖deriv G w‖ ≤ 4 / (w.re - r) := by
  have hbound := norm_deriv_inv_le_of_mapsTo_horizStrip Real.pi_pos h.differentiableOn_G
    (h.mapsTo_G.mono_right h.subset_horizStrip) hw
  rwa [show 4 * Real.pi / Real.pi = 4 by field_simp [Real.pi_ne_zero]] at hbound

/-- **Eremenko--Lyubich (1992) expansion estimate**: on any logarithmic coordinate tract
`T ⊆ horizStrip y₀ Real.pi`, every `z ∈ T` satisfies `((F z).re - r) / 4 ≤ ‖deriv F z‖`. -/
theorem IsLogCoordTract.norm_deriv_ge {F G : ℂ → ℂ} {r y₀ : ℝ} {T : Set ℂ}
    (h : IsLogCoordTract F G r y₀ T) {z : ℂ} (hz : z ∈ T) :
    ((F z).re - r) / 4 ≤ ‖deriv F z‖ := by
  have hFw : F z ∈ rightHalfPlane r := h.mapsTo_F hz
  have hmul := congrArg (‖·‖) (h.deriv_inv_mul_deriv hz)
  rw [norm_mul, norm_one] at hmul
  have hFpos : 0 < ‖deriv F z‖ := norm_pos_iff.mpr (h.deriv_ne_zero hz)
  have h1 : 1 ≤ (4 / ((F z).re - r)) * ‖deriv F z‖ := by
    calc (1 : ℝ) = ‖deriv G (F z)‖ * ‖deriv F z‖ := hmul.symm
      _ ≤ (4 / ((F z).re - r)) * ‖deriv F z‖ :=
          mul_le_mul_of_nonneg_right (h.norm_deriv_inv_le hFw) hFpos.le
  rw [div_mul_eq_mul_div, one_le_div (sub_pos.mpr hFw)] at h1
  linarith

/-- Equivalent linear form `(F z).re - r ≤ 4 * ‖deriv F z‖` of the Eremenko--Lyubich expansion
estimate. -/
theorem IsLogCoordTract.re_sub_le_four_mul_norm_deriv {F G : ℂ → ℂ} {r y₀ : ℝ} {T : Set ℂ}
    (h : IsLogCoordTract F G r y₀ T) {z : ℂ} (hz : z ∈ T) :
    (F z).re - r ≤ 4 * ‖deriv F z‖ := by
  linarith [h.norm_deriv_ge hz]

/-- **Uniform pullback contraction on the closed deep right half-plane**: for any `0 < lam`,
the inverse branch `G` satisfies `‖G w₁ - G w₂‖ ≤ lam⁻¹ * ‖w₁ - w₂‖` on
`{w : ℂ | r + 4 * lam ≤ w.re}`. -/
theorem IsLogCoordTract.norm_inv_sub_le_of_re_ge {F G : ℂ → ℂ} {r y₀ lam : ℝ} {T : Set ℂ}
    (h : IsLogCoordTract F G r y₀ T) (hlam : 0 < lam)
    {w₁ w₂ : ℂ} (hw₁ : r + 4 * lam ≤ w₁.re) (hw₂ : r + 4 * lam ≤ w₂.re) :
    ‖G w₁ - G w₂‖ ≤ lam⁻¹ * ‖w₁ - w₂‖ := by
  let S : Set ℂ := {w : ℂ | r + 4 * lam ≤ w.re}
  have hS_conv : Convex ℝ S := by
    intro x hx y hy a b ha hb hab
    simp only [S, mem_ofPred_eq, Complex.add_re, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hx hy ⊢
    have hcrab : r + 4 * lam = (a + b) * (r + 4 * lam) := by rw [hab, one_mul]
    rcases ha.eq_or_lt with rfl | ha' <;> nlinarith
  have hS_sub : S ⊆ rightHalfPlane r := fun w hw ↦ by
    rw [mem_rightHalfPlane_iff]; linarith [mem_ofPred_eq.mp hw]
  have hdiff : ∀ w ∈ S, DifferentiableAt ℂ G w := fun w hw ↦
    h.differentiableOn_G.differentiableAt ((isOpen_rightHalfPlane r).mem_nhds (hS_sub hw))
  have hbound : ∀ w ∈ S, ‖deriv G w‖ ≤ lam⁻¹ := fun w hw ↦ by
    have h4 : 4 * lam ≤ w.re - r := by linarith [mem_ofPred_eq.mp hw]
    calc ‖deriv G w‖ ≤ 4 / (w.re - r) := h.norm_deriv_inv_le (hS_sub hw)
      _ ≤ 4 / (4 * lam) := div_le_div_of_nonneg_left (by norm_num) (by positivity) h4
      _ = lam⁻¹ := by field_simp [hlam.ne']
  exact Convex.norm_image_sub_le_of_norm_deriv_le hdiff hbound hS_conv
    (show w₂ ∈ S from hw₂) (show w₁ ∈ S from hw₁)

/-- **RRRS uniform pullback contraction inequality** on `rightHalfPlane (r + 4 * lam)`:
for any `0 < lam` and `w₁, w₂ ∈ rightHalfPlane (r + 4 * lam)`,
`‖G w₁ - G w₂‖ ≤ lam⁻¹ * ‖w₁ - w₂‖`. -/
theorem IsLogCoordTract.norm_inv_sub_le {F G : ℂ → ℂ} {r y₀ lam : ℝ} {T : Set ℂ}
    (h : IsLogCoordTract F G r y₀ T) (hlam : 0 < lam)
    {w₁ w₂ : ℂ} (hw₁ : w₁ ∈ rightHalfPlane (r + 4 * lam))
    (hw₂ : w₂ ∈ rightHalfPlane (r + 4 * lam)) :
    ‖G w₁ - G w₂‖ ≤ lam⁻¹ * ‖w₁ - w₂‖ :=
  h.norm_inv_sub_le_of_re_ge hlam (le_of_lt hw₁) (le_of_lt hw₂)

/-- **RRRS uniform Lipschitz contraction** on `rightHalfPlane (r + 4 * lam)`:
for any `0 < lam`, the inverse branch `G` is `(Real.toNNReal lam⁻¹)`-Lipschitz on
`rightHalfPlane (r + 4 * lam)`. In particular, for `1 < lam`, `G` is a strict contraction. -/
theorem IsLogCoordTract.lipschitzOn_inv_rightHalfPlane {F G : ℂ → ℂ} {r y₀ lam : ℝ} {T : Set ℂ}
    (h : IsLogCoordTract F G r y₀ T) (hlam : 0 < lam) :
    LipschitzOnWith (Real.toNNReal lam⁻¹) G (rightHalfPlane (r + 4 * lam)) := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro w₁ hw₁ w₂ hw₂
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (inv_nonneg.mpr hlam.le)]
  exact h.norm_inv_sub_le hlam hw₁ hw₂

/-! ### Section 3: External Addresses, Dynamic Rays, and Pullback Contraction -/

/-- An **external address** over an index type `ι` is an infinite sequence `ℕ → ι` of tract
labels. -/
abbrev ExternalAddress (ι : Type*) : Type _ :=
  ℕ → ι

/-- The one-sided Bernoulli shift on external addresses. -/
@[expose] def shiftAddress {ι : Type*} (s : ExternalAddress ι) : ExternalAddress ι :=
  fun n ↦ s (n + 1)

/-- Definitional unfolding of `PaperLib.Dynamics.shiftAddress`. -/
theorem shiftAddress_def {ι : Type*} (s : ExternalAddress ι) :
    shiftAddress s = fun n ↦ s (n + 1) :=
  rfl

/-- Evaluation of the shifted external address `shiftAddress s` at index `n`. -/
@[simp, grind =]
theorem shiftAddress_apply {ι : Type*} (s : ExternalAddress ι) (n : ℕ) :
    shiftAddress s n = s (n + 1) :=
  rfl

/-- Iterated application of `shiftAddress` shifts the index by `k`. -/
@[simp]
theorem shiftAddress_iterate {ι : Type*} (s : ExternalAddress ι) (k n : ℕ) :
    shiftAddress^[k] s n = s (n + k) := by
  induction k generalizing s with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, shiftAddress_apply]
    ring_nf

/-- A curve `γ : ℝ → ℂ` on `(t₀, ∞)` is a **dynamic ray** (ray tail) of `f` if it is continuous
and injective on `Set.Ioi t₀`, maps into `escapingSet f`, tends to `∞` in norm, and every
forward iterate `f^[n] ∘ γ` tends to `∞` in norm as `t → ∞`. -/
@[expose] def IsDynamicRay (f : ℂ → ℂ) (t₀ : ℝ) (γ : ℝ → ℂ) : Prop :=
  ContinuousOn γ (Set.Ioi t₀) ∧ Set.InjOn γ (Set.Ioi t₀) ∧
    Set.MapsTo γ (Set.Ioi t₀) (escapingSet f) ∧
    Filter.Tendsto (fun t ↦ ‖γ t‖) Filter.atTop Filter.atTop ∧
    ∀ n : ℕ, Filter.Tendsto (fun t ↦ ‖f^[n] (γ t)‖) Filter.atTop Filter.atTop

/-- Definitional unfolding of `PaperLib.Dynamics.IsDynamicRay`. -/
theorem isDynamicRay_def (f : ℂ → ℂ) (t₀ : ℝ) (γ : ℝ → ℂ) :
    IsDynamicRay f t₀ γ =
      (ContinuousOn γ (Set.Ioi t₀) ∧ Set.InjOn γ (Set.Ioi t₀) ∧
        Set.MapsTo γ (Set.Ioi t₀) (escapingSet f) ∧
        Filter.Tendsto (fun t ↦ ‖γ t‖) Filter.atTop Filter.atTop ∧
        ∀ n : ℕ, Filter.Tendsto (fun t ↦ ‖f^[n] (γ t)‖) Filter.atTop Filter.atTop) :=
  rfl

/-- Characterization of `PaperLib.Dynamics.IsDynamicRay`. -/
@[grind =]
theorem isDynamicRay_iff {f : ℂ → ℂ} {t₀ : ℝ} {γ : ℝ → ℂ} :
    IsDynamicRay f t₀ γ ↔
      ContinuousOn γ (Set.Ioi t₀) ∧ Set.InjOn γ (Set.Ioi t₀) ∧
        Set.MapsTo γ (Set.Ioi t₀) (escapingSet f) ∧
        Filter.Tendsto (fun t ↦ ‖γ t‖) Filter.atTop Filter.atTop ∧
        ∀ n : ℕ, Filter.Tendsto (fun t ↦ ‖f^[n] (γ t)‖) Filter.atTop Filter.atTop :=
  Iff.rfl

/-- Single-step **tract pullback operator** acting on curves `γ : ℝ → ℂ` via the `i`-th inverse
branch `G i`. -/
@[expose] def tractPullbackOp {ι : Type*} (G : ι → ℂ → ℂ) (i : ι) (γ : ℝ → ℂ) : ℝ → ℂ :=
  fun t ↦ G i (γ t)

/-- Definitional unfolding of `PaperLib.Dynamics.tractPullbackOp`. -/
theorem tractPullbackOp_def {ι : Type*} (G : ι → ℂ → ℂ) (i : ι) (γ : ℝ → ℂ) :
    tractPullbackOp G i γ = fun t ↦ G i (γ t) :=
  rfl

/-- Pointwise evaluation of `PaperLib.Dynamics.tractPullbackOp`. -/
@[simp, grind =]
theorem tractPullbackOp_apply {ι : Type*} (G : ι → ℂ → ℂ) (i : ι) (γ : ℝ → ℂ) (t : ℝ) :
    tractPullbackOp G i γ t = G i (γ t) :=
  rfl

/-- Iterated `n`-step pullback of a curve `γ` along an external address `s`:
`iteratedTractPullback G s n γ t = G (s 0) (G (s 1) (... (G (s (n - 1)) (γ t)) ...))`. -/
@[expose] def iteratedTractPullback {ι : Type*} (G : ι → ℂ → ℂ) (s : ExternalAddress ι) :
    ℕ → (ℝ → ℂ) → (ℝ → ℂ)
  | 0, γ => γ
  | n + 1, γ => tractPullbackOp G (s 0) (iteratedTractPullback G (shiftAddress s) n γ)

/-- Base case of `PaperLib.Dynamics.iteratedTractPullback`. -/
@[simp, grind =]
theorem iteratedTractPullback_zero {ι : Type*} (G : ι → ℂ → ℂ) (s : ExternalAddress ι)
    (γ : ℝ → ℂ) :
    iteratedTractPullback G s 0 γ = γ :=
  rfl

/-- Left-recursive step of `PaperLib.Dynamics.iteratedTractPullback`. -/
@[simp, grind =]
theorem iteratedTractPullback_succ {ι : Type*} (G : ι → ℂ → ℂ) (s : ExternalAddress ι) (n : ℕ)
    (γ : ℝ → ℂ) :
    iteratedTractPullback G s (n + 1) γ =
      tractPullbackOp G (s 0) (iteratedTractPullback G (shiftAddress s) n γ) :=
  rfl

/-- Right-recursive identity for `PaperLib.Dynamics.iteratedTractPullback`: pulling back `n + 1`
steps along `s` equals pulling back `n` steps along `s` of the single pullback along `s n`. -/
theorem iteratedTractPullback_succ_right {ι : Type*} (G : ι → ℂ → ℂ) (s : ExternalAddress ι)
    (n : ℕ) (γ : ℝ → ℂ) :
    iteratedTractPullback G s (n + 1) γ =
      iteratedTractPullback G s n (tractPullbackOp G (s n) γ) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [iteratedTractPullback_succ, ih (shiftAddress s), shiftAddress_apply,
      ← iteratedTractPullback_succ]

/-- **Uniform single-step contraction** of the tract pullback operator on
`rightHalfPlane (r + 4 * lam)`. -/
theorem dist_tractPullbackOp_le {ι : Type*} {r lam : ℝ} {T : ι → Set ℂ}
    {F G : ι → ℂ → ℂ} {y₀ : ι → ℝ} (hsys : IsDisjointLogTractSystem r T F G y₀)
    (hlam : 0 < lam) (i : ι) {γ₁ γ₂ : ℝ → ℂ} {t : ℝ}
    (h₁ : γ₁ t ∈ rightHalfPlane (r + 4 * lam)) (h₂ : γ₂ t ∈ rightHalfPlane (r + 4 * lam)) :
    ‖tractPullbackOp G i γ₁ t - tractPullbackOp G i γ₂ t‖ ≤ lam⁻¹ * ‖γ₁ t - γ₂ t‖ :=
  (hsys.2 i).norm_inv_sub_le hlam h₁ h₂

private lemma iteratedTractPullback_mem_rightHalfPlane {ι : Type*} {R' : ℝ} {G : ι → ℂ → ℂ}
    (hmaps : ∀ i : ι, Set.MapsTo (G i) (rightHalfPlane R') (rightHalfPlane R'))
    (s : ExternalAddress ι) (n : ℕ) {γ : ℝ → ℂ} {t : ℝ} (hγ : γ t ∈ rightHalfPlane R') :
    iteratedTractPullback G s n γ t ∈ rightHalfPlane R' := by
  induction n generalizing s with
  | zero => exact hγ
  | succ n ih =>
    rw [iteratedTractPullback_succ, tractPullbackOp_apply]
    exact hmaps (s 0) (ih (shiftAddress s))

private lemma mapsTo_closedRightHalfPlane_of_mapsTo {F G : ℂ → ℂ} {r y₀ lam : ℝ} {T : Set ℂ}
    (h : IsLogCoordTract F G r y₀ T) (hlam : 0 < lam)
    (hmaps : Set.MapsTo G (rightHalfPlane (r + 4 * lam)) (rightHalfPlane (r + 4 * lam)))
    {w : ℂ} (hw : r + 4 * lam ≤ w.re) :
    r + 4 * lam ≤ (G w).re := by
  have hcl : w ∈ closure (rightHalfPlane (r + 4 * lam)) := by
    rwa [closure_rightHalfPlane]
  have hw_r : w ∈ rightHalfPlane r := by
    rw [mem_rightHalfPlane_iff]; linarith
  have hcont : ContinuousAt G w :=
    (h.differentiableOn_G.differentiableAt ((isOpen_rightHalfPlane r).mem_nhds hw_r)).continuousAt
  have hmem : G w ∈ closure (rightHalfPlane (r + 4 * lam)) := by
    obtain ⟨u, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.mp hcl
    exact mem_closure_iff_seq_limit.mpr
      ⟨fun n ↦ G (u n), fun n ↦ hmaps (hu_mem n), hcont.tendsto.comp hu_lim⟩
  rwa [closure_rightHalfPlane] at hmem

private lemma iteratedTractPullback_re_ge {ι : Type*} {r lam : ℝ} {T : ι → Set ℂ}
    {F G : ι → ℂ → ℂ} {y₀ : ι → ℝ} (hsys : IsDisjointLogTractSystem r T F G y₀)
    (hlam : 0 < lam)
    (hmaps : ∀ i : ι, Set.MapsTo (G i) (rightHalfPlane (r + 4 * lam))
      (rightHalfPlane (r + 4 * lam)))
    (s : ExternalAddress ι) (n : ℕ) {γ : ℝ → ℂ} {t : ℝ} (hγ : r + 4 * lam ≤ (γ t).re) :
    r + 4 * lam ≤ (iteratedTractPullback G s n γ t).re := by
  induction n generalizing s with
  | zero => exact hγ
  | succ n ih =>
    rw [iteratedTractPullback_succ, tractPullbackOp_apply]
    exact mapsTo_closedRightHalfPlane_of_mapsTo (hsys.2 (s 0)) hlam (hmaps (s 0))
      (ih (shiftAddress s))

/-- **Iterated `n`-step pullback contraction** on the closed right half-plane
`{w : ℂ | r + 4 * lam ≤ w.re}`: under uniform invariance of `rightHalfPlane (r + 4 * lam)`,
iterating `n` pullbacks along any external address `s` contracts pointwise distances by
`lam⁻¹ ^ n`. -/
theorem norm_iteratedPullback_sub_le_of_re_ge {ι : Type*} {r lam : ℝ} {T : ι → Set ℂ}
    {F G : ι → ℂ → ℂ} {y₀ : ι → ℝ} (hsys : IsDisjointLogTractSystem r T F G y₀)
    (hlam : 0 < lam)
    (hmaps : ∀ i : ι, Set.MapsTo (G i) (rightHalfPlane (r + 4 * lam))
      (rightHalfPlane (r + 4 * lam)))
    (s : ExternalAddress ι) (n : ℕ) {γ₁ γ₂ : ℝ → ℂ} {t : ℝ}
    (h₁ : r + 4 * lam ≤ (γ₁ t).re) (h₂ : r + 4 * lam ≤ (γ₂ t).re) :
    ‖iteratedTractPullback G s n γ₁ t - iteratedTractPullback G s n γ₂ t‖ ≤
      lam⁻¹ ^ n * ‖γ₁ t - γ₂ t‖ := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    rw [iteratedTractPullback_succ, iteratedTractPullback_succ, tractPullbackOp_apply,
      tractPullbackOp_apply]
    have hmem₁ := iteratedTractPullback_re_ge hsys hlam hmaps (shiftAddress s) n h₁
    have hmem₂ := iteratedTractPullback_re_ge hsys hlam hmaps (shiftAddress s) n h₂
    calc ‖G (s 0) (iteratedTractPullback G (shiftAddress s) n γ₁ t) -
            G (s 0) (iteratedTractPullback G (shiftAddress s) n γ₂ t)‖
        ≤ lam⁻¹ * ‖iteratedTractPullback G (shiftAddress s) n γ₁ t -
            iteratedTractPullback G (shiftAddress s) n γ₂ t‖ :=
          (hsys.2 (s 0)).norm_inv_sub_le_of_re_ge hlam hmem₁ hmem₂
      _ ≤ lam⁻¹ * (lam⁻¹ ^ n * ‖γ₁ t - γ₂ t‖) :=
          mul_le_mul_of_nonneg_left (ih (shiftAddress s)) (inv_nonneg.mpr hlam.le)
      _ = lam⁻¹ ^ (n + 1) * ‖γ₁ t - γ₂ t‖ := by rw [pow_succ']; ring

/-- **Iterated `n`-step pullback contraction** on `rightHalfPlane (r + 4 * lam)`. -/
theorem norm_iteratedPullback_sub_le {ι : Type*} {r lam : ℝ} {T : ι → Set ℂ}
    {F G : ι → ℂ → ℂ} {y₀ : ι → ℝ} (hsys : IsDisjointLogTractSystem r T F G y₀)
    (hlam : 0 < lam)
    (hmaps : ∀ i : ι, Set.MapsTo (G i) (rightHalfPlane (r + 4 * lam))
      (rightHalfPlane (r + 4 * lam)))
    (s : ExternalAddress ι) (n : ℕ) {γ₁ γ₂ : ℝ → ℂ} {t : ℝ}
    (h₁ : γ₁ t ∈ rightHalfPlane (r + 4 * lam)) (h₂ : γ₂ t ∈ rightHalfPlane (r + 4 * lam)) :
    ‖iteratedTractPullback G s n γ₁ t - iteratedTractPullback G s n γ₂ t‖ ≤
      lam⁻¹ ^ n * ‖γ₁ t - γ₂ t‖ :=
  norm_iteratedPullback_sub_le_of_re_ge hsys hlam hmaps s n (le_of_lt h₁) (le_of_lt h₂)

private lemma iterate_pullback_eq_of_orbit {ι : Type*} {r : ℝ} {T : ι → Set ℂ}
    {F G : ι → ℂ → ℂ} {y₀ : ι → ℝ} {f : ℂ → ℂ}
    (hsys : IsDisjointLogTractSystem r T F G y₀)
    (hf : ∀ i : ι, Set.EqOn f (F i) (T i))
    (s : ExternalAddress ι) {z : ℂ} (hz : ∀ k : ℕ, f^[k] z ∈ T (s k)) (t : ℝ) :
    ∀ n : ℕ, iteratedTractPullback G s n (fun _ ↦ f^[n] z) t = z := by
  intro n
  induction n generalizing s z with
  | zero => simp
  | succ n ih =>
    rw [iteratedTractPullback_succ, tractPullbackOp_apply]
    have hz' : ∀ k : ℕ, f^[k] (f z) ∈ T (shiftAddress s k) := by
      intro k
      rw [← Function.iterate_succ_apply f k z, shiftAddress_apply]
      exact hz (k + 1)
    have hstep : iteratedTractPullback G (shiftAddress s) n (fun _ ↦ f^[n + 1] z) t = f z := by
      have heq : (fun _ : ℝ ↦ f^[n + 1] z) = (fun _ : ℝ ↦ f^[n] (f z)) := by
        ext _; rw [Function.iterate_succ_apply]
      rw [heq]
      exact ih (shiftAddress s) hz'
    have hz0 : z ∈ T (s 0) := by simpa using hz 0
    rw [hstep, hf (s 0) hz0, (hsys.2 (s 0)).leftInvOn hz0]

/-- **Existence and uniqueness of fixed-address escaping ray tails (RRRS pullback limit)**:
given a disjoint logarithmic tract system with `1 < lam` whose inverse branches preserve
`rightHalfPlane (r + 4 * lam)`, a map `f` agreeing with `F i` on `T i`, an external address `s`,
and a seed family `α : ℕ → ℝ → ℂ` in `rightHalfPlane (r + 4 * lam)` with uniformly bounded
pullback step `‖G (s n) (α (n + 1) t) - α n t‖ ≤ C` and escaping norms `‖α n t‖ → ∞`:
for each `t > t₀`, there exists a **unique** point `z ∈ ℂ` whose forward iterates follow the
address `s` in `T (s k) ∩ {w | r + 4 * lam ≤ w.re}` at bounded distance from `α k t`. Moreover,
`z ∈ escapingSet f`, and the iterated pullbacks `iteratedTractPullback G s n (α n) t` converge
exponentially fast to `z` with explicit rate `(C / (1 - lam⁻¹)) * lam⁻¹ ^ n`. -/
theorem existsUnique_rayTail_of_uniformTract {ι : Type*} {r lam t₀ C : ℝ}
    {T : ι → Set ℂ} {F G : ι → ℂ → ℂ} {y₀ : ι → ℝ} {f : ℂ → ℂ}
    (hsys : IsDisjointLogTractSystem r T F G y₀) (hlam : 1 < lam)
    (hmaps : ∀ i : ι, Set.MapsTo (G i) (rightHalfPlane (r + 4 * lam))
      (rightHalfPlane (r + 4 * lam)))
    (hf : ∀ i : ι, Set.EqOn f (F i) (T i))
    (s : ExternalAddress ι) (α : ℕ → ℝ → ℂ)
    (hα_mem : ∀ n : ℕ, ∀ t ∈ Set.Ioi t₀, α n t ∈ rightHalfPlane (r + 4 * lam))
    (hα_step : ∀ n : ℕ, ∀ t ∈ Set.Ioi t₀, ‖G (s n) (α (n + 1) t) - α n t‖ ≤ C)
    (hα_esc : ∀ t ∈ Set.Ioi t₀, Filter.Tendsto (fun n ↦ ‖α n t‖) Filter.atTop Filter.atTop)
    {t : ℝ} (ht : t ∈ Set.Ioi t₀) :
    ∃ z : ℂ,
      ((∀ k : ℕ, f^[k] z ∈ T (s k) ∧ r + 4 * lam ≤ (f^[k] z).re) ∧
        (∃ B : ℝ, ∀ k : ℕ, ‖f^[k] z - α k t‖ ≤ B) ∧
        z ∈ escapingSet f ∧
        Filter.Tendsto (fun n ↦ iteratedTractPullback G s n (α n) t) Filter.atTop (𝓝 z) ∧
        (∀ n : ℕ, ‖iteratedTractPullback G s n (α n) t - z‖ ≤
          (C / (1 - lam⁻¹)) * lam⁻¹ ^ n)) ∧
      ∀ z' : ℂ,
        (∀ k : ℕ, f^[k] z' ∈ T (s k) ∧ r + 4 * lam ≤ (f^[k] z').re) →
        (∃ B : ℝ, ∀ k : ℕ, ‖f^[k] z' - α k t‖ ≤ B) →
        z' = z := by
  have hlam_pos : 0 < lam := zero_lt_one.trans hlam
  have hinv_lt : lam⁻¹ < 1 := inv_lt_one_of_one_lt₀ hlam
  have hinv_nonneg : 0 ≤ lam⁻¹ := inv_nonneg.mpr hlam_pos.le
  let seq : ℕ → ℕ → ℂ := fun k n ↦
    iteratedTractPullback G (shiftAddress^[k] s) n (α (k + n)) t
  have hseq_mem : ∀ k n : ℕ, seq k n ∈ rightHalfPlane (r + 4 * lam) := fun k n ↦
    iteratedTractPullback_mem_rightHalfPlane hmaps (shiftAddress^[k] s) n (hα_mem (k + n) t ht)
  have hseq_step : ∀ k n : ℕ, dist (seq k n) (seq k (n + 1)) ≤ C * lam⁻¹ ^ n := fun k n ↦ by
    rw [dist_eq_norm, norm_sub_rev]
    change ‖iteratedTractPullback G (shiftAddress^[k] s) (n + 1) (α (k + (n + 1))) t -
      iteratedTractPullback G (shiftAddress^[k] s) n (α (k + n)) t‖ ≤ C * lam⁻¹ ^ n
    rw [iteratedTractPullback_succ_right]
    have hmem1 : tractPullbackOp G (shiftAddress^[k] s n) (α (k + (n + 1))) t ∈
        rightHalfPlane (r + 4 * lam) := hmaps _ (hα_mem (k + (n + 1)) t ht)
    have h1 := norm_iteratedPullback_sub_le hsys hlam_pos hmaps (shiftAddress^[k] s) n
      hmem1 (hα_mem (k + n) t ht)
    have h2 : ‖tractPullbackOp G (shiftAddress^[k] s n) (α (k + (n + 1))) t - α (k + n) t‖ ≤
        C := by
      rw [tractPullbackOp_apply, shiftAddress_iterate, add_comm n k, ← add_assoc]
      exact hα_step (k + n) t ht
    calc _ ≤ lam⁻¹ ^ n * ‖tractPullbackOp G (shiftAddress^[k] s n) (α (k + (n + 1))) t -
            α (k + n) t‖ := h1
      _ ≤ lam⁻¹ ^ n * C := mul_le_mul_of_nonneg_left h2 (pow_nonneg hinv_nonneg n)
      _ = C * lam⁻¹ ^ n := mul_comm _ _
  have hlim_ex : ∀ k : ℕ, ∃ w : ℂ, Filter.Tendsto (seq k) Filter.atTop (𝓝 w) := fun k ↦
    cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric lam⁻¹ C hinv_lt (hseq_step k))
  choose lim hlim using hlim_ex
  have hrate : ∀ k n : ℕ, ‖seq k n - lim k‖ ≤ (C / (1 - lam⁻¹)) * lam⁻¹ ^ n := fun k n ↦ by
    have hd := dist_le_of_le_geometric_of_tendsto lam⁻¹ C hinv_lt (hseq_step k) (hlim k) n
    rw [dist_eq_norm] at hd; exact hd.trans_eq (by ring)
  have hlim_re : ∀ k : ℕ, r + 4 * lam ≤ (lim k).re := fun k ↦ by
    have hcl : lim k ∈ closure (rightHalfPlane (r + 4 * lam)) :=
      mem_closure_of_tendsto (hlim k) (Filter.Eventually.of_forall (hseq_mem k))
    rwa [closure_rightHalfPlane] at hcl
  have hlim_rec : ∀ k : ℕ, lim k = G (s k) (lim (k + 1)) := fun k ↦ by
    have hrec_seq : ∀ n : ℕ, seq k (n + 1) = G (s k) (seq (k + 1) n) := fun n ↦ by
      simp only [seq, iteratedTractPullback_succ, tractPullbackOp_apply, shiftAddress_iterate,
        zero_add]
      rw [show shiftAddress (shiftAddress^[k] s) = shiftAddress^[k + 1] s from
        funext fun m ↦ by simp [Nat.add_comm, Nat.add_left_comm],
        show k + (n + 1) = k + 1 + n by omega]
    have hG_cont : ContinuousAt (G (s k)) (lim (k + 1)) :=
      ((hsys.2 (s k)).differentiableOn_G.differentiableAt ((isOpen_rightHalfPlane r).mem_nhds
        (by rw [mem_rightHalfPlane_iff]; linarith [hlim_re (k + 1)]))).continuousAt
    exact tendsto_nhds_unique ((hlim k).comp (tendsto_add_atTop_nat 1))
      ((hG_cont.tendsto.comp (hlim (k + 1))).congr (fun n ↦ (hrec_seq n).symm))
  have hlim_T : ∀ k : ℕ, lim k ∈ T (s k) := fun k ↦ by
    rw [hlim_rec k]
    exact (hsys.2 (s k)).mapsTo_G (by rw [mem_rightHalfPlane_iff]; linarith [hlim_re (k + 1)])
  have hlim_iter : ∀ k : ℕ, f^[k] (lim 0) = lim k := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, hf (s k) (hlim_T k), hlim_rec k]
      exact (hsys.2 (s k)).rightInvOn (by rw [mem_rightHalfPlane_iff]; linarith [hlim_re (k + 1)])
  have hlim_dist : ∀ k : ℕ, ‖f^[k] (lim 0) - α k t‖ ≤ C / (1 - lam⁻¹) := fun k ↦ by
    rw [hlim_iter k, norm_sub_rev]; simpa [seq] using hrate k 0
  have hlim_esc : lim 0 ∈ escapingSet f := by
    rw [mem_escapingSet_iff_tendsto_norm_atTop, Filter.tendsto_atTop]; intro M
    filter_upwards [(Filter.tendsto_atTop.mp (hα_esc t ht)) (M + C / (1 - lam⁻¹))] with k hk
    have htri : ‖α k t‖ ≤ ‖f^[k] (lim 0)‖ + ‖f^[k] (lim 0) - α k t‖ := by
      simpa using norm_sub_le (f^[k] (lim 0)) (f^[k] (lim 0) - α k t)
    linarith [hlim_dist k]
  refine ⟨lim 0, ⟨fun k ↦ ⟨by rw [hlim_iter k]; exact hlim_T k,
      by rw [hlim_iter k]; exact hlim_re k⟩,
    ⟨C / (1 - lam⁻¹), hlim_dist⟩, hlim_esc, by simpa [seq] using hlim 0,
    fun n ↦ by simpa [seq] using hrate 0 n⟩, ?_⟩
  rintro z hz_orb ⟨B, hz_dist⟩
  have hbound : ∀ n : ℕ, ‖z - seq 0 n‖ ≤ max B 0 * lam⁻¹ ^ n := fun n ↦ by
    rw [← iterate_pullback_eq_of_orbit hsys hf s (fun k ↦ (hz_orb k).1) t n]
    have hcontr := norm_iteratedPullback_sub_le_of_re_ge hsys hlam_pos hmaps s n
      (γ₁ := fun _ ↦ f^[n] z) (hz_orb n).2 (le_of_lt (hα_mem n t ht))
    simpa [seq, mul_comm] using hcontr.trans
      (mul_le_mul_of_nonneg_left ((hz_dist n).trans (le_max_left B 0)) (pow_nonneg hinv_nonneg n))
  have hdiff_zero := squeeze_zero (fun _ ↦ norm_nonneg _) hbound <| by
    simpa using Filter.Tendsto.const_mul (max B 0)
      (tendsto_pow_atTop_nhds_zero_of_lt_one hinv_nonneg hinv_lt)
  exact tendsto_nhds_unique (tendsto_iff_norm_sub_tendsto_zero.mpr
    (by simpa [norm_sub_rev] using hdiff_zero)) (hlim 0)

private lemma continuousOn_iteratedTractPullback {ι : Type*} {r R' : ℝ} {T : ι → Set ℂ}
    {F G : ι → ℂ → ℂ} {y₀ : ι → ℝ} (hsys : IsDisjointLogTractSystem r T F G y₀)
    (hR' : r < R') (hmaps : ∀ i : ι, Set.MapsTo (G i) (rightHalfPlane R') (rightHalfPlane R'))
    (s : ExternalAddress ι) (n : ℕ) {γ : ℝ → ℂ} {U : Set ℝ}
    (hγ_cont : ContinuousOn γ U) (hγ_mem : ∀ t ∈ U, γ t ∈ rightHalfPlane R') :
    ContinuousOn (iteratedTractPullback G s n γ) U := by
  induction n generalizing s with
  | zero => exact hγ_cont
  | succ n ih =>
    rw [iteratedTractPullback_succ]
    have hG_cont : ContinuousOn (G (s 0)) (rightHalfPlane R') :=
      (hsys.2 (s 0)).differentiableOn_G.continuousOn.mono (rightHalfPlane_anti hR'.le)
    exact hG_cont.comp (ih (shiftAddress s)) fun t ht ↦
      iteratedTractPullback_mem_rightHalfPlane hmaps (shiftAddress s) n (hγ_mem t ht)

/-- **Existence of a dynamic ray tail for a uniform tract system**: if in addition the seed
curves `α n` are continuous on `Set.Ioi t₀`, grow to `∞` as `t → ∞` at every level `k`, and
separate distinct parameters (`‖α k t₁ - α k t₂‖` is unbounded in `k` for `t₁ ≠ t₂`), then the
unique pullback limit defines a genuine dynamic ray `IsDynamicRay f t₀ γ` with prescribed
external address `s`. -/
theorem exists_dynamicRay_of_uniformTract {ι : Type*} {r lam t₀ C : ℝ}
    {T : ι → Set ℂ} {F G : ι → ℂ → ℂ} {y₀ : ι → ℝ} {f : ℂ → ℂ}
    (hsys : IsDisjointLogTractSystem r T F G y₀) (hlam : 1 < lam)
    (hmaps : ∀ i : ι, Set.MapsTo (G i) (rightHalfPlane (r + 4 * lam))
      (rightHalfPlane (r + 4 * lam)))
    (hf : ∀ i : ι, Set.EqOn f (F i) (T i))
    (s : ExternalAddress ι) (α : ℕ → ℝ → ℂ)
    (hα_mem : ∀ n : ℕ, ∀ t ∈ Set.Ioi t₀, α n t ∈ rightHalfPlane (r + 4 * lam))
    (hα_step : ∀ n : ℕ, ∀ t ∈ Set.Ioi t₀, ‖G (s n) (α (n + 1) t) - α n t‖ ≤ C)
    (hα_esc : ∀ t ∈ Set.Ioi t₀, Filter.Tendsto (fun n ↦ ‖α n t‖) Filter.atTop Filter.atTop)
    (hα_cont : ∀ n : ℕ, ContinuousOn (α n) (Set.Ioi t₀))
    (hα_grow : ∀ k : ℕ, Filter.Tendsto (fun t ↦ ‖α k t‖) Filter.atTop Filter.atTop)
    (hα_sep : ∀ t₁ ∈ Set.Ioi t₀, ∀ t₂ ∈ Set.Ioi t₀, t₁ ≠ t₂ →
      ¬ ∃ M : ℝ, ∀ k : ℕ, ‖α k t₁ - α k t₂‖ ≤ M) :
    ∃ γ : ℝ → ℂ,
      IsDynamicRay f t₀ γ ∧
      (∀ t ∈ Set.Ioi t₀, ∀ k : ℕ, f^[k] (γ t) ∈ T (s k)) ∧
      (∀ t ∈ Set.Ioi t₀, ∀ n : ℕ,
        ‖iteratedTractPullback G s n (α n) t - γ t‖ ≤ (C / (1 - lam⁻¹)) * lam⁻¹ ^ n) := by
  classical
  have hlam_pos : 0 < lam := zero_lt_one.trans hlam
  have hinv_lt : lam⁻¹ < 1 := inv_lt_one_of_one_lt₀ hlam
  have hinv_nonneg : 0 ≤ lam⁻¹ := inv_nonneg.mpr hlam_pos.le
  have hR' : r < r + 4 * lam := by linarith
  have hpt : ∀ t : ℝ, ∃ z : ℂ, t ∈ Set.Ioi t₀ →
      (∀ k : ℕ, f^[k] z ∈ T (s k) ∧ r + 4 * lam ≤ (f^[k] z).re) ∧
      (∃ B : ℝ, ∀ k : ℕ, ‖f^[k] z - α k t‖ ≤ B) ∧ z ∈ escapingSet f ∧
      Filter.Tendsto (fun n ↦ iteratedTractPullback G s n (α n) t) Filter.atTop (𝓝 z) ∧
      (∀ n : ℕ, ‖iteratedTractPullback G s n (α n) t - z‖ ≤
        (C / (1 - lam⁻¹)) * lam⁻¹ ^ n) := fun t ↦ by
    by_cases ht : t ∈ Set.Ioi t₀
    · obtain ⟨z, hz, _⟩ :=
        existsUnique_rayTail_of_uniformTract hsys hlam hmaps hf s α hα_mem hα_step hα_esc ht
      exact ⟨z, fun _ ↦ hz⟩
    · exact ⟨0, fun h ↦ absurd h ht⟩
  choose γ hγ using hpt
  have hγ_dist : ∀ t ∈ Set.Ioi t₀, ∀ k : ℕ, ‖f^[k] (γ t) - α k t‖ ≤ C / (1 - lam⁻¹) := by
    intro t ht k
    have hzk := (hγ t ht).1
    obtain ⟨w, hw, _⟩ := existsUnique_rayTail_of_uniformTract hsys hlam hmaps hf
      (shiftAddress^[k] s) (fun n ↦ α (k + n)) (fun n u hu ↦ hα_mem (k + n) u hu)
      (fun n u hu ↦ by rw [shiftAddress_iterate, add_comm n k, ← add_assoc]; exact hα_step _ u hu)
      (fun u hu ↦ by
        rw [show (fun n ↦ ‖α (k + n) u‖) = (fun n ↦ ‖α (n + k) u‖) by ext n; rw [add_comm]]
        exact (hα_esc u hu).comp (tendsto_add_atTop_nat k)) ht
    have hfk_eq : f^[k] (γ t) = w := by
      obtain ⟨B, hB⟩ := (hγ t ht).2.1
      have hfk_orb : ∀ m : ℕ, f^[m] (f^[k] (γ t)) ∈ T (shiftAddress^[k] s m) ∧
          r + 4 * lam ≤ (f^[m] (f^[k] (γ t))).re := fun m ↦ by
        rw [← Function.iterate_add_apply, shiftAddress_iterate]; exact hzk (m + k)
      have hb : ∀ n : ℕ,
          ‖f^[k] (γ t) - iteratedTractPullback G (shiftAddress^[k] s) n (α (k + n)) t‖ ≤
            max B 0 * lam⁻¹ ^ n := fun n ↦ by
        rw [← iterate_pullback_eq_of_orbit hsys hf (shiftAddress^[k] s)
          (fun m ↦ (hfk_orb m).1) t n]
        have hcontr := norm_iteratedPullback_sub_le_of_re_ge hsys hlam_pos hmaps
          (shiftAddress^[k] s) n (γ₁ := fun _ ↦ f^[n] (f^[k] (γ t)))
          (hfk_orb n).2 (le_of_lt (hα_mem (k + n) t ht))
        have hfk_dist : ‖f^[n] (f^[k] (γ t)) - α (k + n) t‖ ≤ B := by
          rw [← Function.iterate_add_apply, add_comm k n]; exact hB (n + k)
        simpa [mul_comm] using hcontr.trans
          (mul_le_mul_of_nonneg_left (hfk_dist.trans (le_max_left B 0)) (pow_nonneg hinv_nonneg n))
      have hdiff0 := squeeze_zero (fun _ ↦ norm_nonneg _) hb <| by
        simpa using Filter.Tendsto.const_mul (max B 0)
          (tendsto_pow_atTop_nhds_zero_of_lt_one hinv_nonneg hinv_lt)
      exact tendsto_nhds_unique (tendsto_iff_norm_sub_tendsto_zero.mpr
        (by simpa [norm_sub_rev] using hdiff0)) hw.2.2.2.1
    rw [hfk_eq, norm_sub_rev]; simpa using hw.2.2.2.2 0
  have hcont : ContinuousOn γ (Set.Ioi t₀) := by
    have hgeo : Filter.Tendsto (fun n : ℕ ↦ (C / (1 - lam⁻¹)) * lam⁻¹ ^ n)
        Filter.atTop (𝓝 0) := by
      simpa using Filter.Tendsto.const_mul (C / (1 - lam⁻¹))
        (tendsto_pow_atTop_nhds_zero_of_lt_one hinv_nonneg hinv_lt)
    have hunif : TendstoUniformlyOn (fun n t ↦ iteratedTractPullback G s n (α n) t)
        γ Filter.atTop (Set.Ioi t₀) := Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ by
      filter_upwards [(tendsto_order.mp hgeo).2 ε hε] with n hn t ht
      rw [dist_comm, dist_eq_norm]; exact ((hγ t ht).2.2.2.2 n).trans_lt hn
    exact hunif.continuousOn (Filter.Eventually.of_forall fun n ↦
      continuousOn_iteratedTractPullback hsys hR' hmaps s n (hα_cont n) (hα_mem n)).frequently
  have hinj : Set.InjOn γ (Set.Ioi t₀) := fun t₁ ht₁ t₂ ht₂ heq ↦ by
    by_contra hne
    refine hα_sep t₁ ht₁ t₂ ht₂ hne ⟨2 * (C / (1 - lam⁻¹)), fun k ↦ ?_⟩
    have h1 := norm_add_le (f^[k] (γ t₁) - α k t₁) (α k t₂ - f^[k] (γ t₂))
    rw [show f^[k] (γ t₁) - α k t₁ + (α k t₂ - f^[k] (γ t₂)) = α k t₂ - α k t₁ by
      rw [heq]; ring, norm_sub_rev (α k t₂), norm_sub_rev (α k t₂)] at h1
    linarith [hγ_dist t₁ ht₁ k, hγ_dist t₂ ht₂ k]
  have hgrow_all : ∀ k : ℕ, Filter.Tendsto (fun t ↦ ‖f^[k] (γ t)‖) Filter.atTop Filter.atTop := by
    intro k; rw [Filter.tendsto_atTop]; intro M
    filter_upwards [(Filter.tendsto_atTop.mp (hα_grow k)) (M + C / (1 - lam⁻¹)),
      Filter.eventually_gt_atTop t₀] with t htM ht0
    have htri := norm_sub_le (f^[k] (γ t)) (f^[k] (γ t) - α k t)
    rw [sub_sub_cancel] at htri; linarith [hγ_dist t ht0 k]
  refine ⟨γ, ⟨hcont, hinj, fun t ht ↦ (hγ t ht).2.2.1, by simpa using hgrow_all 0, hgrow_all⟩,
    fun t ht k ↦ ((hγ t ht).1 k).1, fun t ht n ↦ (hγ t ht).2.2.2.2 n⟩

/-! ### Section 4: Canonical Exponential Tract Witnesses and Sharpness Counterexample -/

/-- The principal logarithmic coordinate tract `{w : ℂ | r < (Complex.exp w).re ∧ |w.im| < π / 2}`
of the complex exponential map over `rightHalfPlane r`. -/
@[expose] def expLogTract (r : ℝ) : Set ℂ :=
  {w : ℂ | r < (Complex.exp w).re ∧ |w.im| < Real.pi / 2}

/-- Definitional unfolding of `PaperLib.Dynamics.expLogTract`. -/
theorem expLogTract_def (r : ℝ) :
    expLogTract r = {w : ℂ | r < (Complex.exp w).re ∧ |w.im| < Real.pi / 2} :=
  rfl

/-- Membership characterization for `PaperLib.Dynamics.expLogTract`. -/
@[grind =]
theorem mem_expLogTract_iff {r : ℝ} {w : ℂ} :
    w ∈ expLogTract r ↔ r < (Complex.exp w).re ∧ |w.im| < Real.pi / 2 :=
  Iff.rfl

private lemma isLogCoordTract_exp_int {r : ℝ} (hr : 0 < r) (k : ℤ) :
    let y : ℝ := 2 * Real.pi * (k : ℝ)
    IsLogCoordTract Complex.exp (fun z ↦ Complex.log z + (y : ℂ) * Complex.I) r y
      {w : ℂ | r < (Complex.exp w).re ∧ |w.im - y| < Real.pi / 2} := by
  intro y
  have hexp_per : ∀ w : ℂ, Complex.exp (w + (y : ℂ) * Complex.I) = Complex.exp w := fun w ↦ by
    rw [Complex.exp_add, show (y : ℂ) * Complex.I = (k : ℂ) * (2 * Real.pi * Complex.I) by
      dsimp [y]; push_cast; ring, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  refine ⟨(isOpen_lt continuous_const (Complex.continuous_re.comp Complex.continuous_exp)).inter
      (isOpen_lt (Complex.continuous_im.sub continuous_const).abs continuous_const),
    fun w hw ↦ by rw [mem_horizStrip_iff]; linarith [hw.2, Real.pi_pos],
    Complex.differentiable_exp.differentiableOn,
    fun z hz ↦ ((Complex.differentiableAt_log
      (Complex.mem_slitPlane_iff.mpr (Or.inl (hr.trans hz)))).add
      (differentiableAt_const _)).differentiableWithinAt,
    fun _ hw ↦ hw.1, fun z hz ↦ ?_, fun w hw ↦ ?_, fun z hz ↦ ?_⟩
  · have hre : 0 < z.re := hr.trans hz
    have hne : z ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hre; exact lt_irrefl 0 hre
    exact ⟨by rw [hexp_per, Complex.exp_log hne]; exact hz,
      by simpa [Complex.log_im] using Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)⟩
  · have hsub : Complex.exp (w - (y : ℂ) * Complex.I) = Complex.exp w := by
      simpa [sub_add_cancel] using (hexp_per (w - (y : ℂ) * Complex.I)).symm
    have him : (w - (y : ℂ) * Complex.I).im = w.im - y := by simp
    have hlog := Complex.log_exp
      (by rw [him]; linarith [(abs_lt.mp hw.2).1, Real.pi_pos])
      (by rw [him]; linarith [(abs_lt.mp hw.2).2, Real.pi_pos])
    rw [hsub] at hlog; rw [hlog]; ring
  · have hre : 0 < z.re := hr.trans hz
    rw [hexp_per, Complex.exp_log fun h0 ↦ by
      rw [h0, Complex.zero_re] at hre; exact lt_irrefl 0 hre]

/-- **Exponential tract witness**: for every `0 < r`, `Complex.exp` and `Complex.log` form a
logarithmic coordinate tract between `expLogTract r` and `rightHalfPlane r`. -/
theorem isLogCoordTract_exp {r : ℝ} (hr : 0 < r) :
    IsLogCoordTract Complex.exp Complex.log r 0 (expLogTract r) := by
  simpa [expLogTract_def] using isLogCoordTract_exp_int hr 0

/-- **Non-`Subsingleton` disjoint logarithmic tract system witness**: for every `0 < r`, the
`ℤ`-indexed horizontal strips `{w | r < (Complex.exp w).re ∧ |w.im - 2πk| < π/2}` with inverse
branches `z ↦ Complex.log z + (2πk)i` form a pairwise disjoint logarithmic coordinate tract system
for `Complex.exp` over `rightHalfPlane r`, with `¬ Subsingleton ℤ`. -/
theorem isDisjointLogTractSystem_exp {r : ℝ} (hr : 0 < r) :
    let y₀ : ℤ → ℝ := fun k ↦ 2 * Real.pi * (k : ℝ)
    let T : ℤ → Set ℂ := fun k ↦ {w : ℂ | r < (Complex.exp w).re ∧ |w.im - y₀ k| < Real.pi / 2}
    let F : ℤ → ℂ → ℂ := fun _ ↦ Complex.exp
    let G : ℤ → ℂ → ℂ := fun k z ↦ Complex.log z + ((y₀ k : ℝ) : ℂ) * Complex.I
    IsDisjointLogTractSystem r T F G y₀ ∧ ¬ Subsingleton ℤ := by
  dsimp only; set y₀ : ℤ → ℝ := fun k ↦ 2 * Real.pi * (k : ℝ)
  refine ⟨⟨fun i j hij ↦ Set.disjoint_left.mpr fun w hwi hwj ↦ ?_,
    fun k ↦ isLogCoordTract_exp_int hr k⟩, fun hsub ↦ absurd (hsub.elim (0 : ℤ) 1) (by decide)⟩
  have h1 : |y₀ j - y₀ i| ≤ |w.im - y₀ i| + |w.im - y₀ j| :=
    (abs_sub_le _ w.im _).trans_eq (by rw [abs_sub_comm (y₀ j) w.im, add_comm])
  have h2 : |y₀ j - y₀ i| = 2 * Real.pi * |(i : ℝ) - j| := by
    dsimp [y₀]; rw [show 2 * Real.pi * (j : ℝ) - 2 * Real.pi * (i : ℝ) =
      -(2 * Real.pi) * ((i : ℝ) - j) by ring, abs_mul, abs_neg,
      abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  have hij' : (1 : ℝ) ≤ |(i : ℝ) - j| := by exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hij)
  nlinarith [Real.pi_pos, hwi.2, hwj.2]

/-- The Eremenko--Lyubich expansion bound applied to `Complex.exp` on `expLogTract r`. -/
theorem exp_norm_deriv_ge {r : ℝ} (hr : 0 < r) {w : ℂ} (hw : w ∈ expLogTract r) :
    ((Complex.exp w).re - r) / 4 ≤ ‖deriv Complex.exp w‖ :=
  (isLogCoordTract_exp hr).norm_deriv_ge hw

/-- The complex exponential `Complex.exp` belongs to the Eremenko--Lyubich class $\mathcal{B}$. -/
theorem isEremenkoLyubich_exp : IsEremenkoLyubich Complex.exp := by
  have h := isEremenkoLyubich_const_mul_exp (c := (1 : ℂ)) one_ne_zero
  rwa [show (fun z : ℂ ↦ (1 : ℂ) * Complex.exp z) = Complex.exp from funext fun _ ↦ one_mul _]
    at h

/-- **Logarithmic tract witness for `Complex.exp`**: for every `0 < R`, the right half-plane
`rightHalfPlane (Real.log R)` is a logarithmic tract of `Complex.exp` over `{w : ℂ | R < ‖w‖}`. -/
theorem isLogarithmicTract_exp {R : ℝ} (hR : 0 < R) :
    IsLogarithmicTract Complex.exp R (rightHalfPlane (Real.log R)) := by
  refine isLogarithmicTract_of_exists_log_lift hR (isOpen_rightHalfPlane _) (fun hbdd ↦ ?_)
    Complex.differentiable_exp.differentiableOn (fun z hz ↦ ?_)
    differentiable_id.differentiableOn differentiable_id.differentiableOn
    (fun _ h ↦ h) (fun _ h ↦ h) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  · obtain ⟨M, hM⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hbdd
    let z : ℂ := ((max (Real.log R) M + 1 : ℝ) : ℂ)
    have h1 := hM (show z ∈ rightHalfPlane (Real.log R) by
      simp only [mem_rightHalfPlane_iff, z, Complex.ofReal_re]
      linarith [le_max_left (Real.log R) M])
    rw [Metric.mem_closedBall, dist_zero_right] at h1
    have hre : z.re ≤ ‖z‖ := Complex.re_le_norm z
    simp only [z, Complex.ofReal_re] at hre; linarith [le_max_right (Real.log R) M]
  · rw [frontier_rightHalfPlane] at hz
    rw [Complex.norm_exp, mem_ofPred_eq.mp hz, Real.exp_log hR]

private lemma not_isSimplyConnected_exterior {R : ℝ} (hR : 0 < R) :
    ¬ IsSimplyConnected {w : ℂ | R < ‖w‖} := by
  intro hsc
  have h0_mem : (0 : ℂ) ∈ TauCeti.filledHull {w : ℂ | R < ‖w‖} := by
    rw [TauCeti.mem_filledHull_iff]
    refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := R)).subset fun w hw ↦ ?_
    simpa [Metric.mem_closedBall, dist_zero_right] using
      not_lt.mp (connectedComponentIn_subset _ _ hw)
  have h0_in : (0 : ℂ) ∈ {w : ℂ | R < ‖w‖} :=
    hsc.filledHull_subset (isOpen_lt continuous_const continuous_norm) h0_mem
  simp only [mem_ofPred_eq, norm_zero] at h0_in; exact hR.not_ge h0_in.le

/-- **Non-tract obstruction**: the identity map on the exterior domain `{w : ℂ | R < ‖w‖}` is not
a logarithmic tract, because `{w : ℂ | R < ‖w‖}` is not simply connected for `0 < R`. -/
theorem not_isLogarithmicTract_id (R : ℝ) :
    ¬ IsLogarithmicTract id R {w : ℂ | R < ‖w‖} :=
  fun h ↦ not_isSimplyConnected_exterior h.radius_pos h.isSimplyConnected

/-- **Non-tract obstruction for monomials**: `z ↦ z ^ d` on `{w : ℂ | R < ‖w‖}` is not a
logarithmic tract for any `R : ℝ` and `d : ℕ`. -/
theorem not_isLogarithmicTract_pow (R : ℝ) (d : ℕ) :
    ¬ IsLogarithmicTract (fun z : ℂ ↦ z ^ d) R {w : ℂ | R < ‖w‖} :=
  fun h ↦ not_isSimplyConnected_exterior h.radius_pos h.isSimplyConnected

/-- **Non-vacuity witness for `exists_dynamicRay_of_uniformTract`**: the shifted exponential
`f(w) = Complex.exp (w - 10)` admits a uniform logarithmic coordinate tract on which the inverse
branch `G(z) = 10 + Complex.log z` preserves `rightHalfPlane 9` (`r = 1`, `λ = 2`), yielding a
genuine dynamic ray tail on `Set.Ioi 14`. -/
theorem exists_dynamicRay_shifted_exp :
    ∃ γ : ℝ → ℂ, IsDynamicRay (fun w : ℂ ↦ Complex.exp (w - 10)) 14 γ := by
  let f : ℂ → ℂ := fun w ↦ Complex.exp (w - 10)
  let G : ℂ → ℂ := fun z ↦ 10 + Complex.log z
  let T₀ : Set ℂ := {w : ℂ | 1 < (Complex.exp (w - 10)).re ∧ |w.im| < Real.pi / 2}
  have hT₀ : IsLogCoordTract f G 1 0 T₀ := by
    have h_exp := isLogCoordTract_exp (r := 1) one_pos
    refine ⟨(isOpen_lt continuous_const (Complex.continuous_re.comp (Complex.continuous_exp.comp
        (continuous_id.sub continuous_const)))).inter
        (isOpen_lt Complex.continuous_im.abs continuous_const),
      fun w hw ↦ by rw [mem_horizStrip_iff, sub_zero]; linarith [hw.2, Real.pi_pos],
      (Complex.differentiable_exp.comp
        (differentiable_id.sub (differentiable_const 10))).differentiableOn,
      fun z hz ↦ ((differentiableAt_const (10 : ℂ)).add (Complex.differentiableAt_log
        (Complex.mem_slitPlane_iff.mpr
          (Or.inl (by linarith [mem_rightHalfPlane_iff.mp hz]))))).differentiableWithinAt,
      fun _ hw ↦ hw.1, fun z hz ↦ by
        have hm := h_exp.mapsTo_G hz; rw [mem_expLogTract_iff] at hm
        exact ⟨by simpa [G] using hm.1, by simpa [G] using hm.2⟩,
      fun w hw ↦ by
        have hl := h_exp.leftInvOn (x := w - 10) ⟨hw.1, by simpa using hw.2⟩
        dsimp only [f, G]; linear_combination hl,
      fun z hz ↦ by simpa [f, G] using h_exp.rightInvOn hz⟩
  have hsys : IsDisjointLogTractSystem (ι := Unit) 1 (fun _ ↦ T₀) (fun _ ↦ f) (fun _ ↦ G)
      (fun _ ↦ 0) := ⟨fun i j hij ↦ absurd (Subsingleton.elim i j) hij, fun _ ↦ hT₀⟩
  have hmaps : ∀ _ : Unit,
      Set.MapsTo G (rightHalfPlane (1 + 4 * 2)) (rightHalfPlane (1 + 4 * 2)) := fun _ z hz ↦ by
    rw [mem_rightHalfPlane_iff] at hz ⊢
    have hlog := Real.log_pos (lt_of_lt_of_le (by linarith) (Complex.re_le_norm z))
    simp only [G, Complex.add_re, Complex.log_re, show (10 : ℂ).re = 10 by norm_num]; linarith
  let g : ℝ → ℝ := fun x ↦ Real.exp (x - 10)
  have he4 : (16 : ℝ) ≤ Real.exp 4 := by
    have hp : (2 : ℝ) ^ 4 ≤ Real.exp 1 ^ 4 := by gcongr; linarith [Real.add_one_le_exp (1 : ℝ)]
    rw [← Real.exp_nat_mul] at hp; norm_num at hp; exact hp
  have hg_step : ∀ x : ℝ, 14 ≤ x → x + 2 ≤ g x := fun x hx ↦ by
    have hs : g x = Real.exp 4 * Real.exp (x - 14) := by
      dsimp only [g]; rw [← Real.exp_add]; congr 1; ring
    rw [hs]; nlinarith [Real.exp_pos (x - 14), Real.add_one_le_exp (x - 14)]
  have hg_iter_ge : ∀ n : ℕ, ∀ x : ℝ, 14 ≤ x → x + 2 * (n : ℝ) ≤ g^[n] x := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      intro x hx; rw [Function.iterate_succ_apply']
      have := ih x hx; have := hg_step (g^[n] x) (by linarith [Nat.cast_nonneg (α := ℝ) n])
      push_cast; linarith
  let α : ℕ → ℝ → ℂ := fun n t ↦ ((g^[n] t : ℝ) : ℂ)
  have hα_norm : ∀ n : ℕ, ∀ {t : ℝ}, 14 ≤ t → ‖α n t‖ = g^[n] t := fun n t ht ↦ by
    have h1 := hg_iter_ge n t ht
    simp only [α, Complex.norm_real,
      Real.norm_of_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n] : 0 ≤ g^[n] t)]
  have hα_mem : ∀ n : ℕ, ∀ t ∈ Set.Ioi (14 : ℝ), α n t ∈ rightHalfPlane (1 + 4 * 2) :=
    fun n t ht ↦ by
      simp only [mem_rightHalfPlane_iff, α, Complex.ofReal_re]
      linarith [hg_iter_ge n t (le_of_lt ht), Nat.cast_nonneg (α := ℝ) n, mem_Ioi.mp ht]
  have hα_step : ∀ n : ℕ, ∀ t ∈ Set.Ioi (14 : ℝ),
      ‖(fun _ : Unit ↦ G) () (α (n + 1) t) - α n t‖ ≤ 0 := fun n t _ ↦ by
    have hgt : 0 < g^[n + 1] t := by rw [Function.iterate_succ_apply']; exact Real.exp_pos _
    have hlog : Complex.log ((g^[n + 1] t : ℝ) : ℂ) = ((g^[n] t - 10 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_log hgt.le, Function.iterate_succ_apply', Real.log_exp]
    change ‖(10 + Complex.log (α (n + 1) t)) - α n t‖ ≤ 0
    dsimp only [α]; rw [hlog, show ((10 : ℂ) + ((g^[n] t - 10 : ℝ) : ℂ) - ((g^[n] t : ℝ) : ℂ)) =
      0 by push_cast; ring, norm_zero]
  have hα_esc : ∀ t ∈ Set.Ioi (14 : ℝ),
      Filter.Tendsto (fun n ↦ ‖α n t‖) Filter.atTop Filter.atTop := fun t ht ↦
    Filter.tendsto_atTop.mpr fun M ↦ Filter.eventually_atTop.mpr ⟨Nat.ceil (max M 0), fun n hn ↦ by
      rw [hα_norm n (le_of_lt ht)]
      linarith [hg_iter_ge n t (le_of_lt ht), (Nat.le_ceil _).trans (Nat.cast_le.mpr hn),
        le_max_left M 0, mem_Ioi.mp ht]⟩
  have hα_cont : ∀ n : ℕ, ContinuousOn (α n) (Set.Ioi (14 : ℝ)) := fun n ↦
    (Complex.continuous_ofReal.comp
      ((Real.continuous_exp.comp (continuous_id.sub continuous_const)).iterate n)).continuousOn
  have hα_grow : ∀ k : ℕ, Filter.Tendsto (fun t ↦ ‖α k t‖) Filter.atTop Filter.atTop := fun k ↦
    Filter.tendsto_atTop.mpr fun M ↦ Filter.eventually_atTop.mpr ⟨max M 14, fun t ht ↦ by
      rw [hα_norm k (le_trans (le_max_right M 14) ht)]
      linarith [hg_iter_ge k t (le_trans (le_max_right M 14) ht),
        Nat.cast_nonneg (α := ℝ) k, le_trans (le_max_left M 14) ht]⟩
  have hα_sep : ∀ t₁ ∈ Set.Ioi (14 : ℝ), ∀ t₂ ∈ Set.Ioi (14 : ℝ), t₁ ≠ t₂ →
      ¬ ∃ M : ℝ, ∀ k : ℕ, ‖α k t₁ - α k t₂‖ ≤ M := by
    have hgap : ∀ x y : ℝ, 14 ≤ x → x < y → 16 * (y - x) ≤ g y - g x := fun x y hx _ ↦ by
      rw [show g y - g x = Real.exp (x - 10) * (Real.exp (y - x) - 1) by
        simp only [g, mul_sub, mul_one, ← Real.exp_add]; congr 2; ring]
      nlinarith [he4.trans (Real.exp_le_exp.mpr (by linarith : 4 ≤ x - 10)),
        Real.add_one_le_exp (y - x)]
    have hgap_iter : ∀ n : ℕ, ∀ x y : ℝ, 14 ≤ x → x < y →
        (16 : ℝ) ^ n * (y - x) ≤ g^[n] y - g^[n] x := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        intro x y hx hxy; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ']
        have h1 := ih x y hx hxy
        have h2 := hgap (g^[n] x) (g^[n] y)
          (by linarith [hg_iter_ge n x hx, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
          (by linarith [show 0 < (16 : ℝ) ^ n * (y - x) by positivity])
        nlinarith
    intro t₁ ht₁ t₂ ht₂ hne ⟨M, hM⟩
    wlog hlt : t₁ < t₂ generalizing t₁ t₂ with H
    · exact H t₂ ht₂ t₁ ht₁ hne.symm (fun k ↦ by rw [norm_sub_rev]; exact hM k)
        (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
    obtain ⟨k, hk⟩ := (Filter.tendsto_atTop.mp ((tendsto_pow_atTop_atTop_of_one_lt
      (by norm_num : (1 : ℝ) < 16)).atTop_mul_const (sub_pos.mpr hlt)) (M + 1)).exists
    have h1 := hgap_iter k t₁ t₂ (le_of_lt ht₁) hlt
    have h2 : ‖α k t₁ - α k t₂‖ = g^[k] t₂ - g^[k] t₁ := by
      rw [norm_sub_rev]; simp only [α, ← Complex.ofReal_sub, Complex.norm_real]
      exact Real.norm_of_nonneg (by linarith [show 0 < (16 : ℝ) ^ k * (t₂ - t₁) by positivity])
    linarith [hM k]
  obtain ⟨γ, hray, _, _⟩ := exists_dynamicRay_of_uniformTract hsys (by norm_num : (1 : ℝ) < 2)
    hmaps (fun _ _ _ ↦ rfl) (fun _ ↦ ()) α hα_mem hα_step hα_esc hα_cont hα_grow hα_sep
  exact ⟨γ, hray⟩

/-- No right half-plane `rightHalfPlane r` is contained in any horizontal strip
`horizStrip y₀ Real.pi`. -/
theorem not_rightHalfPlane_subset_horizStrip (r y₀ : ℝ) :
    ¬ (rightHalfPlane r ⊆ horizStrip y₀ Real.pi) := by
  intro hsub
  have hstrip := hsub (show ((r + 1 : ℝ) : ℂ) + ((y₀ + Real.pi : ℝ) : ℂ) * Complex.I ∈
    rightHalfPlane r by simp [mem_rightHalfPlane_iff])
  simp [mem_horizStrip_iff, abs_of_pos Real.pi_pos] at hstrip

/-- **Sharpness counterexample**: without the horizontal-strip containment hypothesis, the
biholomorphic identity `F = id`, `G = id` on `T = rightHalfPlane r` violates the
Eremenko--Lyubich expansion inequality `((F z).re - r) / 4 ≤ ‖deriv F z‖` at `z = r + 8`. -/
theorem not_expansion_without_strip (r : ℝ) :
    let z : ℂ := ((r + 8 : ℝ) : ℂ)
    z ∈ rightHalfPlane r ∧ IsOpen (rightHalfPlane r) ∧
      DifferentiableOn ℂ (id : ℂ → ℂ) (rightHalfPlane r) ∧
      Set.MapsTo (id : ℂ → ℂ) (rightHalfPlane r) (rightHalfPlane r) ∧
      Set.LeftInvOn (id : ℂ → ℂ) (id : ℂ → ℂ) (rightHalfPlane r) ∧
      Set.RightInvOn (id : ℂ → ℂ) (id : ℂ → ℂ) (rightHalfPlane r) ∧
      ¬ (((id z).re - r) / 4 ≤ ‖deriv (id : ℂ → ℂ) z‖) := by
  intro z
  refine ⟨by simp [mem_rightHalfPlane_iff, z], isOpen_rightHalfPlane r,
    differentiable_id.differentiableOn, fun _ h ↦ h, fun _ _ ↦ rfl, fun _ _ ↦ rfl, ?_⟩
  simp only [id_eq, z, Complex.ofReal_re]; norm_num

end PaperLib.Dynamics
