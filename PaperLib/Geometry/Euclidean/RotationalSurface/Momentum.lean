module

public import PaperLib.Geometry.Euclidean.PlanarCurve
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Planar Generatrices and Geometric Linear Momentum

This module develops the differential geometry of planar generatrix curves
$\alpha : \mathbb{R} \to \mathbb{R}^2$ (`EuclideanSpace ℝ (Fin 2)`) via their
*geometric linear momentum* $\mathcal{K}_\alpha(t) = z'(t) / \|\alpha'(t)\|$ with respect to the
vertical axis $\{x = 0\}$. Signed planar curvature $\kappa_\alpha$ is reused directly from
`EuclideanGeometry.planarSignedCurvature` (`PaperLib.Geometry.Euclidean.PlanarCurve`), while
$\mathcal{K}_\alpha$ is formalized by `PaperLib.RotationalSurface.linearMomentum`.

## Main declarations

* `PaperLib.RotationalSurface.isRegularCurveOn`, `PaperLib.RotationalSurface.isUnitSpeedOn`,
  `PaperLib.RotationalSurface.planarGraphCurve`: regularity, unit-speed parametrization, and planar
  graph curves $x \mapsto (x, z(x))$.
* `PaperLib.RotationalSurface.planarSignedCurvature_graph`: signed curvature formula for
  twice-differentiable graph curves.
* `PaperLib.RotationalSurface.linearMomentum`,
  `PaperLib.RotationalSurface.abs_linearMomentum_le_one`,
  `PaperLib.RotationalSurface.linearMomentum_sq_add_coordZero_div_sq`,
  `PaperLib.RotationalSurface.abs_linearMomentum_eq_one_iff`,
  `PaperLib.RotationalSurface.linearMomentum_graph`: definition, fundamental bounds, and graph
  formula for geometric linear momentum.
* `PaperLib.RotationalSurface.linearMomentum_add_const`,
  `PaperLib.RotationalSurface.linearMomentum_reflX`,
  `PaperLib.RotationalSurface.linearMomentum_reflZ`,
  `PaperLib.RotationalSurface.linearMomentum_comp_neg`: translation, reflection, and
  orientation-reversal transformation laws.
* `PaperLib.RotationalSurface.hasDerivAt_linearMomentum`,
  `PaperLib.RotationalSurface.deriv_linearMomentum`,
  `PaperLib.RotationalSurface.linearMomentum_deriv_eq_planarSignedCurvature`: curvature–momentum
  derivative identities relating $\mathcal{K}_\alpha'$ to
  `EuclideanGeometry.planarSignedCurvature`.
* `PaperLib.RotationalSurface.quadratureHeight`, `PaperLib.RotationalSurface.arcLengthParam`,
  `PaperLib.RotationalSurface.hasDerivAt_quadratureHeight`,
  `PaperLib.RotationalSurface.linearMomentum_quadratureGraph`,
  `PaperLib.RotationalSurface.planarSignedCurvature_quadratureGraph`,
  `PaperLib.RotationalSurface.contDiffOn_quadratureHeight`,
  `PaperLib.RotationalSurface.exists_unitSpeed_of_linearMomentum`: quadrature graph and unit-speed
  arc-length reconstruction from prescribed momentum $\mathcal{K}$.
* `PaperLib.RotationalSurface.eq_add_const_of_linearMomentum_graph`,
  `PaperLib.RotationalSurface.exists_reparam_add_const_of_linearMomentum_eq`,
  `PaperLib.RotationalSurface.exists_shift_add_const_of_isUnitSpeedOn_linearMomentum_eq`,
  `PaperLib.RotationalSurface.exists_reparam_add_const_of_linearMomentum_eq_of_neg`,
  `PaperLib.RotationalSurface.exists_shift_add_const_of_isUnitSpeedOn_linearMomentum_eq_of_neg`:
  uniqueness modulo vertical translations and reparametrizations (or arc-length shifts).

## References

* K. Kenmotsu, *Surfaces of revolution with prescribed mean curvature*, Tohoku Math. J. **32**
  (1980), 147–153, doi:10.2748/tmj/1178229688.
* W.-y. Hsiang, *Generalized rotational hypersurfaces of constant mean curvature in the Euclidean
  spaces. I*, J. Differential Geom. **17** (1982), 337–356, doi:10.4310/jdg/1214436924.
* M. L. Leite, *Rotational hypersurfaces of space forms with constant scalar curvature*,
  Manuscripta Math. **67** (1990), 285–304, doi:10.1007/bf02568434.
* A. Pressley, *Elementary Differential Geometry*, 2nd ed., Springer, 2010,
  doi:10.1007/978-1-84882-891-9.
* T. F. Banchoff and S. Lovett, *Differential Geometry of Curves and Surfaces*, 2nd ed., CRC
  Press, 2016, doi:10.1201/b18913.
-/

public section

open EuclideanGeometry Filter MeasureTheory Set Topology WithLp
open scoped ContDiff RealInnerProductSpace

namespace PaperLib.RotationalSurface

noncomputable section

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-! ### Private Euclidean plane and 1D calculus helpers -/

private lemma fin2_norm_sq_eq (v : ℝ²) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_two, sq]

private lemma fin2_norm_eq_sqrt (v : ℝ²) : ‖v‖ = √(v 0 ^ 2 + v 1 ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg v), fin2_norm_sq_eq]

private lemma hasDerivAt_toLp_fin2 {f g : ℝ → ℝ} {f' g' t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ (toLp 2 ![f s, g s] : ℝ²)) (toLp 2 ![f', g']) t := by
  have hfun : (fun s ↦ (toLp 2 ![f s, g s] : ℝ²)) =
      fun s ↦ f s • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
        g s • EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
    ext s i; fin_cases i <;> simp [EuclideanSpace.basisFun_apply]
  have hval : (toLp 2 ![f', g'] : ℝ²) =
      f' • EuclideanSpace.basisFun (Fin 2) ℝ 0 + g' • EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
    ext i; fin_cases i <;> simp [EuclideanSpace.basisFun_apply]
  rw [hfun, hval]
  exact (hf.smul_const _).add (hg.smul_const _)

private lemma hasDerivAt_coord {α : ℝ → ℝ²} {t : ℝ} (hα : DifferentiableAt ℝ α t) (i : Fin 2) :
    HasDerivAt (fun s ↦ α s i) (deriv α t i) t :=
  (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt t hα.hasDerivAt

private def coordRefl (sx sy : ℝ) (hsx : sx ^ 2 = 1) (hsy : sy ^ 2 = 1) : ℝ² ≃ₗᵢ[ℝ] ℝ² where
  toFun v := toLp 2 ![sx * v 0, sy * v 1]
  invFun v := toLp 2 ![sx * v 0, sy * v 1]
  map_add' u v := by ext i; fin_cases i <;> simp [mul_add]
  map_smul' c v := by ext i; fin_cases i <;> simp [mul_left_comm]
  left_inv v := by
    ext i; fin_cases i <;> simp [← mul_assoc, ← sq, hsx, hsy]
  right_inv v := by
    ext i; fin_cases i <;> simp [← mul_assoc, ← sq, hsx, hsy]
  norm_map' v := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    simp [fin2_norm_sq_eq, mul_pow, hsx, hsy]

private lemma deriv_linearIsometryEquiv_comp (Q : ℝ² ≃ₗᵢ[ℝ] ℝ²) (α : ℝ → ℝ²) (t : ℝ) :
    deriv (fun s ↦ Q (α s)) t = Q (deriv α t) := by
  by_cases hdiff : DifferentiableAt ℝ α t
  · exact (Q.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hdiff.hasDerivAt).deriv
  · have hndiff : ¬DifferentiableAt ℝ (fun s ↦ Q (α s)) t := fun h ↦ hdiff <| by
      have heq : α = fun s ↦ Q.symm (Q (α s)) := funext fun s ↦ (Q.symm_apply_apply (α s)).symm
      rw [heq]
      exact Q.symm.toContinuousLinearMap.differentiableAt.comp t h
    rw [deriv_zero_of_not_differentiableAt hdiff, deriv_zero_of_not_differentiableAt hndiff,
      map_zero]

private lemma eq_add_const_of_deriv_eq_on_Ioo {f g : ℝ → ℝ} {a b : ℝ}
    (hf : DifferentiableOn ℝ f (Ioo a b)) (hg : DifferentiableOn ℝ g (Ioo a b))
    (hderiv : ∀ x ∈ Ioo a b, deriv f x = deriv g x) :
    ∃ c : ℝ, ∀ x ∈ Ioo a b, f x = g x + c := by
  rcases le_or_gt b a with hba | hab
  · exact ⟨0, fun x hx ↦ absurd (hx.1.trans hx.2) (not_lt_of_ge hba)⟩
  · have hx₀ : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
    refine ⟨f ((a + b) / 2) - g ((a + b) / 2), fun x hx ↦ ?_⟩
    have hconst : (f - g) x = (f - g) ((a + b) / 2) := by
      refine (convex_Ioo a b).is_const_of_fderivWithin_eq_zero (hf.sub hg) (fun y hy ↦ ?_) hx hx₀
      rw [fderivWithin_of_isOpen isOpen_Ioo hy]
      ext
      have hfy := (hf.differentiableAt (isOpen_Ioo.mem_nhds hy)).hasDerivAt
      have hgy := (hg.differentiableAt (isOpen_Ioo.mem_nhds hy)).hasDerivAt
      simp [(hfy.sub hgy).deriv, hderiv y hy]
    simp only [Pi.sub_apply] at hconst
    linarith

private lemma one_sub_sq_pos {y : ℝ} (hy : |y| < 1) : 0 < 1 - y ^ 2 := by
  have ⟨h1, h2⟩ := abs_lt.mp hy
  nlinarith

private lemma invFunOn_Ioo_spec {f : ℝ → ℝ} {a b : ℝ}
    (hf_diff : DifferentiableOn ℝ f (Ioo a b)) (hf_pos : ∀ x ∈ Ioo a b, 0 < deriv f x) :
    let J : Set ℝ := f '' Ioo a b
    let g : ℝ → ℝ := Function.invFunOn f (Ioo a b)
    IsOpen J ∧ Convex ℝ J ∧ StrictMonoOn f (Ioo a b) ∧
      (∀ y ∈ J, g y ∈ Ioo a b ∧ f (g y) = y) ∧
      (∀ x ∈ Ioo a b, g (f x) = x) ∧
      StrictMonoOn g J ∧ ContinuousOn g J ∧
      ∀ y ∈ J, HasDerivAt g (deriv f (g y))⁻¹ y := by
  classical
  intro J g
  have hf_cont : ContinuousOn f (Ioo a b) := hf_diff.continuousOn
  have hmono : StrictMonoOn f (Ioo a b) :=
    strictMonoOn_of_deriv_pos (convex_Ioo a b) hf_cont fun x hx ↦ by
      rw [interior_Ioo] at hx; exact hf_pos x hx
  have hJ_open : IsOpen J := by
    rw [isOpen_iff_mem_nhds]
    rintro y ⟨x, hx, rfl⟩
    have ha' : (a + x) / 2 ∈ Ioo a b := ⟨by linarith [hx.1], by linarith [hx.1, hx.2]⟩
    have hb' : (x + b) / 2 ∈ Ioo a b := ⟨by linarith [hx.1, hx.2], by linarith [hx.2]⟩
    have hsub : Icc ((a + x) / 2) ((x + b) / 2) ⊆ Ioo a b :=
      fun _ hz ↦ ordConnected_Ioo.out ha' hb' hz
    have him : f '' Ioo ((a + x) / 2) ((x + b) / 2) =
        Ioo (f ((a + x) / 2)) (f ((x + b) / 2)) :=
      (hf_cont.mono hsub).image_Ioo_of_strictMonoOn (by linarith [hx.1, hx.2]) (hmono.mono hsub)
    have hfx : f x ∈ Ioo (f ((a + x) / 2)) (f ((x + b) / 2)) := by
      rw [← him]
      exact ⟨x, ⟨by linarith [hx.1], by linarith [hx.2]⟩, rfl⟩
    refine Filter.mem_of_superset (isOpen_Ioo.mem_nhds hfx) ?_
    rw [← him]
    exact Set.image_mono (Ioo_subset_Icc_self.trans hsub)
  have hJ_conv : Convex ℝ J :=
    (isPreconnected_Ioo.image f hf_cont).ordConnected.convex
  have hg_right : ∀ y ∈ J, g y ∈ Ioo a b ∧ f (g y) = y := fun y hy ↦ by
    rcases hy with ⟨x, hx, rfl⟩
    exact ⟨Function.invFunOn_mem ⟨x, hx, rfl⟩, Function.invFunOn_eq ⟨x, hx, rfl⟩⟩
  have hg_left : ∀ x ∈ Ioo a b, g (f x) = x := fun x hx ↦
    hmono.injOn.leftInvOn_invFunOn hx
  have hg_mono : StrictMonoOn g J := fun y₁ hy₁ y₂ hy₂ hlt ↦ by
    by_contra hle
    rcases hg_right y₁ hy₁ with ⟨hx₁, heq₁⟩
    rcases hg_right y₂ hy₂ with ⟨hx₂, heq₂⟩
    have hle' : f (g y₂) ≤ f (g y₁) := hmono.monotoneOn hx₂ hx₁ (not_lt.mp hle)
    linarith
  have hg_im : g '' J = Ioo a b := by
    ext x
    refine ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ (hg_right y hy).1,
      fun hx ↦ ⟨f x, ⟨x, hx, rfl⟩, hg_left x hx⟩⟩
  have hg_cont : ContinuousOn g J := fun y hy ↦ by
    refine (hg_mono.continuousAt_of_image_mem_nhds (hJ_open.mem_nhds hy) ?_).continuousWithinAt
    rw [hg_im]
    exact isOpen_Ioo.mem_nhds (hg_right y hy).1
  have hg_deriv : ∀ y ∈ J, HasDerivAt g (deriv f (g y))⁻¹ y := fun y hy ↦ by
    rcases hg_right y hy with ⟨hx, _⟩
    have hf_at : HasDerivAt f (deriv f (g y)) (g y) :=
      (hf_diff.differentiableAt (isOpen_Ioo.mem_nhds hx)).hasDerivAt
    have hfg_ev : ∀ᶠ z in 𝓝 y, f (g z) = z := by
      filter_upwards [hJ_open.mem_nhds hy] with z hz
      exact (hg_right z hz).2
    exact hf_at.of_local_left_inverse (hg_cont.continuousAt (hJ_open.mem_nhds hy))
      (hf_pos (g y) hx).ne' hfg_ev
  exact ⟨hJ_open, hJ_conv, hmono, hg_right, hg_left, hg_mono, hg_cont, hg_deriv⟩

/-! ### Section 1: Regularity, Unit Speed, Graph Curves, and Signed Curvature -/

/-- A planar curve $\alpha : \mathbb{R} \to \mathbb{R}^2$ is *regular* on $s \subseteq \mathbb{R}$
if $\alpha'(t) \neq 0$ for every $t \in s$. -/
def isRegularCurveOn (α : ℝ → ℝ²) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, deriv α t ≠ 0

/-- Definitional unfolding of `PaperLib.RotationalSurface.isRegularCurveOn`. -/
lemma isRegularCurveOn_def (α : ℝ → ℝ²) (s : Set ℝ) :
    isRegularCurveOn α s = ∀ t ∈ s, deriv α t ≠ 0 := by rfl

/-- Logical characterization of `PaperLib.RotationalSurface.isRegularCurveOn`. -/
@[grind =]
lemma isRegularCurveOn_iff {α : ℝ → ℝ²} {s : Set ℝ} :
    isRegularCurveOn α s ↔ ∀ t ∈ s, deriv α t ≠ 0 := Iff.rfl

/-- Regularity on a set restricts to any subset. -/
theorem isRegularCurveOn.mono {α : ℝ → ℝ²} {s₁ s₂ : Set ℝ}
    (h : isRegularCurveOn α s₂) (hsub : s₁ ⊆ s₂) : isRegularCurveOn α s₁ :=
  fun t ht ↦ h t (hsub ht)

/-- A planar curve $\alpha : \mathbb{R} \to \mathbb{R}^2$ is *unit-speed* on
$s \subseteq \mathbb{R}$ if $\|\alpha'(t)\| = 1$ for every $t \in s$. -/
def isUnitSpeedOn (α : ℝ → ℝ²) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, ‖deriv α t‖ = 1

/-- Definitional unfolding of `PaperLib.RotationalSurface.isUnitSpeedOn`. -/
lemma isUnitSpeedOn_def (α : ℝ → ℝ²) (s : Set ℝ) :
    isUnitSpeedOn α s = ∀ t ∈ s, ‖deriv α t‖ = 1 := by rfl

/-- Logical characterization of `PaperLib.RotationalSurface.isUnitSpeedOn`. -/
@[grind =]
lemma isUnitSpeedOn_iff {α : ℝ → ℝ²} {s : Set ℝ} :
    isUnitSpeedOn α s ↔ ∀ t ∈ s, ‖deriv α t‖ = 1 := Iff.rfl

/-- Every unit-speed curve on $s$ is regular on $s$. -/
theorem isUnitSpeedOn.isRegularCurveOn {α : ℝ → ℝ²} {s : Set ℝ}
    (h : isUnitSpeedOn α s) : isRegularCurveOn α s := fun t ht ↦
  norm_ne_zero_iff.mp (by rw [h t ht]; exact one_ne_zero)

/-- Unit-speed parametrization on a set restricts to any subset. -/
theorem isUnitSpeedOn.mono {α : ℝ → ℝ²} {s₁ s₂ : Set ℝ}
    (h : isUnitSpeedOn α s₂) (hsub : s₁ ⊆ s₂) : isUnitSpeedOn α s₁ :=
  fun t ht ↦ h t (hsub ht)

/-- Orientation reversal preserves regularity on reflected parameter sets. -/
theorem isRegularCurveOn_comp_neg {α : ℝ → ℝ²} {s : Set ℝ}
    (h : isRegularCurveOn α ((fun t ↦ -t) '' s)) :
    isRegularCurveOn (fun t ↦ α (-t)) s := fun t ht ↦ by
  rw [deriv_comp_neg α t, neg_ne_zero]
  exact h (-t) ⟨t, ht, rfl⟩

/-- Orientation reversal preserves unit-speed parametrization on reflected parameter sets. -/
theorem isUnitSpeedOn_comp_neg {α : ℝ → ℝ²} {s : Set ℝ}
    (h : isUnitSpeedOn α ((fun t ↦ -t) '' s)) :
    isUnitSpeedOn (fun t ↦ α (-t)) s := fun t ht ↦ by
  rw [deriv_comp_neg α t, norm_neg]
  exact h (-t) ⟨t, ht, rfl⟩

/-- The planar graph curve $x \mapsto (x, z(x))$ of a height function
$z : \mathbb{R} \to \mathbb{R}$. -/
def planarGraphCurve (z : ℝ → ℝ) (x : ℝ) : ℝ² :=
  toLp 2 ![x, z x]

/-- Definitional unfolding of `PaperLib.RotationalSurface.planarGraphCurve`. -/
lemma planarGraphCurve_def (z : ℝ → ℝ) :
    planarGraphCurve z = fun x ↦ toLp 2 ![x, z x] := by rfl

/-- Evaluation of `PaperLib.RotationalSurface.planarGraphCurve` at coordinate `0`. -/
@[simp, grind =]
lemma planarGraphCurve_apply_zero (z : ℝ → ℝ) (x : ℝ) :
    planarGraphCurve z x 0 = x := by
  simp [planarGraphCurve]

/-- Evaluation of `PaperLib.RotationalSurface.planarGraphCurve` at coordinate `1`. -/
@[simp, grind =]
lemma planarGraphCurve_apply_one (z : ℝ → ℝ) (x : ℝ) :
    planarGraphCurve z x 1 = z x := by
  simp [planarGraphCurve]

/-- Derivative of `PaperLib.RotationalSurface.planarGraphCurve` at a point where `z` has a
derivative. -/
theorem hasDerivAt_planarGraphCurve {z : ℝ → ℝ} {z' x : ℝ} (hz : HasDerivAt z z' x) :
    HasDerivAt (planarGraphCurve z) (toLp 2 ![1, z']) x :=
  hasDerivAt_toLp_fin2 (hasDerivAt_id x) hz

/-- Explicit velocity vector `(1, z'(x))` of a planar graph curve where `z` is differentiable. -/
theorem deriv_planarGraphCurve {z : ℝ → ℝ} {x : ℝ} (hz : DifferentiableAt ℝ z x) :
    deriv (planarGraphCurve z) x = toLp 2 ![1, deriv z x] :=
  (hasDerivAt_planarGraphCurve hz.hasDerivAt).deriv

/-- Every graph curve $x \mapsto (x, z(x))$ with $z$ differentiable at every $x \in s$ is regular
on $s$. -/
theorem isRegularCurveOn_graph {z : ℝ → ℝ} {s : Set ℝ}
    (hz : ∀ x ∈ s, DifferentiableAt ℝ z x) :
    isRegularCurveOn (planarGraphCurve z) s := fun x hx h0 ↦ by
  have h0' := congrArg (fun v : ℝ² ↦ v 0) h0
  rw [deriv_planarGraphCurve (hz x hx)] at h0'
  norm_num at h0'

/-- By convention, `EuclideanGeometry.planarSignedCurvature` vanishes whenever $\alpha'(t) = 0$. -/
theorem planarSignedCurvature_of_deriv_eq_zero {α : ℝ → ℝ²} {t : ℝ} (h : deriv α t = 0) :
    planarSignedCurvature α t = 0 := by
  simp [planarSignedCurvature_def, h]

/-- Planar signed curvature is invariant under arbitrary constant translations $\alpha + v_0$. -/
@[simp]
theorem planarSignedCurvature_add_const (α : ℝ → ℝ²) (v₀ : ℝ²) (t : ℝ) :
    planarSignedCurvature (fun s ↦ α s + v₀) t = planarSignedCurvature α t := by
  have heq : (fun s ↦ α s + v₀) = fun s ↦ v₀ + planarRot 0 (α s) := by
    ext s; simp [add_comm]
  rw [heq, planarSignedCurvature_const_add_planarRot]

/-- Signed curvature of a graph curve $x \mapsto (x, z(x))$ twice differentiable at $x$:
$\kappa_\gamma(x) = z''(x) / (1 + z'(x)^2)^{3/2}$. -/
theorem planarSignedCurvature_graph {z : ℝ → ℝ} {x : ℝ}
    (hz_ev : ∀ᶠ u in 𝓝 x, DifferentiableAt ℝ z u) (hz' : DifferentiableAt ℝ (deriv z) x) :
    planarSignedCurvature (planarGraphCurve z) x =
      deriv (deriv z) x / (1 + deriv z x ^ 2) ^ ((3 : ℝ) / 2) := by
  have hd1 := deriv_planarGraphCurve hz_ev.self_of_nhds
  have hd_ev : deriv (planarGraphCurve z) =ᶠ[𝓝 x] fun u ↦ (toLp 2 ![1, deriv z u] : ℝ²) :=
    hz_ev.mono fun u hu ↦ deriv_planarGraphCurve hu
  have hd2 : deriv (deriv (planarGraphCurve z)) x = toLp 2 ![0, deriv (deriv z) x] := by
    rw [hd_ev.deriv_eq, (hasDerivAt_toLp_fin2 (hasDerivAt_const x 1) hz'.hasDerivAt).deriv]
  have hnorm : ‖toLp 2 ![1, deriv z x]‖ = √(1 + deriv z x ^ 2) := by
    rw [fin2_norm_eq_sqrt]; simp
  have hpow : √(1 + deriv z x ^ 2) ^ 3 = (1 + deriv z x ^ 2) ^ ((3 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  rw [planarSignedCurvature_def, hd1, hd2, planarCross_def, hnorm, hpow]
  simp

/-! ### Section 2: Geometric Linear Momentum and Fundamental Identities -/

/-- The *geometric linear momentum* $\mathcal{K}_\alpha(t) = z'(t) / \|\alpha'(t)\|$ of a planar
curve $\alpha(t) = (x(t), z(t))$ with respect to the vertical axis (equal to $0$ when
$\alpha'(t) = 0$). -/
def linearMomentum (α : ℝ → ℝ²) (t : ℝ) : ℝ :=
  deriv α t 1 / ‖deriv α t‖

/-- Definitional unfolding of `PaperLib.RotationalSurface.linearMomentum`. -/
lemma linearMomentum_def (α : ℝ → ℝ²) (t : ℝ) :
    linearMomentum α t = deriv α t 1 / ‖deriv α t‖ := by rfl

/-- The geometric linear momentum of a constant curve vanishes everywhere. -/
@[simp]
lemma linearMomentum_const (v : ℝ²) (t : ℝ) : linearMomentum (fun _ ↦ v) t = 0 := by
  simp [linearMomentum_def]

/-- By convention, `PaperLib.RotationalSurface.linearMomentum` vanishes whenever
$\alpha'(t) = 0$. -/
theorem linearMomentum_of_deriv_eq_zero {α : ℝ → ℝ²} {t : ℝ} (h : deriv α t = 0) :
    linearMomentum α t = 0 := by
  simp [linearMomentum_def, h]

/-- At a unit-speed parameter ($\|\alpha'(t)\| = 1$), geometric linear momentum equals $z'(t)$. -/
theorem linearMomentum_of_unitSpeed {α : ℝ → ℝ²} {t : ℝ} (h : ‖deriv α t‖ = 1) :
    linearMomentum α t = deriv α t 1 := by
  rw [linearMomentum_def, h, div_one]

/-- For every planar curve $\alpha$ and parameter $t$, $|\mathcal{K}_\alpha(t)| \le 1$. -/
theorem abs_linearMomentum_le_one (α : ℝ → ℝ²) (t : ℝ) : |linearMomentum α t| ≤ 1 := by
  by_cases h0 : deriv α t = 0
  · simp [linearMomentum_of_deriv_eq_zero h0]
  · have hn : 0 < ‖deriv α t‖ := norm_pos_iff.mpr h0
    have hle : |deriv α t 1| ≤ ‖deriv α t‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (deriv α t) 1
    rw [linearMomentum_def, abs_div, abs_of_pos hn, div_le_one hn]
    exact hle

/-- At any regular parameter ($\alpha'(t) \neq 0$),
$\mathcal{K}_\alpha(t)^2 + x'(t)^2 / \|\alpha'(t)\|^2 = 1$. -/
theorem linearMomentum_sq_add_coordZero_div_sq {α : ℝ → ℝ²} {t : ℝ} (hreg : deriv α t ≠ 0) :
    linearMomentum α t ^ 2 + deriv α t 0 ^ 2 / ‖deriv α t‖ ^ 2 = 1 := by
  have hn : ‖deriv α t‖ ≠ 0 := norm_ne_zero_iff.mpr hreg
  have hsq : ‖deriv α t‖ ^ 2 = deriv α t 0 ^ 2 + deriv α t 1 ^ 2 := fin2_norm_sq_eq (deriv α t)
  rw [linearMomentum_def, div_pow]
  field_simp [hn]
  linarith

/-- At any regular parameter ($\alpha'(t) \neq 0$), $|\mathcal{K}_\alpha(t)| = 1$ if and only if
$x'(t) = 0$. -/
theorem abs_linearMomentum_eq_one_iff {α : ℝ → ℝ²} {t : ℝ} (hreg : deriv α t ≠ 0) :
    |linearMomentum α t| = 1 ↔ deriv α t 0 = 0 := by
  have hn : ‖deriv α t‖ ≠ 0 := norm_ne_zero_iff.mpr hreg
  have hsq := linearMomentum_sq_add_coordZero_div_sq hreg
  rw [← sq_eq_sq₀ (abs_nonneg _) zero_le_one, one_pow, sq_abs]
  constructor
  · intro h1
    have hdiv : deriv α t 0 ^ 2 / ‖deriv α t‖ ^ 2 = 0 := by linarith
    exact sq_eq_zero_iff.mp ((div_eq_zero_iff.mp hdiv).resolve_right (pow_ne_zero 2 hn))
  · intro hx
    rw [hx, zero_pow two_ne_zero, zero_div, add_zero] at hsq
    exact hsq

/-- Geometric linear momentum of a differentiable graph curve $x \mapsto (x, z(x))$:
$\mathcal{K}_\gamma(x) = z'(x) / \sqrt{1 + z'(x)^2}$. -/
theorem linearMomentum_graph {z : ℝ → ℝ} {x : ℝ} (hz : DifferentiableAt ℝ z x) :
    linearMomentum (planarGraphCurve z) x = deriv z x / √(1 + deriv z x ^ 2) := by
  rw [linearMomentum_def, deriv_planarGraphCurve hz, fin2_norm_eq_sqrt]
  simp

/-- Geometric linear momentum is invariant under arbitrary constant translations $\alpha + v_0$. -/
@[simp]
theorem linearMomentum_add_const (α : ℝ → ℝ²) (v₀ : ℝ²) (t : ℝ) :
    linearMomentum (fun s ↦ α s + v₀) t = linearMomentum α t := by
  rw [linearMomentum_def, linearMomentum_def, deriv_add_const v₀]

/-- Geometric linear momentum is invariant under horizontal reflection
$(x, z) \mapsto (-x, z)$. -/
theorem linearMomentum_reflX (α : ℝ → ℝ²) (t : ℝ) :
    linearMomentum (fun s ↦ toLp 2 ![-(α s 0), α s 1]) t = linearMomentum α t := by
  let Q := coordRefl (-1) 1 (by norm_num) (by norm_num)
  have heq : (fun s ↦ (toLp 2 ![-(α s 0), α s 1] : ℝ²)) = fun s ↦ Q (α s) := by
    ext s i; fin_cases i <;> simp [Q, coordRefl]
  rw [heq, linearMomentum_def, linearMomentum_def, deriv_linearIsometryEquiv_comp Q α t,
    Q.norm_map]
  simp [Q, coordRefl]

/-- Geometric linear momentum negates under vertical reflection $(x, z) \mapsto (x, -z)$. -/
theorem linearMomentum_reflZ (α : ℝ → ℝ²) (t : ℝ) :
    linearMomentum (fun s ↦ toLp 2 ![α s 0, -(α s 1)]) t = -linearMomentum α t := by
  let Q := coordRefl 1 (-1) (by norm_num) (by norm_num)
  have heq : (fun s ↦ (toLp 2 ![α s 0, -(α s 1)] : ℝ²)) = fun s ↦ Q (α s) := by
    ext s i; fin_cases i <;> simp [Q, coordRefl]
  rw [heq, linearMomentum_def, linearMomentum_def, deriv_linearIsometryEquiv_comp Q α t,
    Q.norm_map]
  simp [Q, coordRefl, neg_div]

/-- Geometric linear momentum negates under orientation reversal $t \mapsto \alpha(-t)$ when
$\alpha$ is differentiable at $-t$. -/
theorem linearMomentum_comp_neg {α : ℝ → ℝ²} {t : ℝ} (hα : DifferentiableAt ℝ α (-t)) :
    linearMomentum (fun s ↦ α (-s)) t = -linearMomentum α (-t) := by
  have hd : deriv (fun s ↦ α (-s)) t = -deriv α (-t) := by
    simpa [Function.comp_def] using (hα.hasDerivAt.scomp t (hasDerivAt_neg t)).deriv
  rw [linearMomentum_def, linearMomentum_def, hd, PiLp.neg_apply, norm_neg, neg_div]

/-- **Curvature–momentum derivative identity** (`HasDerivAt` form): if $\alpha$ is $C^2$ at $t$
with $\alpha'(t) \neq 0$, then $\mathcal{K}_\alpha$ has derivative $\kappa_\alpha(t) x'(t)$ at
$t$, where $\kappa_\alpha$ is `EuclideanGeometry.planarSignedCurvature`. -/
theorem hasDerivAt_linearMomentum {α : ℝ → ℝ²} {t : ℝ}
    (hα : ContDiffAt ℝ 2 α t) (hreg : deriv α t ≠ 0) :
    HasDerivAt (linearMomentum α) (planarSignedCurvature α t * deriv α t 0) t := by
  have hT := hasDerivAt_planarUnitTangent hα hreg
  have hproj : HasDerivAt (fun s ↦ planarUnitTangent α s 1)
      (((‖deriv α t‖ * planarSignedCurvature α t) • planarUnitNormal α t) 1) t :=
    (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt.comp_hasDerivAt t hT
  have hfun : (fun s ↦ planarUnitTangent α s 1) = linearMomentum α := funext fun s ↦ by
    rw [planarUnitTangent_def, linearMomentum_def, PiLp.smul_apply, smul_eq_mul, div_eq_inv_mul]
  rw [hfun] at hproj
  refine hproj.congr_deriv ?_
  have hn : ‖deriv α t‖ ≠ 0 := norm_ne_zero_iff.mpr hreg
  rw [PiLp.smul_apply, smul_eq_mul, planarUnitNormal_def, rot90_apply_one, planarUnitTangent_def,
    PiLp.smul_apply, smul_eq_mul]
  field_simp [hn]

/-- **Curvature–momentum derivative identity**: if $\alpha$ is $C^2$ at $t$ with
$\alpha'(t) \neq 0$, then $\mathcal{K}_\alpha'(t) = \kappa_\alpha(t) x'(t)$. -/
theorem deriv_linearMomentum {α : ℝ → ℝ²} {t : ℝ}
    (hα : ContDiffAt ℝ 2 α t) (hreg : deriv α t ≠ 0) :
    deriv (linearMomentum α) t = planarSignedCurvature α t * deriv α t 0 :=
  (hasDerivAt_linearMomentum hα hreg).deriv

/-- If a $C^2$ regular curve satisfies $\mathcal{K}_\alpha(u) = \mathcal{K}(x(u))$ near $t$ with
$\mathcal{K}$ differentiable at $x(t)$ and $x'(t) \neq 0$, then
$\mathcal{K}'(x(t)) = \kappa_\alpha(t)$. -/
theorem linearMomentum_deriv_eq_planarSignedCurvature {α : ℝ → ℝ²} {K : ℝ → ℝ} {t : ℝ}
    (hα : ContDiffAt ℝ 2 α t) (hreg : deriv α t ≠ 0)
    (heq : linearMomentum α =ᶠ[𝓝 t] fun u ↦ K (α u 0))
    (hK : DifferentiableAt ℝ K (α t 0)) (hx' : deriv α t 0 ≠ 0) :
    deriv K (α t 0) = planarSignedCurvature α t := by
  have hx_has : HasDerivAt (fun u ↦ α u 0) (deriv α t 0) t :=
    hasDerivAt_coord (hα.differentiableAt (by norm_num)) 0
  have hcomp : HasDerivAt (fun u ↦ K (α u 0)) (deriv K (α t 0) * deriv α t 0) t :=
    hK.hasDerivAt.comp t hx_has
  have hmom := (hasDerivAt_linearMomentum hα hreg).congr_of_eventuallyEq heq.symm
  exact mul_right_cancel₀ hx' (hcomp.unique hmom)

/-! ### Section 3: Quadrature Reconstruction from Geometric Linear Momentum -/

/-- The quadrature height function
$z(x) = \int_{x_0}^x \frac{\mathcal{K}(u)}{\sqrt{1 - \mathcal{K}(u)^2}}\,du$. -/
def quadratureHeight (K : ℝ → ℝ) (x₀ x : ℝ) : ℝ :=
  ∫ u in x₀..x, K u / √(1 - K u ^ 2)

/-- Definitional unfolding of `PaperLib.RotationalSurface.quadratureHeight`. -/
lemma quadratureHeight_def (K : ℝ → ℝ) (x₀ x : ℝ) :
    quadratureHeight K x₀ x = ∫ u in x₀..x, K u / √(1 - K u ^ 2) := by rfl

/-- The quadrature height vanishes at its base point $x_0$. -/
@[simp]
lemma quadratureHeight_self (K : ℝ → ℝ) (x₀ : ℝ) : quadratureHeight K x₀ x₀ = 0 :=
  intervalIntegral.integral_same

private lemma continuousOn_quadratureIntegrand {K : ℝ → ℝ} {a b : ℝ}
    (hK_cont : ContinuousOn K (Ioo a b)) (hK_lt : ∀ u ∈ Ioo a b, |K u| < 1) :
    ContinuousOn (fun u ↦ K u / √(1 - K u ^ 2)) (Ioo a b) :=
  hK_cont.div ((continuousOn_const.sub (hK_cont.pow 2)).sqrt) fun u hu ↦
    (Real.sqrt_pos.mpr (one_sub_sq_pos (hK_lt u hu))).ne'

/-- Derivative of `PaperLib.RotationalSurface.quadratureHeight` on an open interval $(a, b)$ where
$\mathcal{K}$ is continuous and satisfies $|\mathcal{K}| < 1$. -/
theorem hasDerivAt_quadratureHeight {K : ℝ → ℝ} {a b x₀ x : ℝ}
    (hx₀ : x₀ ∈ Ioo a b) (hx : x ∈ Ioo a b)
    (hK_cont : ContinuousOn K (Ioo a b)) (hK_lt : ∀ u ∈ Ioo a b, |K u| < 1) :
    HasDerivAt (quadratureHeight K x₀) (K x / √(1 - K x ^ 2)) x := by
  have hcont := continuousOn_quadratureIntegrand hK_cont hK_lt
  have hint : IntervalIntegrable (fun u ↦ K u / √(1 - K u ^ 2)) volume x₀ x :=
    (hcont.mono (ordConnected_Ioo.uIcc_subset hx₀ hx)).intervalIntegrable
  have hmeas := ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo hcont (μ := volume) x hx
  exact intervalIntegral.integral_hasDerivAt_right hint hmeas
    (hcont.continuousAt (isOpen_Ioo.mem_nhds hx))

/-- The graph curve of `PaperLib.RotationalSurface.quadratureHeight` has geometric linear momentum
$\mathcal{K}(x)$ at every $x \in (a, b)$. -/
theorem linearMomentum_quadratureGraph {K : ℝ → ℝ} {a b x₀ x : ℝ}
    (hx₀ : x₀ ∈ Ioo a b) (hx : x ∈ Ioo a b)
    (hK_cont : ContinuousOn K (Ioo a b)) (hK_lt : ∀ u ∈ Ioo a b, |K u| < 1) :
    linearMomentum (planarGraphCurve (quadratureHeight K x₀)) x = K x := by
  have hd := hasDerivAt_quadratureHeight hx₀ hx hK_cont hK_lt
  have hpos : 0 < 1 - K x ^ 2 := one_sub_sq_pos (hK_lt x hx)
  set c : ℝ := √(1 - K x ^ 2)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr hpos
  have hc_sq : c ^ 2 = 1 - K x ^ 2 := Real.sq_sqrt hpos.le
  have hden : √(1 + (K x / c) ^ 2) = c⁻¹ := by
    refine (sq_eq_sq₀ (Real.sqrt_nonneg _) (inv_nonneg.mpr hc_pos.le)).mp ?_
    rw [Real.sq_sqrt (by positivity), inv_pow]
    field_simp [hc_pos.ne']
    linarith
  rw [linearMomentum_graph hd.differentiableAt, hd.deriv, hden]
  field_simp [hc_pos.ne']

/-- When $\mathcal{K}$ is differentiable at $x \in (a, b)$, the signed curvature of the
quadrature graph curve equals $\mathcal{K}'(x)$. -/
theorem planarSignedCurvature_quadratureGraph {K : ℝ → ℝ} {a b x₀ x : ℝ}
    (hx₀ : x₀ ∈ Ioo a b) (hx : x ∈ Ioo a b)
    (hK_cont : ContinuousOn K (Ioo a b)) (hK_lt : ∀ u ∈ Ioo a b, |K u| < 1)
    (hK_diff : DifferentiableAt ℝ K x) :
    planarSignedCurvature (planarGraphCurve (quadratureHeight K x₀)) x = deriv K x := by
  have hz_ev : ∀ᶠ u in 𝓝 x, DifferentiableAt ℝ (quadratureHeight K x₀) u := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with u hu
    exact (hasDerivAt_quadratureHeight hx₀ hu hK_cont hK_lt).differentiableAt
  have hdz_ev : deriv (quadratureHeight K x₀) =ᶠ[𝓝 x] fun u ↦ K u / √(1 - K u ^ 2) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with u hu
    exact (hasDerivAt_quadratureHeight hx₀ hu hK_cont hK_lt).deriv
  have hpos : 0 < 1 - K x ^ 2 := one_sub_sq_pos (hK_lt x hx)
  set c : ℝ := √(1 - K x ^ 2)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr hpos
  have hc_sq : c ^ 2 = 1 - K x ^ 2 := Real.sq_sqrt hpos.le
  have hg_has : HasDerivAt (fun u ↦ 1 - K u ^ 2) (-(2 * K x * deriv K x)) x := by
    convert (hasDerivAt_const x (1 : ℝ)).sub (hK_diff.hasDerivAt.pow 2) using 1
    ring
  have hsqrt_has : HasDerivAt (fun u ↦ √(1 - K u ^ 2))
      (-(2 * K x * deriv K x) / (2 * c)) x := hg_has.sqrt hpos.ne'
  have hquot_has : HasDerivAt (fun u ↦ K u / √(1 - K u ^ 2)) (deriv K x / c ^ 3) x := by
    refine (hK_diff.hasDerivAt.div hsqrt_has hc_pos.ne').congr_deriv ?_
    change (deriv K x * c - K x * (-(2 * K x * deriv K x) / (2 * c))) / c ^ 2 = deriv K x / c ^ 3
    rw [show (deriv K x * c - K x * (-(2 * K x * deriv K x) / (2 * c))) / c ^ 2 =
        deriv K x * (c ^ 2 + K x ^ 2) / c ^ 3 by field_simp [hc_pos.ne']; ring,
      show c ^ 2 + K x ^ 2 = 1 by linarith [hc_sq], mul_one]
  have hz'_has : HasDerivAt (deriv (quadratureHeight K x₀)) (deriv K x / c ^ 3) x :=
    hquot_has.congr_of_eventuallyEq hdz_ev
  have hdz_x : deriv (quadratureHeight K x₀) x = K x / c :=
    (hasDerivAt_quadratureHeight hx₀ hx hK_cont hK_lt).deriv
  have hden : (1 + (K x / c) ^ 2) ^ ((3 : ℝ) / 2) = (c ^ 3)⁻¹ := by
    have hid : 1 + (K x / c) ^ 2 = (c ^ 2)⁻¹ := by
      field_simp [hc_pos.ne']
      linarith
    rw [hid, ← Real.rpow_natCast c 2, ← Real.rpow_neg hc_pos.le,
      ← Real.rpow_mul hc_pos.le, ← Real.rpow_natCast c 3, ← Real.rpow_neg hc_pos.le]
    norm_num
  rw [planarSignedCurvature_graph hz_ev hz'_has.differentiableAt, hz'_has.deriv, hdz_x, hden]
  field_simp [hc_pos.ne']

/-- Higher regularity of `PaperLib.RotationalSurface.quadratureHeight`: if $\mathcal{K}$ is $C^n$ on
$(a, b)$ ($n \in \mathbb{N} \cup \{\infty\}$) with $|\mathcal{K}| < 1$, then `quadratureHeight K x₀`
is $C^{n+1}$ on $(a, b)$. -/
theorem contDiffOn_quadratureHeight {K : ℝ → ℝ} {a b x₀ : ℝ} {n : ℕ∞}
    (hx₀ : x₀ ∈ Ioo a b) (hK : ContDiffOn ℝ (n : WithTop ℕ∞) K (Ioo a b))
    (hK_lt : ∀ u ∈ Ioo a b, |K u| < 1) :
    ContDiffOn ℝ ((n : WithTop ℕ∞) + 1) (quadratureHeight K x₀) (Ioo a b) := by
  have hK_cont : ContinuousOn K (Ioo a b) := hK.continuousOn
  have hdiff : DifferentiableOn ℝ (quadratureHeight K x₀) (Ioo a b) := fun x hx ↦
    (hasDerivAt_quadratureHeight hx₀ hx hK_cont hK_lt).differentiableAt.differentiableWithinAt
  have h_eq : EqOn (deriv (quadratureHeight K x₀)) (fun u ↦ K u / √(1 - K u ^ 2)) (Ioo a b) :=
    fun x hx ↦ (hasDerivAt_quadratureHeight hx₀ hx hK_cont hK_lt).deriv
  have hsqrt : ContDiffOn ℝ (n : WithTop ℕ∞) (fun u ↦ √(1 - K u ^ 2)) (Ioo a b) :=
    (contDiffOn_const.sub (hK.pow 2)).sqrt fun u hu ↦ (one_sub_sq_pos (hK_lt u hu)).ne'
  have hcd_deriv : ContDiffOn ℝ (n : WithTop ℕ∞) (deriv (quadratureHeight K x₀)) (Ioo a b) :=
    (hK.div hsqrt fun u hu ↦ (Real.sqrt_pos.mpr (one_sub_sq_pos (hK_lt u hu))).ne').congr h_eq
  rw [contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
  exact ⟨hdiff, fun hω ↦ absurd hω (WithTop.coe_ne_top), hcd_deriv⟩

/-- The quadrature arc-length parameter function
$s(x) = \int_{x_0}^x (1 - \mathcal{K}(u)^2)^{-1/2}\,du$. -/
def arcLengthParam (K : ℝ → ℝ) (x₀ x : ℝ) : ℝ :=
  ∫ u in x₀..x, (√(1 - K u ^ 2))⁻¹

/-- Definitional unfolding of `PaperLib.RotationalSurface.arcLengthParam`. -/
lemma arcLengthParam_def (K : ℝ → ℝ) (x₀ x : ℝ) :
    arcLengthParam K x₀ x = ∫ u in x₀..x, (√(1 - K u ^ 2))⁻¹ := by rfl

/-- The quadrature arc-length parameter vanishes at its base point $x_0$. -/
@[simp]
lemma arcLengthParam_self (K : ℝ → ℝ) (x₀ : ℝ) : arcLengthParam K x₀ x₀ = 0 :=
  intervalIntegral.integral_same

private lemma continuousOn_arcLengthIntegrand {K : ℝ → ℝ} {a b : ℝ}
    (hK_cont : ContinuousOn K (Ioo a b)) (hK_lt : ∀ u ∈ Ioo a b, |K u| < 1) :
    ContinuousOn (fun u ↦ (√(1 - K u ^ 2))⁻¹) (Ioo a b) :=
  ((continuousOn_const.sub (hK_cont.pow 2)).sqrt).inv₀ fun u hu ↦
    (Real.sqrt_pos.mpr (one_sub_sq_pos (hK_lt u hu))).ne'

/-- Derivative of `PaperLib.RotationalSurface.arcLengthParam` on $(a, b)$ where $\mathcal{K}$ is
continuous and satisfies $|\mathcal{K}| < 1$. -/
theorem hasDerivAt_arcLengthParam {K : ℝ → ℝ} {a b x₀ x : ℝ}
    (hx₀ : x₀ ∈ Ioo a b) (hx : x ∈ Ioo a b)
    (hK_cont : ContinuousOn K (Ioo a b)) (hK_lt : ∀ u ∈ Ioo a b, |K u| < 1) :
    HasDerivAt (arcLengthParam K x₀) (√(1 - K x ^ 2))⁻¹ x := by
  have hcont := continuousOn_arcLengthIntegrand hK_cont hK_lt
  have hint : IntervalIntegrable (fun u ↦ (√(1 - K u ^ 2))⁻¹) volume x₀ x :=
    (hcont.mono (ordConnected_Ioo.uIcc_subset hx₀ hx)).intervalIntegrable
  have hmeas := ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo hcont (μ := volume) x hx
  exact intervalIntegral.integral_hasDerivAt_right hint hmeas
    (hcont.continuousAt (isOpen_Ioo.mem_nhds hx))

/-- `PaperLib.RotationalSurface.arcLengthParam` is strictly increasing on $(a, b)$ when
$\mathcal{K}$ is continuous with $|\mathcal{K}| < 1$. -/
theorem strictMonoOn_arcLengthParam {K : ℝ → ℝ} {a b x₀ : ℝ}
    (hx₀ : x₀ ∈ Ioo a b)
    (hK_cont : ContinuousOn K (Ioo a b)) (hK_lt : ∀ u ∈ Ioo a b, |K u| < 1) :
    StrictMonoOn (arcLengthParam K x₀) (Ioo a b) := by
  have hdiff : DifferentiableOn ℝ (arcLengthParam K x₀) (Ioo a b) := fun x hx ↦
    (hasDerivAt_arcLengthParam hx₀ hx hK_cont hK_lt).differentiableAt.differentiableWithinAt
  refine strictMonoOn_of_deriv_pos (convex_Ioo a b) hdiff.continuousOn fun x hx ↦ ?_
  rw [interior_Ioo] at hx
  rw [(hasDerivAt_arcLengthParam hx₀ hx hK_cont hK_lt).deriv]
  exact inv_pos.mpr (Real.sqrt_pos.mpr (one_sub_sq_pos (hK_lt x hx)))

/-- **Unit-speed quadrature reconstruction**: for continuous $\mathcal{K}$ on $(a, b)$ with
$|\mathcal{K}| < 1$ and $x_0 \in (a, b)$, the image $J = s((a, b))$ under `arcLengthParam K x₀` is
an open convex interval containing $0$ carrying a $C^1$ unit-speed curve
$\alpha(\tau) = (x(\tau), \zeta(\tau))$ inverting $s$, with
$x'(\tau) = \sqrt{1 - \mathcal{K}(x(\tau))^2} > 0$, $\zeta'(\tau) = \mathcal{K}(x(\tau))$,
$\mathcal{K}_\alpha(\tau) = \mathcal{K}(x(\tau))$, and
$\zeta(\tau) = \mathrm{quadratureHeight}\;K\;x_0\;(x(\tau))$. -/
theorem exists_unitSpeed_of_linearMomentum {K : ℝ → ℝ} {a b x₀ : ℝ}
    (hx₀ : x₀ ∈ Ioo a b)
    (hK_cont : ContinuousOn K (Ioo a b)) (hK_lt : ∀ u ∈ Ioo a b, |K u| < 1) :
    let J : Set ℝ := arcLengthParam K x₀ '' Ioo a b
    IsOpen J ∧ Convex ℝ J ∧ (0 : ℝ) ∈ J ∧
      ∃ α : ℝ → ℝ²,
        isUnitSpeedOn α J ∧
        ContDiffOn ℝ 1 α J ∧
        (∀ τ ∈ J, α τ 0 ∈ Ioo a b ∧ arcLengthParam K x₀ (α τ 0) = τ) ∧
        (∀ u ∈ Ioo a b, α (arcLengthParam K x₀ u) 0 = u) ∧
        (∀ τ ∈ J, HasDerivAt (fun r ↦ α r 0) (√(1 - K (α τ 0) ^ 2)) τ ∧
          0 < √(1 - K (α τ 0) ^ 2)) ∧
        (∀ τ ∈ J, HasDerivAt (fun r ↦ α r 1) (K (α τ 0)) τ) ∧
        (∀ τ ∈ J, linearMomentum α τ = K (α τ 0)) ∧
        (∀ τ ∈ J, α τ 1 = quadratureHeight K x₀ (α τ 0)) := by
  intro J
  have hs_diff : DifferentiableOn ℝ (arcLengthParam K x₀) (Ioo a b) := fun x hx ↦
    (hasDerivAt_arcLengthParam hx₀ hx hK_cont hK_lt).differentiableAt.differentiableWithinAt
  have hs_pos : ∀ x ∈ Ioo a b, 0 < deriv (arcLengthParam K x₀) x := fun x hx ↦ by
    rw [(hasDerivAt_arcLengthParam hx₀ hx hK_cont hK_lt).deriv]
    exact inv_pos.mpr (Real.sqrt_pos.mpr (one_sub_sq_pos (hK_lt x hx)))
  obtain ⟨hJ_open, hJ_conv, _, hx_right, hx_left, _, hx_cont, hx_deriv⟩ :=
    invFunOn_Ioo_spec hs_diff hs_pos
  set x : ℝ → ℝ := Function.invFunOn (arcLengthParam K x₀) (Ioo a b)
  set ζ : ℝ → ℝ := fun τ ↦ ∫ r in (0 : ℝ)..τ, K (x r)
  set α : ℝ → ℝ² := fun τ ↦ toLp 2 ![x τ, ζ τ]
  have h0_mem : (0 : ℝ) ∈ J := ⟨x₀, hx₀, arcLengthParam_self K x₀⟩
  have hKx_cont : ContinuousOn (fun r ↦ K (x r)) J :=
    hK_cont.comp hx_cont fun τ hτ ↦ (hx_right τ hτ).1
  have hx_has : ∀ τ ∈ J, HasDerivAt x (√(1 - K (x τ) ^ 2)) τ := fun τ hτ ↦ by
    have hd := hx_deriv τ hτ
    rw [(hasDerivAt_arcLengthParam hx₀ (hx_right τ hτ).1 hK_cont hK_lt).deriv, inv_inv] at hd
    exact hd
  have hζ_has : ∀ τ ∈ J, HasDerivAt ζ (K (x τ)) τ := fun τ hτ ↦ by
    have hint : IntervalIntegrable (fun r ↦ K (x r)) volume 0 τ :=
      (hKx_cont.mono (hJ_conv.ordConnected.uIcc_subset h0_mem hτ)).intervalIntegrable
    have hmeas := ContinuousOn.stronglyMeasurableAtFilter hJ_open hKx_cont (μ := volume) τ hτ
    exact intervalIntegral.integral_hasDerivAt_right hint hmeas
      (hKx_cont.continuousAt (hJ_open.mem_nhds hτ))
  have hα_has : ∀ τ ∈ J, HasDerivAt α (toLp 2 ![√(1 - K (x τ) ^ 2), K (x τ)]) τ := fun τ hτ ↦
    hasDerivAt_toLp_fin2 (hx_has τ hτ) (hζ_has τ hτ)
  have hunit : isUnitSpeedOn α J := fun τ hτ ↦ by
    have hpos := one_sub_sq_pos (hK_lt (x τ) (hx_right τ hτ).1)
    rw [(hα_has τ hτ).deriv, fin2_norm_eq_sqrt]
    simp [Real.sq_sqrt hpos.le]
  have hα_cd : ContDiffOn ℝ 1 α J := by
    rw [show (1 : WithTop ℕ∞) = (0 : ℕ∞) + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen hJ_open]
    refine ⟨fun τ hτ ↦ (hα_has τ hτ).differentiableAt.differentiableWithinAt,
      fun hω ↦ absurd hω (WithTop.coe_ne_top), ?_⟩
    have hderiv_eq : EqOn (deriv α) (fun τ ↦ toLp 2 ![√(1 - K (x τ) ^ 2), K (x τ)]) J :=
      fun τ hτ ↦ (hα_has τ hτ).deriv
    refine contDiffOn_zero.mpr (ContinuousOn.congr ?_ hderiv_eq)
    have hfun : (fun τ ↦ (toLp 2 ![√(1 - K (x τ) ^ 2), K (x τ)] : ℝ²)) =
        fun τ ↦ √(1 - K (x τ) ^ 2) • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
          K (x τ) • EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
      ext τ i; fin_cases i <;> simp [EuclideanSpace.basisFun_apply]
    rw [hfun]
    exact (((continuousOn_const.sub (hKx_cont.pow 2)).sqrt).smul continuousOn_const).add
      (hKx_cont.smul continuousOn_const)
  have hζ_eq : ∀ τ ∈ J, ζ τ = quadratureHeight K x₀ (x τ) := fun τ hτ ↦ by
    have hzx : ∀ r ∈ J, HasDerivAt (fun s ↦ quadratureHeight K x₀ (x s) - ζ s) 0 r :=
      fun r hr ↦ by
        have h1 := hasDerivAt_quadratureHeight hx₀ (hx_right r hr).1 hK_cont hK_lt
        have hsub := (h1.comp r (hx_has r hr)).sub (hζ_has r hr)
        have hc : √(1 - K (x r) ^ 2) ≠ 0 :=
          (Real.sqrt_pos.mpr (one_sub_sq_pos (hK_lt (x r) (hx_right r hr).1))).ne'
        refine hsub.congr_deriv ?_
        field_simp [hc]
        ring
    have hconst : (fun s ↦ quadratureHeight K x₀ (x s) - ζ s) τ =
        (fun s ↦ quadratureHeight K x₀ (x s) - ζ s) 0 := by
      refine hJ_conv.is_const_of_fderivWithin_eq_zero
        (fun r hr ↦ (hzx r hr).differentiableAt.differentiableWithinAt) (fun r hr ↦ ?_) hτ h0_mem
      rw [fderivWithin_of_isOpen hJ_open hr]
      ext
      simp [(hzx r hr).deriv]
    have hx0 : x 0 = x₀ := by simpa [arcLengthParam_self] using hx_left x₀ hx₀
    have hζ0 : ζ 0 = 0 := intervalIntegral.integral_same
    simp only [hx0, hζ0, quadratureHeight_self, sub_zero] at hconst
    linarith
  refine ⟨hJ_open, hJ_conv, h0_mem, α, hunit, hα_cd, ?_, ?_, ?_, ?_, ?_, hζ_eq⟩
  · intro τ hτ; exact hx_right τ hτ
  · intro u hu; exact hx_left u hu
  · intro τ hτ
    exact ⟨hx_has τ hτ, Real.sqrt_pos.mpr (one_sub_sq_pos (hK_lt (x τ) (hx_right τ hτ).1))⟩
  · intro τ hτ; exact hζ_has τ hτ
  · intro τ hτ
    rw [linearMomentum_of_unitSpeed (hunit τ hτ), (hα_has τ hτ).deriv]
    rfl

/-! ### Section 4: Uniqueness Modulo Vertical Translations -/

private lemma deriv_eq_of_linearMomentum_graph_eq {z₁ z₂ : ℝ → ℝ} {x : ℝ}
    (hz₁ : DifferentiableAt ℝ z₁ x) (hz₂ : DifferentiableAt ℝ z₂ x)
    (hmom : linearMomentum (planarGraphCurve z₁) x = linearMomentum (planarGraphCurve z₂) x) :
    deriv z₁ x = deriv z₂ x := by
  rw [linearMomentum_graph hz₁, linearMomentum_graph hz₂] at hmom
  have h1 : 0 < 1 + deriv z₁ x ^ 2 := by positivity
  have h2 : 0 < 1 + deriv z₂ x ^ 2 := by positivity
  have hsq : deriv z₁ x ^ 2 / (1 + deriv z₁ x ^ 2) = deriv z₂ x ^ 2 / (1 + deriv z₂ x ^ 2) := by
    have h := congrArg (· ^ 2) hmom
    simpa [div_pow, Real.sq_sqrt h1.le, Real.sq_sqrt h2.le] using h
  have hden : 1 + deriv z₁ x ^ 2 = 1 + deriv z₂ x ^ 2 := by
    field_simp [h1.ne', h2.ne'] at hsq
    nlinarith
  rw [congrArg Real.sqrt hden] at hmom
  exact (div_left_inj₀ (Real.sqrt_pos.mpr h2).ne').mp hmom

/-- **Graph uniqueness modulo vertical translations**: if $z_1, z_2$ are differentiable on $(a, b)$
and their graph curves have equal geometric linear momentum on $(a, b)$, then $z_2 = z_1 + z_0$
on $(a, b)$ for some constant $z_0 \in \mathbb{R}$. -/
theorem eq_add_const_of_linearMomentum_graph {z₁ z₂ : ℝ → ℝ} {a b : ℝ}
    (hz₁ : DifferentiableOn ℝ z₁ (Ioo a b)) (hz₂ : DifferentiableOn ℝ z₂ (Ioo a b))
    (hmom : ∀ x ∈ Ioo a b,
      linearMomentum (planarGraphCurve z₁) x = linearMomentum (planarGraphCurve z₂) x) :
    ∃ z₀ : ℝ, ∀ x ∈ Ioo a b, z₂ x = z₁ x + z₀ :=
  eq_add_const_of_deriv_eq_on_Ioo hz₂ hz₁ fun x hx ↦
    (deriv_eq_of_linearMomentum_graph_eq
      (hz₁.differentiableAt (isOpen_Ioo.mem_nhds hx))
      (hz₂.differentiableAt (isOpen_Ioo.mem_nhds hx))
      (hmom x hx)).symm

private lemma linearMomentum_graph_comp_inv {α : ℝ → ℝ²} {y : ℝ → ℝ} {s s' a b : ℝ}
    (hα : DifferentiableOn ℝ α (Ioo s s'))
    (hx_pos : ∀ t ∈ Ioo s s', 0 < deriv (fun t ↦ α t 0) t)
    (hy_mem : ∀ x ∈ Ioo a b, y x ∈ Ioo s s')
    (hy_deriv : ∀ x ∈ Ioo a b, HasDerivAt y (deriv (fun t ↦ α t 0) (y x))⁻¹ x)
    (x : ℝ) (hx : x ∈ Ioo a b) :
    linearMomentum (planarGraphCurve (fun u ↦ α (y u) 1)) x = linearMomentum α (y x) := by
  have hαy : DifferentiableAt ℝ α (y x) := hα.differentiableAt (isOpen_Ioo.mem_nhds (hy_mem x hx))
  have hx' : HasDerivAt (fun t ↦ α t 0) (deriv α (y x) 0) (y x) := hasDerivAt_coord hαy 0
  have hz' : HasDerivAt (fun t ↦ α t 1) (deriv α (y x) 1) (y x) := hasDerivAt_coord hαy 1
  have hy_d := hy_deriv x hx
  rw [hx'.deriv] at hy_d
  have hz_comp : HasDerivAt (fun u ↦ α (y u) 1)
      (deriv α (y x) 1 * (deriv α (y x) 0)⁻¹) x := hz'.comp x hy_d
  have hpos : 0 < deriv α (y x) 0 := by
    rw [← hx'.deriv]
    exact hx_pos (y x) (hy_mem x hx)
  have hn : ‖deriv α (y x)‖ ≠ 0 := fun h0 ↦ by
    have h0' := norm_eq_zero.mp h0
    rw [h0', PiLp.zero_apply] at hpos
    exact lt_irrefl 0 hpos
  have hden : √(1 + (deriv α (y x) 1 * (deriv α (y x) 0)⁻¹) ^ 2) =
      ‖deriv α (y x)‖ / deriv α (y x) 0 := by
    refine (sq_eq_sq₀ (Real.sqrt_nonneg _) (div_nonneg (norm_nonneg _) hpos.le)).mp ?_
    rw [Real.sq_sqrt (by positivity), div_pow, fin2_norm_sq_eq]
    field_simp [hpos.ne']
  rw [linearMomentum_graph hz_comp.differentiableAt, hz_comp.deriv, hden, linearMomentum_def]
  field_simp [hpos.ne', hn]

/-- **General uniqueness modulo vertical translations and reparametrization**: two differentiable
curves $\alpha_1, \alpha_2$ on open intervals $I_1, I_2$ with $x_i' > 0$, equal $x$-image $(a, b)$,
and shared momentum $\mathcal{K}_{\alpha_i}(t) = \mathcal{K}(x_i(t))$ differ by a strictly
increasing differentiable bijection $\varphi : I_1 \to I_2$ and a vertical translation $z_0$. -/
theorem exists_reparam_add_const_of_linearMomentum_eq
    {α₁ α₂ : ℝ → ℝ²} {K : ℝ → ℝ} {s₁ s₁' s₂ s₂' a b : ℝ}
    (hα₁ : DifferentiableOn ℝ α₁ (Ioo s₁ s₁'))
    (hα₂ : DifferentiableOn ℝ α₂ (Ioo s₂ s₂'))
    (hx₁_pos : ∀ t ∈ Ioo s₁ s₁', 0 < deriv (fun t ↦ α₁ t 0) t)
    (hx₂_pos : ∀ u ∈ Ioo s₂ s₂', 0 < deriv (fun u ↦ α₂ u 0) u)
    (him₁ : (fun t ↦ α₁ t 0) '' Ioo s₁ s₁' = Ioo a b)
    (him₂ : (fun u ↦ α₂ u 0) '' Ioo s₂ s₂' = Ioo a b)
    (hmom₁ : ∀ t ∈ Ioo s₁ s₁', linearMomentum α₁ t = K (α₁ t 0))
    (hmom₂ : ∀ u ∈ Ioo s₂ s₂', linearMomentum α₂ u = K (α₂ u 0)) :
    ∃ z₀ : ℝ, ∃ φ ψ : ℝ → ℝ,
      BijOn φ (Ioo s₁ s₁') (Ioo s₂ s₂') ∧
      BijOn ψ (Ioo s₂ s₂') (Ioo s₁ s₁') ∧
      (∀ t ∈ Ioo s₁ s₁', ψ (φ t) = t) ∧
      (∀ u ∈ Ioo s₂ s₂', φ (ψ u) = u) ∧
      StrictMonoOn φ (Ioo s₁ s₁') ∧
      DifferentiableOn ℝ φ (Ioo s₁ s₁') ∧
      DifferentiableOn ℝ ψ (Ioo s₂ s₂') ∧
      (∀ t ∈ Ioo s₁ s₁', 0 < deriv φ t) ∧
      (∀ t ∈ Ioo s₁ s₁', α₂ (φ t) 0 = α₁ t 0 ∧ α₂ (φ t) 1 = α₁ t 1 + z₀) := by
  have hx₁_diff : DifferentiableOn ℝ (fun t ↦ α₁ t 0) (Ioo s₁ s₁') := fun t ht ↦
    (hasDerivAt_coord (hα₁.differentiableAt (isOpen_Ioo.mem_nhds ht)) 0)
      |>.differentiableAt.differentiableWithinAt
  have hx₂_diff : DifferentiableOn ℝ (fun u ↦ α₂ u 0) (Ioo s₂ s₂') := fun u hu ↦
    (hasDerivAt_coord (hα₂.differentiableAt (isOpen_Ioo.mem_nhds hu)) 0)
      |>.differentiableAt.differentiableWithinAt
  obtain ⟨_, _, _, hy₁_right, hy₁_left, hy₁_mono, _, hy₁_deriv⟩ :=
    invFunOn_Ioo_spec hx₁_diff hx₁_pos
  obtain ⟨_, _, _, hy₂_right, hy₂_left, hy₂_mono, _, hy₂_deriv⟩ :=
    invFunOn_Ioo_spec hx₂_diff hx₂_pos
  rw [him₁] at hy₁_right hy₁_mono hy₁_deriv
  rw [him₂] at hy₂_right hy₂_mono hy₂_deriv
  set y₁ : ℝ → ℝ := Function.invFunOn (fun t ↦ α₁ t 0) (Ioo s₁ s₁')
  set y₂ : ℝ → ℝ := Function.invFunOn (fun u ↦ α₂ u 0) (Ioo s₂ s₂')
  set φ : ℝ → ℝ := fun t ↦ y₂ (α₁ t 0)
  set ψ : ℝ → ℝ := fun u ↦ y₁ (α₂ u 0)
  have hx₁_mem : ∀ t ∈ Ioo s₁ s₁', α₁ t 0 ∈ Ioo a b := fun t ht ↦ him₁ ▸ ⟨t, ht, rfl⟩
  have hx₂_mem : ∀ u ∈ Ioo s₂ s₂', α₂ u 0 ∈ Ioo a b := fun u hu ↦ him₂ ▸ ⟨u, hu, rfl⟩
  have hz₁_diff : DifferentiableOn ℝ (fun x ↦ α₁ (y₁ x) 1) (Ioo a b) := fun x hx ↦ by
    have hαy := hα₁.differentiableAt (isOpen_Ioo.mem_nhds (hy₁_right x hx).1)
    exact ((hasDerivAt_coord hαy 1).comp x (hy₁_deriv x hx)).differentiableAt.differentiableWithinAt
  have hz₂_diff : DifferentiableOn ℝ (fun x ↦ α₂ (y₂ x) 1) (Ioo a b) := fun x hx ↦ by
    have hαy := hα₂.differentiableAt (isOpen_Ioo.mem_nhds (hy₂_right x hx).1)
    exact ((hasDerivAt_coord hαy 1).comp x (hy₂_deriv x hx)).differentiableAt.differentiableWithinAt
  have hmom_eq : ∀ x ∈ Ioo a b,
      linearMomentum (planarGraphCurve (fun u ↦ α₁ (y₁ u) 1)) x =
        linearMomentum (planarGraphCurve (fun u ↦ α₂ (y₂ u) 1)) x := fun x hx ↦ by
    rw [linearMomentum_graph_comp_inv hα₁ hx₁_pos (fun u hu ↦ (hy₁_right u hu).1) hy₁_deriv x hx,
      linearMomentum_graph_comp_inv hα₂ hx₂_pos (fun u hu ↦ (hy₂_right u hu).1) hy₂_deriv x hx,
      hmom₁ (y₁ x) (hy₁_right x hx).1, hmom₂ (y₂ x) (hy₂_right x hx).1,
      (hy₁_right x hx).2, (hy₂_right x hx).2]
  obtain ⟨z₀, hz₀⟩ := eq_add_const_of_linearMomentum_graph hz₁_diff hz₂_diff hmom_eq
  have hψφ : ∀ t ∈ Ioo s₁ s₁', ψ (φ t) = t := fun t ht ↦ by
    dsimp [ψ, φ]
    rw [(hy₂_right (α₁ t 0) (hx₁_mem t ht)).2, hy₁_left t ht]
  have hφψ : ∀ u ∈ Ioo s₂ s₂', φ (ψ u) = u := fun u hu ↦ by
    dsimp [ψ, φ]
    rw [(hy₁_right (α₂ u 0) (hx₂_mem u hu)).2, hy₂_left u hu]
  have hφ_maps : MapsTo φ (Ioo s₁ s₁') (Ioo s₂ s₂') := fun t ht ↦
    (hy₂_right (α₁ t 0) (hx₁_mem t ht)).1
  have hψ_maps : MapsTo ψ (Ioo s₂ s₂') (Ioo s₁ s₁') := fun u hu ↦
    (hy₁_right (α₂ u 0) (hx₂_mem u hu)).1
  have hφ_bij : BijOn φ (Ioo s₁ s₁') (Ioo s₂ s₂') :=
    ⟨hφ_maps, fun t₁ ht₁ t₂ ht₂ heq ↦ by rw [← hψφ t₁ ht₁, ← hψφ t₂ ht₂, heq],
      fun u hu ↦ ⟨ψ u, hψ_maps hu, hφψ u hu⟩⟩
  have hψ_bij : BijOn ψ (Ioo s₂ s₂') (Ioo s₁ s₁') :=
    ⟨hψ_maps, fun u₁ hu₁ u₂ hu₂ heq ↦ by rw [← hφψ u₁ hu₁, ← hφψ u₂ hu₂, heq],
      fun t ht ↦ ⟨φ t, hφ_maps ht, hψφ t ht⟩⟩
  have hφ_has : ∀ t ∈ Ioo s₁ s₁',
      HasDerivAt φ ((deriv (fun u ↦ α₂ u 0) (φ t))⁻¹ * deriv (fun t ↦ α₁ t 0) t) t :=
    fun t ht ↦ by
      have h1 := hasDerivAt_coord (hα₁.differentiableAt (isOpen_Ioo.mem_nhds ht)) 0
      exact (((hy₂_deriv (α₁ t 0) (hx₁_mem t ht)).comp t h1).congr_deriv
        (by rw [h1.deriv])).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hψ_has : ∀ u ∈ Ioo s₂ s₂',
      HasDerivAt ψ ((deriv (fun t ↦ α₁ t 0) (ψ u))⁻¹ * deriv (fun u ↦ α₂ u 0) u) u :=
    fun u hu ↦ by
      have h2 := hasDerivAt_coord (hα₂.differentiableAt (isOpen_Ioo.mem_nhds hu)) 0
      exact (((hy₁_deriv (α₂ u 0) (hx₂_mem u hu)).comp u h2).congr_deriv
        (by rw [h2.deriv])).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  refine ⟨z₀, φ, ψ, hφ_bij, hψ_bij, hψφ, hφψ, ?_, ?_, ?_, ?_, ?_⟩
  · intro t₁ ht₁ t₂ ht₂ hlt
    exact hy₂_mono (hx₁_mem t₁ ht₁) (hx₁_mem t₂ ht₂)
      ((strictMonoOn_of_deriv_pos (convex_Ioo s₁ s₁') hx₁_diff.continuousOn fun t ht ↦ by
        rw [interior_Ioo] at ht; exact hx₁_pos t ht) ht₁ ht₂ hlt)
  · exact fun t ht ↦ (hφ_has t ht).differentiableAt.differentiableWithinAt
  · exact fun u hu ↦ (hψ_has u hu).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [(hφ_has t ht).deriv]
    exact mul_pos (inv_pos.mpr (hx₂_pos (φ t) (hφ_maps ht))) (hx₁_pos t ht)
  · intro t ht
    refine ⟨(hy₂_right (α₁ t 0) (hx₁_mem t ht)).2, ?_⟩
    simpa [φ, hy₁_left t ht] using hz₀ (α₁ t 0) (hx₁_mem t ht)

/-- **Unit-speed uniqueness modulo vertical translations and arc-length shift**: if both curves in
`exists_reparam_add_const_of_linearMomentum_eq` are unit-speed on $I_1$ and $I_2$, then the
reparametrization $\varphi$ is a constant arc-length translation $t \mapsto t + s_0$. -/
theorem exists_shift_add_const_of_isUnitSpeedOn_linearMomentum_eq
    {α₁ α₂ : ℝ → ℝ²} {K : ℝ → ℝ} {s₁ s₁' s₂ s₂' a b : ℝ}
    (hα₁ : DifferentiableOn ℝ α₁ (Ioo s₁ s₁'))
    (hα₂ : DifferentiableOn ℝ α₂ (Ioo s₂ s₂'))
    (hunit₁ : isUnitSpeedOn α₁ (Ioo s₁ s₁'))
    (hunit₂ : isUnitSpeedOn α₂ (Ioo s₂ s₂'))
    (hx₁_pos : ∀ t ∈ Ioo s₁ s₁', 0 < deriv (fun t ↦ α₁ t 0) t)
    (hx₂_pos : ∀ u ∈ Ioo s₂ s₂', 0 < deriv (fun u ↦ α₂ u 0) u)
    (him₁ : (fun t ↦ α₁ t 0) '' Ioo s₁ s₁' = Ioo a b)
    (him₂ : (fun u ↦ α₂ u 0) '' Ioo s₂ s₂' = Ioo a b)
    (hmom₁ : ∀ t ∈ Ioo s₁ s₁', linearMomentum α₁ t = K (α₁ t 0))
    (hmom₂ : ∀ u ∈ Ioo s₂ s₂', linearMomentum α₂ u = K (α₂ u 0)) :
    ∃ z₀ s₀ : ℝ,
      (∀ t, t ∈ Ioo s₁ s₁' ↔ t + s₀ ∈ Ioo s₂ s₂') ∧
      ∀ t ∈ Ioo s₁ s₁', α₂ (t + s₀) 0 = α₁ t 0 ∧ α₂ (t + s₀) 1 = α₁ t 1 + z₀ := by
  rcases exists_reparam_add_const_of_linearMomentum_eq
      hα₁ hα₂ hx₁_pos hx₂_pos him₁ him₂ hmom₁ hmom₂ with
    ⟨z₀, φ, ψ, hφ_bij, hψ_bij, _, hφψ, _, hφ_diff, _, _, hα_eq⟩
  have hx_eq_deriv : ∀ t ∈ Ioo s₁ s₁',
      deriv (fun r ↦ α₂ r 0) (φ t) = deriv (fun r ↦ α₁ r 0) t := fun t ht ↦ by
    have hu := hφ_bij.mapsTo ht
    have hd1 : deriv (fun r ↦ α₁ r 0) t = deriv α₁ t 0 :=
      (hasDerivAt_coord (hα₁.differentiableAt (isOpen_Ioo.mem_nhds ht)) 0).deriv
    have hd2 : deriv (fun r ↦ α₂ r 0) (φ t) = deriv α₂ (φ t) 0 :=
      (hasDerivAt_coord (hα₂.differentiableAt (isOpen_Ioo.mem_nhds hu)) 0).deriv
    have hsq1 := linearMomentum_sq_add_coordZero_div_sq (hunit₁.isRegularCurveOn t ht)
    have hsq2 := linearMomentum_sq_add_coordZero_div_sq (hunit₂.isRegularCurveOn (φ t) hu)
    rw [hunit₁ t ht, one_pow, div_one, hmom₁ t ht] at hsq1
    rw [hunit₂ (φ t) hu, one_pow, div_one, hmom₂ (φ t) hu, (hα_eq t ht).1] at hsq2
    have hp1 := hx₁_pos t ht
    have hp2 := hx₂_pos (φ t) hu
    rw [hd1] at hp1
    rw [hd2] at hp2
    rw [hd1, hd2]
    nlinarith
  have hφ_deriv_one : ∀ t ∈ Ioo s₁ s₁', deriv φ t = 1 := fun t ht ↦ by
    have hφ_at := (hφ_diff.differentiableAt (isOpen_Ioo.mem_nhds ht)).hasDerivAt
    have hα₂_at : HasDerivAt (fun r ↦ α₂ r 0) (deriv (fun r ↦ α₂ r 0) (φ t)) (φ t) :=
      (hα₂.differentiableAt (isOpen_Ioo.mem_nhds (hφ_bij.mapsTo ht)) |> (hasDerivAt_coord · 0))
        |>.differentiableAt.hasDerivAt
    have hα₁_at := hasDerivAt_coord (hα₁.differentiableAt (isOpen_Ioo.mem_nhds ht)) 0
    have hcomp : HasDerivAt (fun r ↦ α₂ (φ r) 0)
        (deriv (fun r ↦ α₂ r 0) (φ t) * deriv φ t) t := hα₂_at.comp t hφ_at
    have hsame : (fun r ↦ α₂ (φ r) 0) =ᶠ[𝓝 t] fun r ↦ α₁ r 0 := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
      exact (hα_eq r hr).1
    have huniq := (hcomp.congr_of_eventuallyEq hsame.symm).unique hα₁_at
    rw [hx_eq_deriv t ht, hα₁_at.deriv] at huniq
    have hpos0 : deriv α₁ t 0 ≠ 0 := by rw [← hα₁_at.deriv]; exact (hx₁_pos t ht).ne'
    exact mul_left_cancel₀ hpos0 (huniq.trans (mul_one _).symm)
  obtain ⟨s₀, hs₀⟩ := eq_add_const_of_deriv_eq_on_Ioo hφ_diff differentiableOn_id
    fun t ht ↦ by simpa using hφ_deriv_one t ht
  simp only [id_eq] at hs₀
  refine ⟨z₀, s₀, fun t ↦ ⟨fun ht ↦ ?_, fun ht ↦ ?_⟩, fun t ht ↦ ?_⟩
  · rw [← hs₀ t ht]
    exact hφ_bij.mapsTo ht
  · have hmem : ψ (t + s₀) ∈ Ioo s₁ s₁' := hψ_bij.mapsTo ht
    have heq : ψ (t + s₀) + s₀ = t + s₀ := by
      rw [← hs₀ _ hmem]
      exact hφψ (t + s₀) ht
    have hteq : ψ (t + s₀) = t := by linarith
    rwa [← hteq]
  · rw [← hs₀ t ht]
    exact hα_eq t ht

private lemma reversedCurve_neg_setup {α : ℝ → ℝ²} {K : ℝ → ℝ} {s s' a b : ℝ}
    (hα : DifferentiableOn ℝ α (Ioo s s'))
    (hx_neg : ∀ t ∈ Ioo s s', deriv (fun t ↦ α t 0) t < 0)
    (him : (fun t ↦ α t 0) '' Ioo s s' = Ioo a b)
    (hmom : ∀ t ∈ Ioo s s', linearMomentum α t = K (α t 0)) :
    let β : ℝ → ℝ² := fun r ↦ α (-r)
    DifferentiableOn ℝ β (Ioo (-s') (-s)) ∧
      (∀ r ∈ Ioo (-s') (-s), 0 < deriv (fun r ↦ β r 0) r) ∧
      ((fun r ↦ β r 0) '' Ioo (-s') (-s) = Ioo a b) ∧
      ∀ r ∈ Ioo (-s') (-s), linearMomentum β r = (-K) (β r 0) := by
  intro β
  have hmem : ∀ r ∈ Ioo (-s') (-s), -r ∈ Ioo s s' := fun r hr ↦
    ⟨by linarith [hr.2], by linarith [hr.1]⟩
  refine ⟨fun r hr ↦ ((hα.differentiableAt (isOpen_Ioo.mem_nhds (hmem r hr))).comp r
      differentiable_neg.differentiableAt).differentiableWithinAt,
    fun r hr ↦ ?_, ?_, fun r hr ↦ ?_⟩
  · rw [deriv_comp_neg (fun t ↦ α t 0) r]
    linarith [hx_neg (-r) (hmem r hr)]
  · rw [← him]
    ext x
    refine ⟨fun ⟨r, hr, hx⟩ ↦ ⟨-r, hmem r hr, hx⟩,
      fun ⟨t, ht, hx⟩ ↦ ⟨-t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, by simpa [β] using hx⟩⟩
  · rw [linearMomentum_comp_neg (hα.differentiableAt (isOpen_Ioo.mem_nhds (hmem r hr))),
      hmom (-r) (hmem r hr)]
    rfl

/-- Negative horizontal speed variant of
`exists_reparam_add_const_of_linearMomentum_eq` when $x_1'(t) < 0$ on $I_1$ and $x_2'(u) < 0$ on
$I_2$. -/
theorem exists_reparam_add_const_of_linearMomentum_eq_of_neg
    {α₁ α₂ : ℝ → ℝ²} {K : ℝ → ℝ} {s₁ s₁' s₂ s₂' a b : ℝ}
    (hα₁ : DifferentiableOn ℝ α₁ (Ioo s₁ s₁'))
    (hα₂ : DifferentiableOn ℝ α₂ (Ioo s₂ s₂'))
    (hx₁_neg : ∀ t ∈ Ioo s₁ s₁', deriv (fun t ↦ α₁ t 0) t < 0)
    (hx₂_neg : ∀ u ∈ Ioo s₂ s₂', deriv (fun u ↦ α₂ u 0) u < 0)
    (him₁ : (fun t ↦ α₁ t 0) '' Ioo s₁ s₁' = Ioo a b)
    (him₂ : (fun u ↦ α₂ u 0) '' Ioo s₂ s₂' = Ioo a b)
    (hmom₁ : ∀ t ∈ Ioo s₁ s₁', linearMomentum α₁ t = K (α₁ t 0))
    (hmom₂ : ∀ u ∈ Ioo s₂ s₂', linearMomentum α₂ u = K (α₂ u 0)) :
    ∃ z₀ : ℝ, ∃ φ ψ : ℝ → ℝ,
      BijOn φ (Ioo s₁ s₁') (Ioo s₂ s₂') ∧
      BijOn ψ (Ioo s₂ s₂') (Ioo s₁ s₁') ∧
      (∀ t ∈ Ioo s₁ s₁', ψ (φ t) = t) ∧
      (∀ u ∈ Ioo s₂ s₂', φ (ψ u) = u) ∧
      StrictMonoOn φ (Ioo s₁ s₁') ∧
      DifferentiableOn ℝ φ (Ioo s₁ s₁') ∧
      DifferentiableOn ℝ ψ (Ioo s₂ s₂') ∧
      (∀ t ∈ Ioo s₁ s₁', 0 < deriv φ t) ∧
      (∀ t ∈ Ioo s₁ s₁', α₂ (φ t) 0 = α₁ t 0 ∧ α₂ (φ t) 1 = α₁ t 1 + z₀) := by
  obtain ⟨hβ₁, hbx₁, hbim₁, hbmom₁⟩ := reversedCurve_neg_setup hα₁ hx₁_neg him₁ hmom₁
  obtain ⟨hβ₂, hbx₂, hbim₂, hbmom₂⟩ := reversedCurve_neg_setup hα₂ hx₂_neg him₂ hmom₂
  obtain ⟨z₀, φb, ψb, hφb_bij, hψb_bij, hψbφb, hφbψb, hφb_mono, hφb_diff, hψb_diff,
      hφb_pos, hβ_eq⟩ :=
    exists_reparam_add_const_of_linearMomentum_eq
      hβ₁ hβ₂ hbx₁ hbx₂ hbim₁ hbim₂ hbmom₁ hbmom₂
  set φ : ℝ → ℝ := fun t ↦ -φb (-t)
  set ψ : ℝ → ℝ := fun u ↦ -ψb (-u)
  have hneg1 : ∀ t ∈ Ioo s₁ s₁', -t ∈ Ioo (-s₁') (-s₁) := fun t ht ↦
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hneg2 : ∀ u ∈ Ioo s₂ s₂', -u ∈ Ioo (-s₂') (-s₂) := fun u hu ↦
    ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hφ_maps : MapsTo φ (Ioo s₁ s₁') (Ioo s₂ s₂') := fun t ht ↦ by
    have hmem := hφb_bij.mapsTo (hneg1 t ht)
    exact ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
  have hψ_maps : MapsTo ψ (Ioo s₂ s₂') (Ioo s₁ s₁') := fun u hu ↦ by
    have hmem := hψb_bij.mapsTo (hneg2 u hu)
    exact ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
  have hψφ : ∀ t ∈ Ioo s₁ s₁', ψ (φ t) = t := fun t ht ↦ by
    dsimp [φ, ψ]; rw [neg_neg, hψbφb (-t) (hneg1 t ht), neg_neg]
  have hφψ : ∀ u ∈ Ioo s₂ s₂', φ (ψ u) = u := fun u hu ↦ by
    dsimp [φ, ψ]; rw [neg_neg, hφbψb (-u) (hneg2 u hu), neg_neg]
  refine ⟨z₀, φ, ψ,
    ⟨hφ_maps, fun t₁ ht₁ t₂ ht₂ heq ↦ by rw [← hψφ t₁ ht₁, ← hψφ t₂ ht₂, heq],
      fun u hu ↦ ⟨ψ u, hψ_maps hu, hφψ u hu⟩⟩,
    ⟨hψ_maps, fun u₁ hu₁ u₂ hu₂ heq ↦ by rw [← hφψ u₁ hu₁, ← hφψ u₂ hu₂, heq],
      fun t ht ↦ ⟨φ t, hφ_maps ht, hψφ t ht⟩⟩,
    hψφ, hφψ,
    fun t₁ ht₁ t₂ ht₂ hlt ↦ neg_lt_neg (hφb_mono (hneg1 t₂ ht₂) (hneg1 t₁ ht₁) (neg_lt_neg hlt)),
    fun t ht ↦ ((hφb_diff.differentiableAt (isOpen_Ioo.mem_nhds (hneg1 t ht))).comp t
      differentiable_neg.differentiableAt).neg.differentiableWithinAt,
    fun u hu ↦ ((hψb_diff.differentiableAt (isOpen_Ioo.mem_nhds (hneg2 u hu))).comp u
      differentiable_neg.differentiableAt).neg.differentiableWithinAt,
    fun t ht ↦ ?_,
    fun t ht ↦ by simpa [φ] using hβ_eq (-t) (hneg1 t ht)⟩
  have hd : deriv φ t = deriv φb (-t) := by
    have h1 := ((hφb_diff.differentiableAt (isOpen_Ioo.mem_nhds (hneg1 t ht))).hasDerivAt.comp t
      (hasDerivAt_neg t)).neg
    simpa [φ, Function.comp_def] using h1.deriv
  rw [hd]
  exact hφb_pos (-t) (hneg1 t ht)

/-- Unit-speed negative horizontal speed variant of
`exists_shift_add_const_of_isUnitSpeedOn_linearMomentum_eq`. -/
theorem exists_shift_add_const_of_isUnitSpeedOn_linearMomentum_eq_of_neg
    {α₁ α₂ : ℝ → ℝ²} {K : ℝ → ℝ} {s₁ s₁' s₂ s₂' a b : ℝ}
    (hα₁ : DifferentiableOn ℝ α₁ (Ioo s₁ s₁'))
    (hα₂ : DifferentiableOn ℝ α₂ (Ioo s₂ s₂'))
    (hunit₁ : isUnitSpeedOn α₁ (Ioo s₁ s₁'))
    (hunit₂ : isUnitSpeedOn α₂ (Ioo s₂ s₂'))
    (hx₁_neg : ∀ t ∈ Ioo s₁ s₁', deriv (fun t ↦ α₁ t 0) t < 0)
    (hx₂_neg : ∀ u ∈ Ioo s₂ s₂', deriv (fun u ↦ α₂ u 0) u < 0)
    (him₁ : (fun t ↦ α₁ t 0) '' Ioo s₁ s₁' = Ioo a b)
    (him₂ : (fun u ↦ α₂ u 0) '' Ioo s₂ s₂' = Ioo a b)
    (hmom₁ : ∀ t ∈ Ioo s₁ s₁', linearMomentum α₁ t = K (α₁ t 0))
    (hmom₂ : ∀ u ∈ Ioo s₂ s₂', linearMomentum α₂ u = K (α₂ u 0)) :
    ∃ z₀ s₀ : ℝ,
      (∀ t, t ∈ Ioo s₁ s₁' ↔ t + s₀ ∈ Ioo s₂ s₂') ∧
      ∀ t ∈ Ioo s₁ s₁', α₂ (t + s₀) 0 = α₁ t 0 ∧ α₂ (t + s₀) 1 = α₁ t 1 + z₀ := by
  obtain ⟨hβ₁, hbx₁, hbim₁, hbmom₁⟩ := reversedCurve_neg_setup hα₁ hx₁_neg him₁ hmom₁
  obtain ⟨hβ₂, hbx₂, hbim₂, hbmom₂⟩ := reversedCurve_neg_setup hα₂ hx₂_neg him₂ hmom₂
  have hbu₁ : isUnitSpeedOn (fun r ↦ α₁ (-r)) (Ioo (-s₁') (-s₁)) :=
    isUnitSpeedOn_comp_neg (hunit₁.mono <| by
      rintro _ ⟨r, hr, rfl⟩; exact ⟨by linarith [hr.2], by linarith [hr.1]⟩)
  have hbu₂ : isUnitSpeedOn (fun r ↦ α₂ (-r)) (Ioo (-s₂') (-s₂)) :=
    isUnitSpeedOn_comp_neg (hunit₂.mono <| by
      rintro _ ⟨r, hr, rfl⟩; exact ⟨by linarith [hr.2], by linarith [hr.1]⟩)
  obtain ⟨z₀, s₀, hdom, hβ_eq⟩ := exists_shift_add_const_of_isUnitSpeedOn_linearMomentum_eq
    hβ₁ hβ₂ hbu₁ hbu₂ hbx₁ hbx₂ hbim₁ hbim₂ hbmom₁ hbmom₂
  refine ⟨z₀, -s₀, fun t ↦ ?_, fun t ht ↦ ?_⟩
  · have hiff := hdom (-t)
    constructor <;> intro h
    · have h' := hiff.mp ⟨by linarith [h.2], by linarith [h.1]⟩
      exact ⟨by linarith [h'.2], by linarith [h'.1]⟩
    · have h' := hiff.mpr ⟨by linarith [h.2], by linarith [h.1]⟩
      exact ⟨by linarith [h'.2], by linarith [h'.1]⟩
  · have hmem : -t ∈ Ioo (-s₁') (-s₁) := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    simpa [sub_eq_add_neg, add_comm] using hβ_eq (-t) hmem

/-! ### Section 5: Concrete Domain Witnesses -/

/-- Concrete unit-circle witness: the unit circle `t ↦ (cos t, sin t)` is unit-speed everywhere,
has linear momentum `cos t`, constant signed curvature `1`, and satisfies
`(linearMomentum γ)'(t) = κ(t) x'(t) = -sin t`. -/
private theorem witness_circle_linearMomentum :
    let γ : ℝ → ℝ² := fun t ↦ toLp 2 ![Real.cos t, Real.sin t]
    isUnitSpeedOn γ univ ∧
      (∀ t : ℝ, linearMomentum γ t = Real.cos t) ∧
      (∀ t : ℝ, planarSignedCurvature γ t = 1) ∧
      (∀ t : ℝ, deriv (linearMomentum γ) t = planarSignedCurvature γ t * deriv γ t 0) := by
  intro γ
  have hderiv : ∀ t : ℝ, deriv γ t = toLp 2 ![-Real.sin t, Real.cos t] := fun t ↦
    (hasDerivAt_toLp_fin2 (Real.hasDerivAt_cos t) (Real.hasDerivAt_sin t)).deriv
  have hunit : isUnitSpeedOn γ univ := fun t _ ↦ by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [hderiv t, fin2_norm_sq_eq, one_pow]
    simp [Real.sin_sq_add_cos_sq]
  have hmom : ∀ t : ℝ, linearMomentum γ t = Real.cos t := fun t ↦ by
    rw [linearMomentum_of_unitSpeed (hunit t (mem_univ t)), hderiv t]
    simp
  have hκ : ∀ t : ℝ, planarSignedCurvature γ t = 1 := fun t ↦ by
    have hcirc : γ = fun s ↦ toLp 2 ![(1 : ℝ) * Real.cos s, (1 : ℝ) * Real.sin s] := by
      ext s i; fin_cases i <;> simp [γ]
    rw [hcirc, planarSignedCurvature_circle one_pos t, inv_one]
  refine ⟨hunit, hmom, hκ, fun t ↦ ?_⟩
  have hγ_cd : ContDiffAt ℝ 2 γ t := by
    have hfun : γ = fun s ↦ Real.cos s • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
        Real.sin s • EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
      ext s i; fin_cases i <;> simp [γ, EuclideanSpace.basisFun_apply]
    rw [hfun]
    exact ((Real.contDiff_cos.contDiffAt.smul contDiffAt_const).add
      (Real.contDiff_sin.contDiffAt.smul contDiffAt_const))
  exact deriv_linearMomentum hγ_cd (hunit.isRegularCurveOn t (mem_univ t))

/-- Concrete constant-momentum line witness (`K ≡ 1 / 2`): the quadrature height and arc-length
parameter evaluate explicitly to `x / √3` and `2 * x / √3`, with graph momentum `1 / 2` and
vanishing signed curvature. -/
private theorem witness_quadratureHeight_line :
    let K : ℝ → ℝ := fun _ ↦ (1 / 2 : ℝ)
    (∀ x : ℝ, quadratureHeight K 0 x = x / √3) ∧
      (∀ x : ℝ, arcLengthParam K 0 x = 2 * x / √3) ∧
      (∀ x ∈ Ioo (-1 : ℝ) 1,
        linearMomentum (planarGraphCurve (quadratureHeight K 0)) x = 1 / 2) ∧
      (∀ x ∈ Ioo (-1 : ℝ) 1,
        planarSignedCurvature (planarGraphCurve (quadratureHeight K 0)) x = 0) := by
  intro K
  have hsq34 : √(1 - (1 / 2 : ℝ) ^ 2) = √3 / 2 := by
    rw [show (1 - (1 / 2 : ℝ) ^ 2 : ℝ) = 3 / 4 by norm_num, Real.sqrt_div (by norm_num),
      show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hK_cont : ContinuousOn K (Ioo (-1) 1) := continuousOn_const
  have hK_lt : ∀ u ∈ Ioo (-1 : ℝ) 1, |K u| < 1 := fun _ _ ↦ by norm_num [K]
  have hx₀ : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := by norm_num
  refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [quadratureHeight_def]
    simp only [K, hsq34, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    ring
  · rw [arcLengthParam_def]
    simp only [K, hsq34, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    ring
  · exact linearMomentum_quadratureGraph hx₀ hx hK_cont hK_lt
  · rw [planarSignedCurvature_quadratureGraph hx₀ hx hK_cont hK_lt
      (differentiableAt_const _ : DifferentiableAt ℝ K x), deriv_const]

end

end PaperLib.RotationalSurface
