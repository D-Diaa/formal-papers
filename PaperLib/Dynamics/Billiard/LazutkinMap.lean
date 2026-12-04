module

public import PaperLib.Dynamics.Billiard.LazutkinCoordinates

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.Calculus.PeriodicDeriv

/-!
# Smooth Near-Boundary Planar Billiard Map

This module constructs the smooth (`C^∞`) planar billiard ball map near the boundary of a strictly
convex `C^∞` planar billiard curve `γ` of period `L > 0`, proves the Frenet–Serret identities and
uniform curvature bounds, solves the desingularized chord-alignment equation via the `C^∞` implicit
function theorem, and computes the exact first- and second-order grazing-angle derivatives at
`θ = 0` together with full specular collision verification.

All results in this module are proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.Dynamics.Billiard.inwardUnitNormal`: the `+π/2`-rotated inward normal
  `N(s) = (-γ'_1(s), γ'_0(s))`.
- `PaperLib.Dynamics.Billiard.billiardRayDir`, `PaperLib.Dynamics.Billiard.billiardRayNormal`:
  outgoing unit ray direction and its orthogonal normal at grazing angle `θ`.
- `PaperLib.Dynamics.Billiard.billiardChordEqn`: desingularized `C^∞` chord-alignment equation
  `G((s, θ), h) = ⟪∫₀¹ γ'(s + t h) dt, v^⊥(s, θ)⟫`.

## Main results

- `PaperLib.Dynamics.Billiard.deriv_deriv_eq_signedCurvature2D_smul_inwardUnitNormal`,
  `PaperLib.Dynamics.Billiard.deriv_inwardUnitNormal_eq_neg_signedCurvature2D_smul_deriv`,
  `PaperLib.Dynamics.Billiard.exists_bounds_signedCurvature2D`: Frenet–Serret equations and
  uniform positive bounds on the signed curvature `κ`.
- `PaperLib.Dynamics.Billiard.exists_smooth_billiard_map`: smooth near-boundary billiard map
  `(s, θ) ↦ (s + h(s, θ), θ'(s, θ))` with exact first- and second-order `θ`-derivatives at
  `θ = 0` and specular collision verification.

## References

- V. F. Lazutkin, *The existence of caustics for a billiard problem in a convex domain*,
  *Izv. Akad. Nauk SSSR Ser. Mat.* 37 (1973), 186–216; English transl. *Math. USSR-Izv.* 7 (1973),
  185–214, DOI: `10.1070/im1973v007n01abeh001932`.
- S. Tabachnikov, *Geometry and Billiards*, Student Mathematical Library, Vol. 30, American
  Mathematical Society, 2005, ISBN 978-0-8218-3919-5, DOI: `10.1090/stml/030`, Ch. 14.
-/

public section

namespace PaperLib.Dynamics.Billiard

open Filter Function MeasureTheory Set Topology
open scoped ContDiff RealInnerProductSpace

/-! ### Frenet–Serret frame and curvature bounds -/

/-- The `+π/2`-rotated inward unit normal `N(s) = (-γ'_1(s), γ'_0(s))` of a planar curve `γ`. -/
noncomputable def inwardUnitNormal (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-(deriv γ s).ofLp 1, (deriv γ s).ofLp 0]

/-- Outgoing unit ray direction `v(s, θ) = cos θ • γ'(s) + sin θ • N(s)` at grazing angle `θ`. -/
noncomputable def billiardRayDir (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (s θ : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  Real.cos θ • deriv γ s + Real.sin θ • inwardUnitNormal γ s

/-- Orthogonal ray normal `v^⊥(s, θ) = -sin θ • γ'(s) + cos θ • N(s)` at grazing angle `θ`. -/
noncomputable def billiardRayNormal (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (s θ : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  -(Real.sin θ) • deriv γ s + Real.cos θ • inwardUnitNormal γ s

/-- Desingularized `C^∞` chord-alignment functional
`G((s, θ), h) = ⟪∫₀¹ γ'(s + t h) dt, v^⊥(s, θ)⟫`. -/
noncomputable def billiardChordEqn (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (p : (ℝ × ℝ) × ℝ) : ℝ :=
  ⟪∫ t in (0 : ℝ)..1, deriv γ (p.1.1 + t * p.2), billiardRayNormal γ p.1.1 p.1.2⟫

/-- At grazing angle `θ = 0`, the outgoing ray direction coincides with the unit tangent `γ'(s)`. -/
@[simp] theorem billiardRayDir_zero (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    billiardRayDir γ s 0 = deriv γ s := by
  simp [billiardRayDir]

/-- At grazing angle `θ = 0`, the ray normal coincides with the inward unit normal `N(s)`. -/
@[simp] theorem billiardRayNormal_zero (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    billiardRayNormal γ s 0 = inwardUnitNormal γ s := by
  simp [billiardRayNormal]

private noncomputable def billiardChordEqnDerivH (γ : ℝ → EuclideanSpace ℝ (Fin 2))
    (p : (ℝ × ℝ) × ℝ) : ℝ :=
  deriv (fun h' ↦ billiardChordEqn γ (p.1, h')) p.2

private noncomputable def rot90CLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 ![-v.ofLp 1, v.ofLp 0]
      map_add' := fun u v ↦ by
        ext i; fin_cases i <;> simp; ring
      map_smul' := fun c v ↦ by
        ext i; fin_cases i <;> simp }

private lemma inwardUnitNormal_eq_rot90CLM (γ : ℝ → EuclideanSpace ℝ (Fin 2)) :
    inwardUnitNormal γ = fun s ↦ rot90CLM (deriv γ s) := by
  ext s i
  fin_cases i <;> rfl

private lemma hasDerivAt_prod_snd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : E) (b : ℝ) : HasDerivAt (fun x : ℝ ↦ (a, x)) ((0 : E), (1 : ℝ)) b := by
  have h1 : HasFDerivAt (fun x : ℝ ↦ (a, x))
      ((0 : ℝ →L[ℝ] E).prod (ContinuousLinearMap.id ℝ ℝ)) b :=
    (hasFDerivAt_const a b).prodMk (hasFDerivAt_id b)
  simpa using h1.hasDerivAt

private lemma contDiff_deriv_of_contDiff_top {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (deriv f) := by
  have heq : deriv f = fun s ↦ fderiv ℝ f s 1 := rfl
  rw [heq]
  exact (hf.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const

/-- Smoothness of `inwardUnitNormal γ` for a strictly convex smooth billiard curve `γ`. -/
theorem contDiff_inwardUnitNormal {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {L : ℝ}
    (hγ : _root_.Dynamics.IsStrictlyConvexBilliardCurve γ L) :
    ContDiff ℝ (⊤ : ℕ∞) (inwardUnitNormal γ) := by
  rw [inwardUnitNormal_eq_rot90CLM]
  exact rot90CLM.contDiff.comp (contDiff_deriv_of_contDiff_top hγ.contDiff_curve)

/-- Smoothness of `signedCurvature2D γ` for a strictly convex smooth billiard curve `γ`. -/
theorem contDiff_signedCurvature2D {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {L : ℝ}
    (hγ : _root_.Dynamics.IsStrictlyConvexBilliardCurve γ L) :
    ContDiff ℝ (⊤ : ℕ∞) (_root_.Dynamics.signedCurvature2D γ) := by
  have hd1 : ContDiff ℝ (⊤ : ℕ∞) (deriv γ) := contDiff_deriv_of_contDiff_top hγ.contDiff_curve
  have hd2 : ContDiff ℝ (⊤ : ℕ∞) (deriv (deriv γ)) := contDiff_deriv_of_contDiff_top hd1
  have h0 : ContDiff ℝ (⊤ : ℕ∞) (fun s ↦ (deriv γ s).ofLp 0) := (contDiff_euclidean.mp hd1) 0
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun s ↦ (deriv γ s).ofLp 1) := (contDiff_euclidean.mp hd1) 1
  have h0' : ContDiff ℝ (⊤ : ℕ∞) (fun s ↦ (deriv (deriv γ) s).ofLp 0) :=
    (contDiff_euclidean.mp hd2) 0
  have h1' : ContDiff ℝ (⊤ : ℕ∞) (fun s ↦ (deriv (deriv γ) s).ofLp 1) :=
    (contDiff_euclidean.mp hd2) 1
  exact (h0.mul h1').sub (h1.mul h0')

private lemma periodic_inwardUnitNormal {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {L : ℝ}
    (hγ : _root_.Dynamics.IsStrictlyConvexBilliardCurve γ L) :
    Function.Periodic (inwardUnitNormal γ) L := by
  intro s
  have hd := hγ.periodic.deriv s
  simp [inwardUnitNormal, hd]

private lemma periodic_signedCurvature2D {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {L : ℝ}
    (hγ : _root_.Dynamics.IsStrictlyConvexBilliardCurve γ L) :
    Function.Periodic (_root_.Dynamics.signedCurvature2D γ) L := by
  intro s
  have hd1 := hγ.periodic.deriv s
  have hd2 := hγ.periodic.deriv.deriv s
  simp [_root_.Dynamics.signedCurvature2D_apply, hd1, hd2]

private lemma inner_deriv_self {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {L : ℝ}
    (hγ : _root_.Dynamics.IsStrictlyConvexBilliardCurve γ L) (s : ℝ) :
    ⟪deriv γ s, deriv γ s⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, hγ.unit_speed s, one_pow]

private lemma inner_inwardUnitNormal_self {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {L : ℝ}
    (hγ : _root_.Dynamics.IsStrictlyConvexBilliardCurve γ L) (s : ℝ) :
    ⟪inwardUnitNormal γ s, inwardUnitNormal γ s⟫ = 1 := by
  have h1 := inner_deriv_self hγ s
  rw [PiLp.inner_apply, Fin.sum_univ_two] at h1 ⊢
  simp only [inwardUnitNormal, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    RCLike.inner_apply, conj_trivial] at h1 ⊢
  linarith

private lemma inner_deriv_inwardUnitNormal {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (s : ℝ) :
    ⟪deriv γ s, inwardUnitNormal γ s⟫ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [inwardUnitNormal, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    RCLike.inner_apply, conj_trivial]
  ring

private lemma inner_inwardUnitNormal_deriv {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (s : ℝ) :
    ⟪inwardUnitNormal γ s, deriv γ s⟫ = 0 := by
  rw [real_inner_comm, inner_deriv_inwardUnitNormal]

private lemma orthonormal_expand_2D {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {L : ℝ}
    (hγ : _root_.Dynamics.IsStrictlyConvexBilliardCurve γ L) (s : ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) :
    v = ⟪v, deriv γ s⟫ • deriv γ s + ⟪v, inwardUnitNormal γ s⟫ • inwardUnitNormal γ s := by
  have h1 := inner_deriv_self hγ s
  rw [PiLp.inner_apply, Fin.sum_univ_two] at h1
  simp only [Fin.isValue, RCLike.inner_apply, conj_trivial] at h1
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      inwardUnitNormal, Matrix.cons_val_zero, PiLp.inner_apply, Fin.sum_univ_two,
      RCLike.inner_apply, conj_trivial, Matrix.cons_val_one]
    linear_combination -(v.ofLp 0) * h1
  · simp only [Fin.mk_one, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      inwardUnitNormal, Matrix.cons_val_one, PiLp.inner_apply, Fin.sum_univ_two,
      RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero]
    linear_combination -(v.ofLp 1) * h1

/-- **First Frenet–Serret equation**: `γ''(s) = κ(s) • N(s)` for a unit-speed planar billiard
curve `γ`. -/
theorem deriv_deriv_eq_signedCurvature2D_smul_inwardUnitNormal
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {L : ℝ}
    (hγ : _root_.Dynamics.IsStrictlyConvexBilliardCurve γ L) (s : ℝ) :
    deriv (deriv γ) s = _root_.Dynamics.signedCurvature2D γ s • inwardUnitNormal γ s := by
  have hd1 : DifferentiableAt ℝ (deriv γ) s :=
    (contDiff_deriv_of_contDiff_top hγ.contDiff_curve).differentiable (by simp) s
  have horth : ⟪deriv (deriv γ) s, deriv γ s⟫ = 0 := by
    have hconst : (fun t : ℝ ↦ ⟪deriv γ t, deriv γ t⟫) = fun _ ↦ (1 : ℝ) :=
      funext (inner_deriv_self hγ)
    have hd : HasDerivAt (fun t : ℝ ↦ ⟪deriv γ t, deriv γ t⟫)
        (⟪deriv γ s, deriv (deriv γ) s⟫ + ⟪deriv (deriv γ) s, deriv γ s⟫) s :=
      hd1.hasDerivAt.inner ℝ hd1.hasDerivAt
    rw [hconst] at hd
    have hzero : ⟪deriv γ s, deriv (deriv γ) s⟫ + ⟪deriv (deriv γ) s, deriv γ s⟫ = 0 := by
      have := hd.deriv
      rw [deriv_const] at this
      exact this.symm
    have hcomm : ⟪deriv γ s, deriv (deriv γ) s⟫ = ⟪deriv (deriv γ) s, deriv γ s⟫ :=
      real_inner_comm _ _
    linarith
  have hcurv :
      ⟪deriv (deriv γ) s, inwardUnitNormal γ s⟫ = _root_.Dynamics.signedCurvature2D γ s := by
    rw [PiLp.inner_apply, Fin.sum_univ_two, _root_.Dynamics.signedCurvature2D_apply]
    simp only [inwardUnitNormal, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      RCLike.inner_apply, conj_trivial]
    ring
  conv_lhs => rw [orthonormal_expand_2D hγ s (deriv (deriv γ) s)]
  rw [horth, zero_smul, zero_add, hcurv]

/-- **Second Frenet–Serret equation**: `N'(s) = -κ(s) • γ'(s)` for a unit-speed planar billiard
curve `γ`. -/
theorem deriv_inwardUnitNormal_eq_neg_signedCurvature2D_smul_deriv
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {L : ℝ}
    (hγ : _root_.Dynamics.IsStrictlyConvexBilliardCurve γ L) (s : ℝ) :
    deriv (inwardUnitNormal γ) s = -(_root_.Dynamics.signedCurvature2D γ s) • deriv γ s := by
  have hd1 : DifferentiableAt ℝ (deriv γ) s :=
    (contDiff_deriv_of_contDiff_top hγ.contDiff_curve).differentiable (by simp) s
  have hhd : HasDerivAt (inwardUnitNormal γ) (rot90CLM (deriv (deriv γ) s)) s := by
    rw [inwardUnitNormal_eq_rot90CLM]
    exact rot90CLM.hasFDerivAt.comp_hasDerivAt s hd1.hasDerivAt
  rw [hhd.deriv, deriv_deriv_eq_signedCurvature2D_smul_inwardUnitNormal hγ s]
  ext i
  fin_cases i <;> (simp [rot90CLM, inwardUnitNormal]; ring)

/-- **Uniform positive curvature bounds**: for every strictly convex smooth planar billiard curve,
`signedCurvature2D γ` is bounded above and below by positive constants `0 < κ_min ≤ κ_max`. -/
theorem exists_bounds_signedCurvature2D {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {L : ℝ}
    (hγ : _root_.Dynamics.IsStrictlyConvexBilliardCurve γ L) :
    ∃ κ_min κ_max : ℝ, 0 < κ_min ∧
      ∀ s : ℝ, κ_min ≤ _root_.Dynamics.signedCurvature2D γ s ∧
        _root_.Dynamics.signedCurvature2D γ s ≤ κ_max := by
  have hcont : Continuous (_root_.Dynamics.signedCurvature2D γ) :=
    (contDiff_signedCurvature2D hγ).continuous
  have hne : (Set.Icc (0 : ℝ) L).Nonempty := ⟨0, left_mem_Icc.mpr hγ.period_pos.le⟩
  obtain ⟨s_min, _, hs_min⟩ := isCompact_Icc.exists_isMinOn hne hcont.continuousOn
  obtain ⟨s_max, _, hs_max⟩ := isCompact_Icc.exists_isMaxOn hne hcont.continuousOn
  refine ⟨_root_.Dynamics.signedCurvature2D γ s_min, _root_.Dynamics.signedCurvature2D γ s_max,
    hγ.signedCurvature2D_pos s_min, fun s ↦ ?_⟩
  set k : ℤ := ⌊s / L⌋
  set r : ℝ := s - (k : ℝ) * L
  have hr_mem : r ∈ Set.Icc (0 : ℝ) L := by
    have hL : 0 < L := hγ.period_pos
    have h1 : (k : ℝ) * L ≤ s := (le_div_iff₀ hL).mp (Int.floor_le _)
    have h2 : s - L ≤ (k : ℝ) * L := by
      have hfl : s / L - 1 ≤ (k : ℝ) := (Int.sub_one_lt_floor _).le
      have hdiv : (s - L) / L ≤ (k : ℝ) := by rw [sub_div, div_self hL.ne']; exact hfl
      linarith [(div_le_iff₀ hL).mp hdiv]
    exact ⟨by dsimp only [r]; linarith, by dsimp only [r]; linarith⟩
  have hper := periodic_signedCurvature2D hγ
  have hval : _root_.Dynamics.signedCurvature2D γ s = _root_.Dynamics.signedCurvature2D γ r := by
    have hs_eq : s = r + (k : ℝ) * L := by dsimp only [r]; ring
    rw [hs_eq]
    simpa [zsmul_eq_mul] using hper.int_mul k r
  rw [hval]
  exact ⟨hs_min hr_mem, hs_max hr_mem⟩

private lemma exists_periodic_shift_mem_Icc {L : ℝ} (hL : 0 < L) (s : ℝ) :
    ∃ k : ℤ, s - (k : ℝ) * L ∈ Set.Icc (0 : ℝ) L := by
  refine ⟨⌊s / L⌋, ?_, ?_⟩
  · have h1 : (⌊s / L⌋ : ℝ) * L ≤ s := (le_div_iff₀ hL).mp (Int.floor_le _)
    linarith
  · have hfl : s / L - 1 ≤ (⌊s / L⌋ : ℝ) := (Int.sub_one_lt_floor _).le
    have hdiv : (s - L) / L ≤ (⌊s / L⌋ : ℝ) := by rw [sub_div, div_self hL.ne']; exact hfl
    linarith [(div_le_iff₀ hL).mp hdiv]

/-! ### Chord-alignment calculus and implicit-function solution -/

private lemma contDiff_billiardRayDir {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {L : ℝ}
    (hγ : _root_.Dynamics.IsStrictlyConvexBilliardCurve γ L) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ billiardRayDir γ p.1 p.2) := by
  have hd := contDiff_deriv_of_contDiff_top hγ.contDiff_curve
  have hn := contDiff_inwardUnitNormal hγ
  exact ((Real.contDiff_cos.comp contDiff_snd).smul (hd.comp contDiff_fst)).add
    ((Real.contDiff_sin.comp contDiff_snd).smul (hn.comp contDiff_fst))

private lemma contDiff_billiardRayNormal {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {L : ℝ}
    (hγ : _root_.Dynamics.IsStrictlyConvexBilliardCurve γ L) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ billiardRayNormal γ p.1 p.2) := by
  have hd := contDiff_deriv_of_contDiff_top hγ.contDiff_curve
  have hn := contDiff_inwardUnitNormal hγ
  exact (((Real.contDiff_sin.comp contDiff_snd).neg).smul (hd.comp contDiff_fst)).add
    ((Real.contDiff_cos.comp contDiff_snd).smul (hn.comp contDiff_fst))

private lemma contDiff_chordAvg {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {L : ℝ}
    (hγ : _root_.Dynamics.IsStrictlyConvexBilliardCurve γ L) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ ∫ t in (0 : ℝ)..1, deriv γ (p.1 + t * p.2)) := by
  have hd := contDiff_deriv_of_contDiff_top hγ.contDiff_curve
  have hcd : ContDiff ℝ (⊤ : ℕ∞) (fun q : (ℝ × ℝ) × ℝ ↦ deriv γ (q.1.1 + q.2 * q.1.2)) :=
    hd.comp ((contDiff_fst.comp contDiff_fst).add
      (contDiff_snd.mul (contDiff_snd.comp contDiff_fst)))
  exact contDiffOn_univ.mp (ContDiffOn.parametric_intervalIntegral (μ := volume) isOpen_univ
    hcd.contDiffOn)

private lemma contDiff_billiardChordEqn {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {L : ℝ}
    (hγ : _root_.Dynamics.IsStrictlyConvexBilliardCurve γ L) :
    ContDiff ℝ (⊤ : ℕ∞) (billiardChordEqn γ) := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × ℝ ↦ ∫ t in (0 : ℝ)..1, deriv γ (p.1.1 + t * p.2)) :=
    (contDiff_chordAvg hγ).comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun p : (ℝ × ℝ) × ℝ ↦ billiardRayNormal γ p.1.1 p.1.2) :=
    (contDiff_billiardRayNormal hγ).comp contDiff_fst
  exact h1.inner ℝ h2

private lemma billiardChordEqn_add_period {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {L : ℝ}
    (hγ : _root_.Dynamics.IsStrictlyConvexBilliardCurve γ L) (s θ h : ℝ) :
    billiardChordEqn γ ((s + L, θ), h) = billiardChordEqn γ ((s, θ), h) := by
  have hd := hγ.periodic.deriv
  have hn := periodic_inwardUnitNormal hγ
  simp only [billiardChordEqn, billiardRayNormal, hd s, hn s]
  congr 1
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  have harg : s + L + t * h = s + t * h + L := by ring
  rw [harg, hd]

private lemma smul_chordAvg_eq_sub {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {L : ℝ}
    (hγ : _root_.Dynamics.IsStrictlyConvexBilliardCurve γ L) (s h : ℝ) :
    h • (∫ t in (0 : ℝ)..1, deriv γ (s + t * h)) = γ (s + h) - γ s := by
  have hd : Continuous (deriv γ) := (contDiff_deriv_of_contDiff_top hγ.contDiff_curve).continuous
  rw [← intervalIntegral.integral_smul]
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun u : ℝ ↦ γ (s + u * h)) (h • deriv γ (s + t * h)) t := by
    intro t _
    have hγd := (hγ.contDiff_curve.differentiable (by simp) (s + t * h)).hasDerivAt
    have hlin : HasDerivAt (fun u : ℝ ↦ s + u * h) h t := by
      simpa using ((hasDerivAt_id' t).mul_const h).const_add s
    simpa [Function.comp_def] using hγd.scomp t hlin
  have hcont : Continuous (fun t : ℝ ↦ h • deriv γ (s + t * h)) := by fun_prop
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)

private lemma mul_billiardChordEqn {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {L : ℝ}
    (hγ : _root_.Dynamics.IsStrictlyConvexBilliardCurve γ L) (s θ h : ℝ) :
    h * billiardChordEqn γ ((s, θ), h) =
      ⟪γ (s + h) - γ s, billiardRayNormal γ s θ⟫ := by
  dsimp only [billiardChordEqn]
  rw [← real_inner_smul_left, smul_chordAvg_eq_sub hγ s h]

private lemma hasDerivAt_chordAvg_right {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {L : ℝ}
    (hγ : _root_.Dynamics.IsStrictlyConvexBilliardCurve γ L) (s h : ℝ) :
    HasDerivAt (fun h' : ℝ ↦ ∫ t in (0 : ℝ)..1, deriv γ (s + t * h'))
      (∫ t in (0 : ℝ)..1, t • deriv (deriv γ) (s + t * h)) h := by
  have hd1 := contDiff_deriv_of_contDiff_top hγ.contDiff_curve
  have hd2 := contDiff_deriv_of_contDiff_top hd1
  have hbound : ∃ C : ℝ, ∀ u ∈ Set.Icc (h - 1) (h + 1), ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      ‖t • deriv (deriv γ) (s + t * u)‖ ≤ C := by
    have hcont : Continuous (fun p : ℝ × ℝ ↦ ‖p.2 • deriv (deriv γ) (s + p.2 * p.1)‖) :=
      (continuous_snd.smul (hd2.continuous.comp (by fun_prop))).norm
    obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_uIcc).exists_bound_of_continuousOn
      hcont.continuousOn
    refine ⟨C, fun u hu t ht ↦ ?_⟩
    simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hC (u, t) ⟨hu, ht⟩
  obtain ⟨C, hC⟩ := hbound
  have hs : Set.Ioo (h - 1) (h + 1) ∈ 𝓝 h := Ioo_mem_nhds (by linarith) (by linarith)
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le hs
    (F := fun u t ↦ deriv γ (s + t * u))
    (F' := fun u t ↦ t • deriv (deriv γ) (s + t * u))
    (bound := fun _ ↦ C) ?_ ?_ ?_ ?_ ?_ ?_).2
  · exact Eventually.of_forall fun u ↦
      (hd1.continuous.comp (by fun_prop)).aestronglyMeasurable
  · exact (hd1.continuous.comp (by fun_prop)).intervalIntegrable 0 1
  · exact (continuous_id.smul (hd2.continuous.comp (by fun_prop))).aestronglyMeasurable
  · exact Eventually.of_forall fun t ht ↦ fun u hu ↦
      hC u (Ioo_subset_Icc_self hu) t (Set.uIoc_subset_uIcc ht)
  · exact intervalIntegrable_const
  · exact Eventually.of_forall fun t _ ↦ fun u _ ↦ by
      have hd' := (hd1.differentiable (by simp) (s + t * u)).hasDerivAt
      have hlin : HasDerivAt (fun v : ℝ ↦ s + t * v) t u := by
        simpa using ((hasDerivAt_id' u).const_mul t).const_add s
      simpa [Function.comp_def] using hd'.scomp u hlin

private lemma hasDerivAt_billiardChordEqn_right {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {L : ℝ}
    (hγ : _root_.Dynamics.IsStrictlyConvexBilliardCurve γ L) (s θ h : ℝ) :
    HasDerivAt (fun h' : ℝ ↦ billiardChordEqn γ ((s, θ), h'))
      ⟪∫ t in (0 : ℝ)..1, t • deriv (deriv γ) (s + t * h), billiardRayNormal γ s θ⟫ h := by
  have h1 := (hasDerivAt_chordAvg_right hγ s h).inner ℝ
    (hasDerivAt_const h (billiardRayNormal γ s θ))
  simpa only [billiardChordEqn, inner_zero_right, zero_add] using h1

private lemma deriv_billiardChordEqn_right_zero {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {L : ℝ}
    (hγ : _root_.Dynamics.IsStrictlyConvexBilliardCurve γ L) (s : ℝ) :
    deriv (fun h' : ℝ ↦ billiardChordEqn γ ((s, 0), h')) 0 =
      _root_.Dynamics.signedCurvature2D γ s / 2 := by
  rw [(hasDerivAt_billiardChordEqn_right hγ s 0 0).deriv]
  have hint : ∫ t in (0 : ℝ)..1, t = (1 / 2 : ℝ) := by
    rw [integral_id]; norm_num
  simp only [mul_zero, add_zero, billiardRayNormal, Real.sin_zero, neg_zero, zero_smul,
    Real.cos_zero, one_smul, zero_add,
    deriv_deriv_eq_signedCurvature2D_smul_inwardUnitNormal hγ s, smul_smul,
    intervalIntegral.integral_smul_const, intervalIntegral.integral_mul_const, hint,
    real_inner_smul_left, inner_inwardUnitNormal_self hγ s, mul_one]
  ring

private lemma hasDerivAt_chordAvg_comp {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {L : ℝ}
    {f : ℝ → ℝ} {f' : ℝ} {θ₀ : ℝ}
    (hγ : _root_.Dynamics.IsStrictlyConvexBilliardCurve γ L) (s : ℝ)
    (hf : HasDerivAt f f' θ₀) :
    HasDerivAt (fun θ : ℝ ↦ ∫ t in (0 : ℝ)..1, deriv γ (s + t * f θ))
      (f' • ∫ t in (0 : ℝ)..1, t • deriv (deriv γ) (s + t * f θ₀)) θ₀ := by
  simpa [Function.comp_def] using (hasDerivAt_chordAvg_right hγ s (f θ₀)).scomp θ₀ hf

private lemma hasDerivAt_chordAvg_deriv_right {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {L : ℝ}
    (hγ : _root_.Dynamics.IsStrictlyConvexBilliardCurve γ L) (s h : ℝ) :
    HasDerivAt (fun h' : ℝ ↦ ∫ t in (0 : ℝ)..1, t • deriv (deriv γ) (s + t * h'))
      (∫ t in (0 : ℝ)..1, (t ^ 2) • deriv (deriv (deriv γ)) (s + t * h)) h := by
  have hd1 := contDiff_deriv_of_contDiff_top hγ.contDiff_curve
  have hd2 := contDiff_deriv_of_contDiff_top hd1
  have hd3 := contDiff_deriv_of_contDiff_top hd2
  have hbound : ∃ C : ℝ, ∀ u ∈ Set.Icc (h - 1) (h + 1), ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      ‖(t ^ 2) • deriv (deriv (deriv γ)) (s + t * u)‖ ≤ C := by
    have hcont : Continuous (fun p : ℝ × ℝ ↦
        ‖(p.2 ^ 2) • deriv (deriv (deriv γ)) (s + p.2 * p.1)‖) :=
      ((continuous_snd.pow 2).smul (hd3.continuous.comp (by fun_prop))).norm
    obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_uIcc).exists_bound_of_continuousOn
      hcont.continuousOn
    refine ⟨C, fun u hu t ht ↦ ?_⟩
    simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hC (u, t) ⟨hu, ht⟩
  obtain ⟨C, hC⟩ := hbound
  have hs : Set.Ioo (h - 1) (h + 1) ∈ 𝓝 h := Ioo_mem_nhds (by linarith) (by linarith)
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le hs
    (F := fun u t ↦ t • deriv (deriv γ) (s + t * u))
    (F' := fun u t ↦ (t ^ 2) • deriv (deriv (deriv γ)) (s + t * u))
    (bound := fun _ ↦ C) ?_ ?_ ?_ ?_ ?_ ?_).2
  · exact Eventually.of_forall fun u ↦
      (continuous_id.smul (hd2.continuous.comp (by fun_prop))).aestronglyMeasurable
  · exact (continuous_id.smul (hd2.continuous.comp (by fun_prop))).intervalIntegrable 0 1
  · exact ((continuous_id.pow 2).smul (hd3.continuous.comp (by fun_prop))).aestronglyMeasurable
  · exact Eventually.of_forall fun t ht ↦ fun u hu ↦
      hC u (Ioo_subset_Icc_self hu) t (Set.uIoc_subset_uIcc ht)
  · exact intervalIntegrable_const
  · exact Eventually.of_forall fun t _ ↦ fun u _ ↦ by
      have hd' := (hd2.differentiable (by simp) (s + t * u)).hasDerivAt
      have hlin : HasDerivAt (fun v : ℝ ↦ s + t * v) t u := by
        simpa using ((hasDerivAt_id' u).const_mul t).const_add s
      have hc := (hd'.scomp u hlin).const_smul t
      refine hc.congr_deriv ?_
      rw [smul_smul, sq]

private lemma deriv_deriv_deriv_eq {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {L : ℝ}
    (hγ : _root_.Dynamics.IsStrictlyConvexBilliardCurve γ L) (s : ℝ) :
    deriv (deriv (deriv γ)) s =
      deriv (_root_.Dynamics.signedCurvature2D γ) s • inwardUnitNormal γ s -
        (_root_.Dynamics.signedCurvature2D γ s ^ 2) • deriv γ s := by
  have heq : deriv (deriv γ) =
      fun t ↦ _root_.Dynamics.signedCurvature2D γ t • inwardUnitNormal γ t :=
    funext (deriv_deriv_eq_signedCurvature2D_smul_inwardUnitNormal hγ)
  rw [heq]
  have hκ : HasDerivAt (_root_.Dynamics.signedCurvature2D γ)
      (deriv (_root_.Dynamics.signedCurvature2D γ) s) s :=
    ((contDiff_signedCurvature2D hγ).differentiable (by simp) s).hasDerivAt
  have hN : HasDerivAt (inwardUnitNormal γ)
      (-(_root_.Dynamics.signedCurvature2D γ s) • deriv γ s) s := by
    rw [← deriv_inwardUnitNormal_eq_neg_signedCurvature2D_smul_deriv hγ s]
    exact ((contDiff_inwardUnitNormal hγ).differentiable (by simp) s).hasDerivAt
  have hsmul : HasDerivAt
      (fun t ↦ _root_.Dynamics.signedCurvature2D γ t • inwardUnitNormal γ t)
      (_root_.Dynamics.signedCurvature2D γ s •
        (-(_root_.Dynamics.signedCurvature2D γ s) • deriv γ s) +
        deriv (_root_.Dynamics.signedCurvature2D γ) s • inwardUnitNormal γ s) s :=
    hκ.smul hN
  rw [hsmul.deriv, smul_smul, mul_neg, neg_smul, ← sq, add_comm, sub_eq_add_neg]

private lemma ne_of_pos_lt_period {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {L : ℝ}
    (hγ : _root_.Dynamics.IsStrictlyConvexBilliardCurve γ L) {s h : ℝ}
    (hh_pos : 0 < h) (hh_lt : h < L) : γ s ≠ γ (s + h) := by
  intro heq
  set k : ℤ := ⌊s / L⌋
  set r : ℝ := s - (k : ℝ) * L
  have hL : 0 < L := hγ.period_pos
  have hr_Ico : r ∈ Set.Ico 0 L := by
    refine ⟨?_, ?_⟩
    · have h1 : (k : ℝ) * L ≤ s := (le_div_iff₀ hL).mp (Int.floor_le _)
      dsimp only [r]; linarith
    · have h2 : s / L - 1 < (k : ℝ) := Int.sub_one_lt_floor _
      have hdiv : (s - L) / L < (k : ℝ) := by rw [sub_div, div_self hL.ne']; exact h2
      have hmul := (div_lt_iff₀ hL).mp hdiv
      dsimp only [r]; linarith
  have hγs : γ s = γ r := by
    have hs_eq : s = r + (k : ℝ) * L := by dsimp only [r]; ring
    rw [hs_eq]
    simpa [zsmul_eq_mul] using hγ.periodic.int_mul k r
  by_cases hlt : r + h < L
  · have hγsh : γ (s + h) = γ (r + h) := by
      have hsh_eq : s + h = (r + h) + (k : ℝ) * L := by dsimp only [r]; ring
      rw [hsh_eq]
      simpa [zsmul_eq_mul] using hγ.periodic.int_mul k (r + h)
    rw [hγs, hγsh] at heq
    have hrh_Ico : r + h ∈ Set.Ico 0 L := ⟨by linarith [hr_Ico.1], hlt⟩
    have := hγ.injOn_Ico hr_Ico hrh_Ico heq
    linarith
  · have hge : L ≤ r + h := not_lt.mp hlt
    have hγsh : γ (s + h) = γ (r + h - L) := by
      have hsh_eq : s + h = (r + h - L) + ((k + 1 : ℤ) : ℝ) * L := by
        dsimp only [r]; push_cast; ring
      rw [hsh_eq]
      simpa [zsmul_eq_mul] using hγ.periodic.int_mul (k + 1) (r + h - L)
    rw [hγs, hγsh] at heq
    have hrh_Ico : r + h - L ∈ Set.Ico 0 L := ⟨by linarith, by linarith [hr_Ico.2]⟩
    have := hγ.injOn_Ico hr_Ico hrh_Ico heq
    linarith

private lemma exists_smooth_chord_increment {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {L : ℝ}
    (hγ : _root_.Dynamics.IsStrictlyConvexBilliardCurve γ L) :
    ∃ (θ₂ ρ₀ : ℝ) (hfun : ℝ × ℝ → ℝ),
      0 < θ₂ ∧ θ₂ ≤ Real.pi / 4 ∧ 0 < ρ₀ ∧ ρ₀ < L / 2 ∧
      ContDiffOn ℝ (⊤ : ℕ∞) hfun ((Set.univ : Set ℝ) ×ˢ Set.Ioo (-θ₂) θ₂) ∧
      (∀ s θ : ℝ, hfun (s + L, θ) = hfun (s, θ)) ∧
      (∀ s : ℝ, hfun (s, 0) = 0) ∧
      ∀ s θ : ℝ, |θ| < θ₂ →
        hfun (s, θ) ∈ Set.Ioo (-(ρ₀ / 2)) (ρ₀ / 2) ∧
        billiardChordEqn γ ((s, θ), hfun (s, θ)) = 0 := by
  obtain ⟨κ_min, _, hκ_min, hκ_bounds⟩ := exists_bounds_signedCurvature2D hγ
  have hG_cd : ContDiff ℝ (⊤ : ℕ∞) (billiardChordEqn γ) := contDiff_billiardChordEqn hγ
  have hdG_eq : ∀ p : (ℝ × ℝ) × ℝ,
      billiardChordEqnDerivH γ p = fderiv ℝ (billiardChordEqn γ) p ((0 : ℝ × ℝ), (1 : ℝ)) := by
    intro p
    have hd := (hG_cd.differentiable (by simp) p).hasFDerivAt
    have hslice := hasDerivAt_prod_snd p.1 p.2
    simpa [billiardChordEqnDerivH, Function.comp_def] using (hd.comp_hasDerivAt p.2 hslice).deriv
  have hdG_cont : Continuous (billiardChordEqnDerivH γ) := by
    rw [funext hdG_eq]
    exact ((hG_cd.fderiv_right (m := 0) (by simp)).continuous.clm_apply continuous_const)
  have hdG_per : ∀ s θ h : ℝ,
      billiardChordEqnDerivH γ ((s + L, θ), h) = billiardChordEqnDerivH γ ((s, θ), h) := by
    intro s θ h
    simp only [billiardChordEqnDerivH]
    congr 1
    ext h'
    exact billiardChordEqn_add_period hγ s θ h'
  have hdG_zero : ∀ s : ℝ, κ_min / 2 ≤ billiardChordEqnDerivH γ ((s, 0), 0) := by
    intro s
    dsimp only [billiardChordEqnDerivH]
    rw [deriv_billiardChordEqn_right_zero hγ s]
    linarith [(hκ_bounds s).1]
  have hopen_dG : IsOpen
      {p : ℝ × (ℝ × ℝ) | κ_min / 4 < billiardChordEqnDerivH γ ((p.1, p.2.1), p.2.2)} :=
    isOpen_lt continuous_const (hdG_cont.comp
      ((continuous_fst.prodMk (continuous_fst.comp continuous_snd)).prodMk
        (continuous_snd.comp continuous_snd)))
  have htube_dG : Set.Icc (0 : ℝ) L ×ˢ ({((0 : ℝ), (0 : ℝ))} : Set (ℝ × ℝ)) ⊆
      {p : ℝ × (ℝ × ℝ) | κ_min / 4 < billiardChordEqnDerivH γ ((p.1, p.2.1), p.2.2)} := by
    rintro ⟨s, ⟨θ, h⟩⟩ ⟨_, hp⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Set.mem_singleton_iff.mp hp)
    change κ_min / 4 < billiardChordEqnDerivH γ ((s, 0), 0)
    linarith [hdG_zero s]
  obtain ⟨U₁, V₁, _, hV₁, hIcc_U₁, h0_V₁, hUV₁⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_singleton hopen_dG htube_dG
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.isOpen_iff.mp hV₁ (0, 0) (h0_V₁ rfl)
  set ρ₀ : ℝ := min (r₁ / 2) (L / 4)
  have hρ₀_pos : 0 < ρ₀ := lt_min (half_pos hr₁_pos) (by linarith [hγ.period_pos])
  have hρ₀_lt_L : ρ₀ < L / 2 := lt_of_le_of_lt (min_le_right _ _) (by linarith [hγ.period_pos])
  have hdG_pos : ∀ s θ h : ℝ, |θ| < ρ₀ → |h| < ρ₀ →
      κ_min / 4 < billiardChordEqnDerivH γ ((s, θ), h) := by
    intro s θ h hθ hh
    obtain ⟨k, hk⟩ := exists_periodic_shift_mem_Icc hγ.period_pos s
    set r : ℝ := s - (k : ℝ) * L
    have hk' : r ∈ Set.Icc (0 : ℝ) L := hk
    have hper_k :
        billiardChordEqnDerivH γ ((s, θ), h) = billiardChordEqnDerivH γ ((r, θ), h) := by
      have hs_eq : s = r + (k : ℝ) * L := by dsimp only [r]; ring
      rw [hs_eq]
      have hp : Function.Periodic (fun u ↦ billiardChordEqnDerivH γ ((u, θ), h)) L :=
        fun u ↦ hdG_per u θ h
      simpa [zsmul_eq_mul] using hp.int_mul k r
    rw [hper_k]
    have hmemV : (θ, h) ∈ V₁ := hr₁_sub <| by
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero]
      have hρ_lt : ρ₀ < r₁ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₁_pos)
      exact max_lt (lt_trans hθ hρ_lt) (lt_trans hh hρ_lt)
    have hres := hUV₁ (Set.mk_mem_prod (hIcc_U₁ hk') hmemV)
    exact hres
  have hG_zero : ∀ s : ℝ, billiardChordEqn γ ((s, 0), 0) = 0 := by
    intro s
    simp [billiardChordEqn, billiardRayNormal, inner_deriv_inwardUnitNormal]
  have hdiff_G : ∀ s θ x : ℝ,
      HasDerivAt (fun h' ↦ billiardChordEqn γ ((s, θ), h'))
        (billiardChordEqnDerivH γ ((s, θ), x)) x := fun s θ x ↦ by
    have h1 := hasDerivAt_billiardChordEqn_right hγ s θ x
    exact h1.congr_deriv h1.deriv.symm
  have hG_pos_at_half : ∀ s : ℝ, κ_min / 4 * (ρ₀ / 2) ≤ billiardChordEqn γ ((s, 0), ρ₀ / 2) := by
    intro s
    have hmv := exists_hasDerivAt_eq_slope (fun h' ↦ billiardChordEqn γ ((s, 0), h'))
      (fun x ↦ billiardChordEqnDerivH γ ((s, 0), x)) (half_pos hρ₀_pos)
      (fun x _ ↦ (hdiff_G s 0 x).continuousAt.continuousWithinAt)
      (fun x _ ↦ hdiff_G s 0 x)
    obtain ⟨c, hc, hslope⟩ := hmv
    rw [hG_zero s, sub_zero, sub_zero, eq_div_iff (half_pos hρ₀_pos).ne'] at hslope
    have hdc : κ_min / 4 < billiardChordEqnDerivH γ ((s, 0), c) :=
      hdG_pos s 0 c (by rw [abs_zero]; exact hρ₀_pos) (by rw [abs_of_pos hc.1]; linarith [hc.2])
    nlinarith
  have hG_neg_at_half : ∀ s : ℝ,
      billiardChordEqn γ ((s, 0), -(ρ₀ / 2)) ≤ -(κ_min / 4 * (ρ₀ / 2)) := by
    intro s
    have hmv := exists_hasDerivAt_eq_slope (fun h' ↦ billiardChordEqn γ ((s, 0), h'))
      (fun x ↦ billiardChordEqnDerivH γ ((s, 0), x)) (by linarith : -(ρ₀ / 2) < 0)
      (fun x _ ↦ (hdiff_G s 0 x).continuousAt.continuousWithinAt)
      (fun x _ ↦ hdiff_G s 0 x)
    obtain ⟨c, hc, hslope⟩ := hmv
    rw [hG_zero s, zero_sub, zero_sub, neg_neg, eq_div_iff (half_pos hρ₀_pos).ne'] at hslope
    have hdc : κ_min / 4 < billiardChordEqnDerivH γ ((s, 0), c) :=
      hdG_pos s 0 c (by rw [abs_zero]; exact hρ₀_pos) (by rw [abs_of_neg hc.2]; linarith [hc.1])
    nlinarith
  have hopen_sign : IsOpen {p : ℝ × ℝ |
      billiardChordEqn γ ((p.1, p.2), -(ρ₀ / 2)) < 0 ∧
      0 < billiardChordEqn γ ((p.1, p.2), ρ₀ / 2)} :=
    (isOpen_lt (hG_cd.continuous.comp (continuous_id.prodMk continuous_const))
      continuous_const).inter
      (isOpen_lt continuous_const (hG_cd.continuous.comp (continuous_id.prodMk continuous_const)))
  have htube_sign : Set.Icc (0 : ℝ) L ×ˢ ({(0 : ℝ)} : Set ℝ) ⊆
      {p : ℝ × ℝ | billiardChordEqn γ ((p.1, p.2), -(ρ₀ / 2)) < 0 ∧
        0 < billiardChordEqn γ ((p.1, p.2), ρ₀ / 2)} := by
    rintro ⟨s, θ⟩ ⟨_, hθ⟩
    simp only [Set.mem_singleton_iff] at hθ
    subst hθ
    exact ⟨lt_of_le_of_lt (hG_neg_at_half s) (by nlinarith),
      lt_of_lt_of_le (by nlinarith) (hG_pos_at_half s)⟩
  obtain ⟨U₂, V₂, _, hV₂, hIcc_U₂, h0_V₂, hUV₂⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_singleton hopen_sign htube_sign
  obtain ⟨θ₁, hθ₁_pos, hθ₁_sub⟩ := Metric.isOpen_iff.mp hV₂ 0 (h0_V₂ rfl)
  set θ₂ : ℝ := min (min θ₁ ρ₀) (Real.pi / 4)
  have hθ₂_pos : 0 < θ₂ := lt_min (lt_min hθ₁_pos hρ₀_pos) (by positivity)
  have hsign : ∀ s θ : ℝ, |θ| < θ₂ →
      billiardChordEqn γ ((s, θ), -(ρ₀ / 2)) < 0 ∧
      0 < billiardChordEqn γ ((s, θ), ρ₀ / 2) := by
    intro s θ hθ
    obtain ⟨k, hk⟩ := exists_periodic_shift_mem_Icc hγ.period_pos s
    set r : ℝ := s - (k : ℝ) * L
    have hk' : r ∈ Set.Icc (0 : ℝ) L := hk
    have hper : ∀ h', billiardChordEqn γ ((s, θ), h') = billiardChordEqn γ ((r, θ), h') := by
      intro h'
      have hs_eq : s = r + (k : ℝ) * L := by dsimp only [r]; ring
      rw [hs_eq]
      have hp : Function.Periodic (fun u ↦ billiardChordEqn γ ((u, θ), h')) L :=
        fun u ↦ billiardChordEqn_add_period hγ u θ h'
      simpa [zsmul_eq_mul] using hp.int_mul k r
    rw [hper, hper]
    have hmemV : θ ∈ V₂ := hθ₁_sub <| by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero]
      exact lt_of_lt_of_le hθ ((min_le_left _ _).trans (min_le_left _ _))
    have hres := hUV₂ (Set.mk_mem_prod (hIcc_U₂ hk') hmemV)
    exact hres
  have hstrict : ∀ s θ : ℝ, |θ| < θ₂ →
      StrictMonoOn (fun h' ↦ billiardChordEqn γ ((s, θ), h')) (Set.Ioo (-ρ₀) ρ₀) := by
    intro s θ hθ
    have hθ_lt : |θ| < ρ₀ := lt_of_lt_of_le hθ ((min_le_left _ _).trans (min_le_right _ _))
    refine strictMonoOn_of_deriv_pos (convex_Ioo (-ρ₀) ρ₀)
      (hG_cd.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn fun h' hh' ↦ ?_
    rw [interior_Ioo] at hh'
    exact lt_trans (by positivity) (hdG_pos s θ h' hθ_lt (abs_lt.mpr hh'))
  have hexists_h : ∀ s θ : ℝ, |θ| < θ₂ →
      ∃! h' : ℝ, h' ∈ Set.Ioo (-(ρ₀ / 2)) (ρ₀ / 2) ∧ billiardChordEqn γ ((s, θ), h') = 0 := by
    intro s θ hθ
    have hsc := hsign s θ hθ
    have hcont : ContinuousOn (fun h' ↦ billiardChordEqn γ ((s, θ), h'))
        (Set.Icc (-(ρ₀ / 2)) (ρ₀ / 2)) :=
      (hG_cd.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
    obtain ⟨h', hh'_mem, hh'_eq⟩ := intermediate_value_Ioo (by linarith : -(ρ₀ / 2) ≤ ρ₀ / 2)
      hcont ⟨hsc.1, hsc.2⟩
    refine ⟨h', ⟨hh'_mem, hh'_eq⟩, fun h'' ⟨hh''_mem, hh''_eq⟩ ↦ ?_⟩
    have hsub : Set.Ioo (-(ρ₀ / 2)) (ρ₀ / 2) ⊆ Set.Ioo (-ρ₀) ρ₀ :=
      fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
    exact (hstrict s θ hθ).injOn (hsub hh''_mem) (hsub hh'_mem) (hh''_eq.trans hh'_eq.symm)
  let hfun : ℝ × ℝ → ℝ := fun p ↦
    if hp : |p.2| < θ₂ then (hexists_h p.1 p.2 hp).choose else 0
  have hh_spec : ∀ s θ : ℝ, |θ| < θ₂ →
      hfun (s, θ) ∈ Set.Ioo (-(ρ₀ / 2)) (ρ₀ / 2) ∧
      billiardChordEqn γ ((s, θ), hfun (s, θ)) = 0 := by
    intro s θ hθ
    simp only [hfun, hθ, ↓reduceDIte]
    exact (hexists_h s θ hθ).choose_spec.1
  have hh_uniq : ∀ s θ h' : ℝ, |θ| < θ₂ →
      h' ∈ Set.Ioo (-ρ₀) ρ₀ → billiardChordEqn γ ((s, θ), h') = 0 → h' = hfun (s, θ) := by
    intro s θ h' hθ hh'_Ioo hh'_eq
    have hspec := hh_spec s θ hθ
    have hsub : Set.Ioo (-(ρ₀ / 2)) (ρ₀ / 2) ⊆ Set.Ioo (-ρ₀) ρ₀ :=
      fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
    exact (hstrict s θ hθ).injOn hh'_Ioo (hsub hspec.1) (hh'_eq.trans hspec.2.symm)
  have hh_zero : ∀ s : ℝ, hfun (s, 0) = 0 := fun s ↦
    (hh_uniq s 0 0 (by simpa using hθ₂_pos) ⟨by linarith, by linarith⟩ (hG_zero s)).symm
  have hh_per : ∀ s θ : ℝ, hfun (s + L, θ) = hfun (s, θ) := by
    intro s θ
    by_cases hθ : |θ| < θ₂
    · have hspec := hh_spec s θ hθ
      have hsub : Set.Ioo (-(ρ₀ / 2)) (ρ₀ / 2) ⊆ Set.Ioo (-ρ₀) ρ₀ :=
        fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
      refine (hh_uniq (s + L) θ (hfun (s, θ)) hθ (hsub hspec.1) ?_).symm
      rw [billiardChordEqn_add_period hγ]
      exact hspec.2
    · simp [hfun, hθ]
  have hh_cd : ContDiffOn ℝ (⊤ : ℕ∞) hfun ((Set.univ : Set ℝ) ×ˢ Set.Ioo (-θ₂) θ₂) := by
    intro p hp
    have hθ : |p.2| < θ₂ := abs_lt.mpr hp.2
    have hspec := hh_spec p.1 p.2 hθ
    have hθ_lt : |p.2| < ρ₀ := lt_of_lt_of_le hθ ((min_le_left _ _).trans (min_le_right _ _))
    have hh_lt : |hfun p| < ρ₀ := abs_lt.mpr ⟨by linarith [hspec.1.1], by linarith [hspec.1.2]⟩
    have hd_pos : 0 < billiardChordEqnDerivH γ (p, hfun p) :=
      lt_trans (by positivity) (hdG_pos p.1 p.2 (hfun p) hθ_lt hh_lt)
    have hinv : (fderiv ℝ (billiardChordEqn γ) (p, hfun p) ∘L
        ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ).IsInvertible := by
      have hclm : fderiv ℝ (billiardChordEqn γ) (p, hfun p) ∘L
          ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ =
          billiardChordEqnDerivH γ (p, hfun p) • ContinuousLinearMap.id ℝ ℝ := by
        apply ContinuousLinearMap.ext_ring
        simp [hdG_eq]
      rw [hclm]
      refine ⟨ContinuousLinearEquiv.equivOfInverse
        (billiardChordEqnDerivH γ (p, hfun p) • ContinuousLinearMap.id ℝ ℝ)
        ((billiardChordEqnDerivH γ (p, hfun p))⁻¹ • ContinuousLinearMap.id ℝ ℝ)
        (fun x ↦ by simp [inv_mul_cancel_left₀ hd_pos.ne'])
        (fun x ↦ by simp [mul_inv_cancel_left₀ hd_pos.ne']), rfl⟩
    set φ := (hG_cd.contDiffAt (x := (p, hfun p))).implicitFunction (by simp) hinv
    have hφ_cd : ContDiffAt ℝ (⊤ : ℕ∞) φ p :=
      (hG_cd.contDiffAt (x := (p, hfun p))).contDiffAt_implicitFunction (by simp) hinv
    have hφ_self : φ p = hfun p :=
      (hG_cd.contDiffAt (x := (p, hfun p))).implicitFunction_apply_self (by simp) hinv
    have hφ_eq : ∀ᶠ q in 𝓝 p, billiardChordEqn γ (q, φ q) = billiardChordEqn γ (p, hfun p) :=
      (hG_cd.contDiffAt (x := (p, hfun p))).eventually_apply_implicitFunction (by simp) hinv
    have hφ_in : ∀ᶠ q in 𝓝 p, φ q ∈ Set.Ioo (-ρ₀) ρ₀ :=
      hφ_cd.continuousAt.eventually (isOpen_Ioo.mem_nhds (by rw [hφ_self]; exact abs_lt.mp hh_lt))
    have hq_in : ∀ᶠ q in 𝓝 p, |q.2| < θ₂ :=
      continuous_snd.continuousAt.eventually (isOpen_Ioo.mem_nhds hp.2) |>.mono
        fun _ hq ↦ abs_lt.mpr hq
    have hev : φ =ᶠ[𝓝 p] hfun := by
      filter_upwards [hφ_eq, hφ_in, hq_in] with q hq_eqn hq_Ioo hq_θ
      rw [hspec.2] at hq_eqn
      exact hh_uniq q.1 q.2 (φ q) hq_θ hq_Ioo hq_eqn
    exact (hφ_cd.congr_of_eventuallyEq hev.symm).contDiffWithinAt
  exact ⟨θ₂, ρ₀, hfun, hθ₂_pos, min_le_right _ _, hρ₀_pos, hρ₀_lt_L,
    hh_cd, hh_per, hh_zero, hh_spec⟩

/-! ### First- and second-order grazing-angle derivatives at `θ = 0` -/

private lemma chord_increment_derivs_zero {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {L θ₂ : ℝ}
    {hfun : ℝ × ℝ → ℝ} (hγ : _root_.Dynamics.IsStrictlyConvexBilliardCurve γ L)
    (hθ₂_pos : 0 < θ₂)
    (hh_cd : ContDiffOn ℝ (⊤ : ℕ∞) hfun ((Set.univ : Set ℝ) ×ˢ Set.Ioo (-θ₂) θ₂))
    (hh_zero : ∀ s : ℝ, hfun (s, 0) = 0)
    (hh_eqn : ∀ s θ : ℝ, |θ| < θ₂ → billiardChordEqn γ ((s, θ), hfun (s, θ)) = 0) (s : ℝ) :
    deriv (fun θ : ℝ ↦ hfun (s, θ)) 0 = 2 / _root_.Dynamics.signedCurvature2D γ s ∧
    deriv (deriv (fun θ : ℝ ↦ hfun (s, θ))) 0 =
      -(8 / 3 : ℝ) * deriv (_root_.Dynamics.signedCurvature2D γ) s /
        (_root_.Dynamics.signedCurvature2D γ s) ^ 3 := by
  have hf_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun θ : ℝ ↦ hfun (s, θ)) (Set.Ioo (-θ₂) θ₂) :=
    hh_cd.comp (contDiffOn_const.prodMk contDiffOn_id) fun θ hθ ↦ ⟨trivial, hθ⟩
  have hIoo_nhds : Set.Ioo (-θ₂) θ₂ ∈ 𝓝 (0 : ℝ) := isOpen_Ioo.mem_nhds ⟨by linarith, hθ₂_pos⟩
  have hf_cdAt : ∀ θ ∈ Set.Ioo (-θ₂) θ₂, ContDiffAt ℝ (⊤ : ℕ∞) (fun u ↦ hfun (s, u)) θ :=
    fun θ hθ ↦ hf_cd.contDiffAt (isOpen_Ioo.mem_nhds hθ)
  have hint1 : ∫ t in (0 : ℝ)..1, t = (1 / 2 : ℝ) := by rw [integral_id]; norm_num
  have hint2 : ∫ t in (0 : ℝ)..1, t ^ 2 = (1 / 3 : ℝ) := by rw [integral_pow]; norm_num
  set f : ℝ → ℝ := fun θ ↦ hfun (s, θ)
  set f' : ℝ → ℝ := deriv f
  set A : ℝ → EuclideanSpace ℝ (Fin 2) := fun θ ↦ ∫ t in (0 : ℝ)..1, deriv γ (s + t * f θ)
  set B : ℝ → EuclideanSpace ℝ (Fin 2) := fun θ ↦ billiardRayNormal γ s θ
  set A' : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun θ ↦ f' θ • ∫ t in (0 : ℝ)..1, t • deriv (deriv γ) (s + t * f θ)
  set B' : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun θ ↦ -(Real.cos θ) • deriv γ s - Real.sin θ • inwardUnitNormal γ s
  have hBd : ∀ θ : ℝ, HasDerivAt B (B' θ) θ := fun θ ↦ by
    have h1 := ((Real.hasDerivAt_sin θ).fun_neg).smul_const (deriv γ s)
    have h2 := (Real.hasDerivAt_cos θ).smul_const (inwardUnitNormal γ s)
    refine (h1.fun_add h2).congr_deriv ?_
    simp [B', neg_smul, sub_eq_add_neg]
  have hφ1_ev : (fun θ : ℝ ↦ ⟪A θ, B' θ⟫ + ⟪A' θ, B θ⟫) =ᶠ[𝓝 0] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hIoo_nhds] with θ hθ
    have hfd : HasDerivAt f (f' θ) θ := ((hf_cdAt θ hθ).differentiableAt (by simp)).hasDerivAt
    have hAd : HasDerivAt A (A' θ) θ := hasDerivAt_chordAvg_comp hγ s hfd
    have hprod := hAd.inner ℝ (hBd θ)
    have hev : (fun u : ℝ ↦ ⟪A u, B u⟫) =ᶠ[𝓝 θ] fun _ ↦ (0 : ℝ) := by
      filter_upwards [isOpen_Ioo.mem_nhds hθ] with u hu
      exact hh_eqn s u (abs_lt.mpr hu)
    have := (hprod.congr_of_eventuallyEq hev.symm).deriv
    rw [deriv_const] at this
    exact this.symm
  have hκ_pos := hγ.signedCurvature2D_pos s
  have hf0 : f 0 = 0 := hh_zero s
  have hf'0 : f' 0 = 2 / _root_.Dynamics.signedCurvature2D γ s := by
    have h0 : ⟪A 0, B' 0⟫ + ⟪A' 0, B 0⟫ = 0 := hφ1_ev.self_of_nhds
    simp only [A, A', B, B', hf0, mul_zero, add_zero, intervalIntegral.integral_const, sub_zero,
      one_smul, Real.cos_zero, Real.sin_zero, zero_smul, neg_smul, inner_neg_right,
      inner_deriv_self hγ s, deriv_deriv_eq_signedCurvature2D_smul_inwardUnitNormal hγ s,
      billiardRayNormal, neg_zero, zero_add, smul_smul, intervalIntegral.integral_smul_const,
      intervalIntegral.integral_mul_const, hint1, real_inner_smul_left,
      inner_inwardUnitNormal_self hγ s, mul_one] at h0
    field_simp [hκ_pos.ne']
    linarith
  refine ⟨hf'0, ?_⟩
  have hf'd : HasDerivAt f' (deriv f' 0) 0 := by
    have h1 : ContDiffOn ℝ (⊤ : ℕ∞) f' (Set.Ioo (-θ₂) θ₂) := by
      intro θ hθ
      have hfd := (hf_cdAt θ hθ).fderiv_right (m := (⊤ : ℕ∞)) (by simp)
      have heq : f' = fun u ↦ fderiv ℝ f u 1 := rfl
      rw [heq]
      exact (hfd.clm_apply contDiffAt_const).contDiffWithinAt
    exact ((h1.contDiffAt hIoo_nhds).differentiableAt (by simp)).hasDerivAt
  have hfd0 : HasDerivAt f (f' 0) 0 :=
    ((hf_cdAt 0 ⟨by linarith, hθ₂_pos⟩).differentiableAt (by simp)).hasDerivAt
  have hAd0 : HasDerivAt A (A' 0) 0 := hasDerivAt_chordAvg_comp hγ s hfd0
  have hB'd0 : HasDerivAt B' (-(inwardUnitNormal γ s)) 0 := by
    have h1 := ((Real.hasDerivAt_cos 0).fun_neg).smul_const (deriv γ s)
    have h2 := (Real.hasDerivAt_sin 0).smul_const (inwardUnitNormal γ s)
    refine (h1.fun_sub h2).congr_deriv ?_
    simp [Real.sin_zero, Real.cos_zero]
  have hA'd0 : HasDerivAt A'
      (deriv f' 0 • (∫ t in (0 : ℝ)..1, t • deriv (deriv γ) (s + t * f 0)) +
        f' 0 • (f' 0 • ∫ t in (0 : ℝ)..1, (t ^ 2) • deriv (deriv (deriv γ)) (s + t * f 0))) 0 := by
    have hc := hf'd.fun_smul ((hasDerivAt_chordAvg_deriv_right hγ s (f 0)).scomp 0 hfd0)
    refine hc.congr_deriv ?_
    exact add_comm _ _
  have htot := (hAd0.inner ℝ hB'd0).fun_add (hA'd0.inner ℝ (hBd 0))
  have hzero2 : (⟪A 0, -(inwardUnitNormal γ s)⟫ + ⟪A' 0, B' 0⟫) +
      (⟪A' 0, B' 0⟫ + ⟪deriv f' 0 • (∫ t in (0 : ℝ)..1, t • deriv (deriv γ) (s + t * f 0)) +
        f' 0 • (f' 0 • ∫ t in (0 : ℝ)..1, (t ^ 2) • deriv (deriv (deriv γ)) (s + t * f 0)),
        B 0⟫) = 0 := by
    have := (htot.congr_of_eventuallyEq hφ1_ev.symm).deriv
    rw [deriv_const] at this
    exact this.symm
  have hA0 : A 0 = deriv γ s := by simp [A, hf0]
  have hB0 : B 0 = inwardUnitNormal γ s := by simp [B, billiardRayNormal]
  have hB'0 : B' 0 = -(deriv γ s) := by simp [B']
  have hA'0 : A' 0 = inwardUnitNormal γ s := by
    simp only [A', hf0, mul_zero, add_zero,
      deriv_deriv_eq_signedCurvature2D_smul_inwardUnitNormal hγ s, smul_smul,
      intervalIntegral.integral_smul_const, intervalIntegral.integral_mul_const, hint1, hf'0]
    have h1 : 2 / _root_.Dynamics.signedCurvature2D γ s *
        (1 / 2 * _root_.Dynamics.signedCurvature2D γ s) = 1 := by
      field_simp [hκ_pos.ne']
    rw [h1, one_smul]
  rw [hA0, hB0, hB'0, hA'0, hf0] at hzero2
  have hint_d3 : ∫ t in (0 : ℝ)..1, (t ^ 2) • deriv (deriv (deriv γ)) s =
      (1 / 3 : ℝ) • deriv (deriv (deriv γ)) s := by
    rw [intervalIntegral.integral_smul_const, hint2]
  simp only [mul_zero, add_zero, hint_d3] at hzero2
  simp only [inner_neg_right, inner_deriv_inwardUnitNormal, inner_inwardUnitNormal_deriv, neg_zero,
    zero_add, deriv_deriv_eq_signedCurvature2D_smul_inwardUnitNormal hγ s,
    deriv_deriv_deriv_eq hγ s, intervalIntegral.integral_smul_const,
    intervalIntegral.integral_mul_const, hint1, smul_smul, smul_sub, inner_add_left,
    inner_sub_left, real_inner_smul_left, inner_inwardUnitNormal_self hγ s, mul_one, mul_zero,
    sub_zero, hf'0] at hzero2
  have hκ3 : (_root_.Dynamics.signedCurvature2D γ s) ^ 3 ≠ 0 := pow_ne_zero 3 hκ_pos.ne'
  field_simp [hκ_pos.ne', hκ3] at hzero2 ⊢
  linarith

private lemma sin_reflection_derivs_zero {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {L θ₂ : ℝ}
    {hfun : ℝ × ℝ → ℝ} (hγ : _root_.Dynamics.IsStrictlyConvexBilliardCurve γ L)
    (hθ₂_pos : 0 < θ₂)
    (hh_cd : ContDiffOn ℝ (⊤ : ℕ∞) hfun ((Set.univ : Set ℝ) ×ˢ Set.Ioo (-θ₂) θ₂))
    (hh_zero : ∀ s : ℝ, hfun (s, 0) = 0)
    (hh_d1 : ∀ s : ℝ, deriv (fun θ ↦ hfun (s, θ)) 0 = 2 / _root_.Dynamics.signedCurvature2D γ s)
    (hh_d2 : ∀ s : ℝ, deriv (deriv (fun θ ↦ hfun (s, θ))) 0 =
      -(8 / 3 : ℝ) * deriv (_root_.Dynamics.signedCurvature2D γ) s /
        (_root_.Dynamics.signedCurvature2D γ s) ^ 3) (s : ℝ) :
    deriv (fun θ : ℝ ↦ -(⟪inwardUnitNormal γ (s + hfun (s, θ)), billiardRayDir γ s θ⟫)) 0 = 1 ∧
    deriv (deriv (fun θ : ℝ ↦
      -(⟪inwardUnitNormal γ (s + hfun (s, θ)), billiardRayDir γ s θ⟫))) 0 =
      (4 / 3 : ℝ) * deriv (_root_.Dynamics.signedCurvature2D γ) s /
        (_root_.Dynamics.signedCurvature2D γ s) ^ 2 := by
  have hf_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun θ : ℝ ↦ hfun (s, θ)) (Set.Ioo (-θ₂) θ₂) :=
    hh_cd.comp (contDiffOn_const.prodMk contDiffOn_id) fun θ hθ ↦ ⟨trivial, hθ⟩
  have hIoo_nhds : Set.Ioo (-θ₂) θ₂ ∈ 𝓝 (0 : ℝ) := isOpen_Ioo.mem_nhds ⟨by linarith, hθ₂_pos⟩
  set f : ℝ → ℝ := fun θ ↦ hfun (s, θ)
  set f' : ℝ → ℝ := deriv f
  set A : ℝ → EuclideanSpace ℝ (Fin 2) := fun θ ↦ -(inwardUnitNormal γ (s + f θ))
  set B : ℝ → EuclideanSpace ℝ (Fin 2) := fun θ ↦ billiardRayDir γ s θ
  set A' : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun θ ↦ (f' θ * _root_.Dynamics.signedCurvature2D γ (s + f θ)) • deriv γ (s + f θ)
  set B' : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun θ ↦ -(Real.sin θ) • deriv γ s + Real.cos θ • inwardUnitNormal γ s
  have hAd_all : ∀ θ ∈ Set.Ioo (-θ₂) θ₂, HasDerivAt A (A' θ) θ := by
    intro θ hθ
    have hfd : HasDerivAt f (f' θ) θ :=
      ((hf_cd.contDiffAt (isOpen_Ioo.mem_nhds hθ)).differentiableAt (by simp)).hasDerivAt
    have hNd : HasDerivAt (inwardUnitNormal γ)
        (-(_root_.Dynamics.signedCurvature2D γ (s + f θ)) • deriv γ (s + f θ)) (s + f θ) := by
      rw [← deriv_inwardUnitNormal_eq_neg_signedCurvature2D_smul_deriv hγ (s + f θ)]
      exact ((contDiff_inwardUnitNormal hγ).differentiable (by simp) (s + f θ)).hasDerivAt
    have hc := (hNd.scomp θ (hfd.const_add s)).fun_neg
    refine hc.congr_deriv ?_
    simp only [A', smul_smul, neg_smul, smul_neg, neg_neg]
  have hBd_all : ∀ θ : ℝ, HasDerivAt B (B' θ) θ := fun θ ↦ by
    have h1 := (Real.hasDerivAt_cos θ).smul_const (deriv γ s)
    have h2 := (Real.hasDerivAt_sin θ).smul_const (inwardUnitNormal γ s)
    refine (h1.fun_add h2).congr_deriv ?_
    simp [B']
  have hsin_eq : (fun θ : ℝ ↦ -(⟪inwardUnitNormal γ (s + hfun (s, θ)), billiardRayDir γ s θ⟫)) =
      fun θ ↦ ⟪A θ, B θ⟫ := by
    ext θ; simp [A, B, f, inner_neg_left]
  have hderiv_all : ∀ θ ∈ Set.Ioo (-θ₂) θ₂,
      HasDerivAt (fun u ↦ -(⟪inwardUnitNormal γ (s + hfun (s, u)), billiardRayDir γ s u⟫))
        (⟪A θ, B' θ⟫ + ⟪A' θ, B θ⟫) θ := by
    intro θ hθ
    rw [hsin_eq]
    exact (hAd_all θ hθ).inner ℝ (hBd_all θ)
  have hf0 : f 0 = 0 := hh_zero s
  have hf'0 : f' 0 = 2 / _root_.Dynamics.signedCurvature2D γ s := hh_d1 s
  have hf''0 : deriv f' 0 = -(8 / 3 : ℝ) * deriv (_root_.Dynamics.signedCurvature2D γ) s /
      (_root_.Dynamics.signedCurvature2D γ s) ^ 3 := hh_d2 s
  have hκ_pos := hγ.signedCurvature2D_pos s
  have hd1 : deriv (fun θ ↦ -(⟪inwardUnitNormal γ (s + hfun (s, θ)), billiardRayDir γ s θ⟫)) 0 =
      1 := by
    rw [(hderiv_all 0 ⟨by linarith, hθ₂_pos⟩).deriv]
    simp only [A, B, A', B', hf0, add_zero, Real.sin_zero, neg_zero, zero_smul, Real.cos_zero,
      one_smul, zero_add, billiardRayDir, inner_neg_left,
      inner_inwardUnitNormal_self hγ s, real_inner_smul_left, inner_deriv_self hγ s, mul_one, hf'0]
    field_simp [hκ_pos.ne']
    ring
  refine ⟨hd1, ?_⟩
  have hev_d1 :
      deriv (fun u ↦ -(⟪inwardUnitNormal γ (s + hfun (s, u)), billiardRayDir γ s u⟫)) =ᶠ[𝓝 0]
        fun θ ↦ ⟪A θ, B' θ⟫ + ⟪A' θ, B θ⟫ := by
    filter_upwards [hIoo_nhds] with θ hθ
    exact (hderiv_all θ hθ).deriv
  have hB'd0 : HasDerivAt B' (-(deriv γ s)) 0 := by
    have h1 := ((Real.hasDerivAt_sin 0).fun_neg).smul_const (deriv γ s)
    have h2 := (Real.hasDerivAt_cos 0).smul_const (inwardUnitNormal γ s)
    refine (h1.fun_add h2).congr_deriv ?_
    simp [Real.cos_zero, Real.sin_zero]
  have hfd0 : HasDerivAt f (f' 0) 0 :=
    ((hf_cd.contDiffAt hIoo_nhds).differentiableAt (by simp)).hasDerivAt
  have hf'd0 : HasDerivAt f' (deriv f' 0) 0 := by
    have hcd1 : ContDiffOn ℝ (⊤ : ℕ∞) f' (Set.Ioo (-θ₂) θ₂) := by
      intro θ hθ
      have hcd := (hf_cd.contDiffAt (isOpen_Ioo.mem_nhds hθ)).fderiv_right (m := (⊤ : ℕ∞)) (by simp)
      have heq : f' = fun u ↦ fderiv ℝ f u 1 := rfl
      rw [heq]
      exact (hcd.clm_apply contDiffAt_const).contDiffWithinAt
    exact ((hcd1.contDiffAt hIoo_nhds).differentiableAt (by simp)).hasDerivAt
  have hκd0 : HasDerivAt (fun θ ↦ _root_.Dynamics.signedCurvature2D γ (s + f θ))
      (deriv (_root_.Dynamics.signedCurvature2D γ) s * f' 0) 0 := by
    have h1 := ((contDiff_signedCurvature2D hγ).differentiable (by simp) (s + f 0)).hasDerivAt
    have hc := h1.comp 0 (hfd0.const_add s)
    refine hc.congr_deriv ?_
    simp [hf0]
  have hTd0 : HasDerivAt (fun θ ↦ deriv γ (s + f θ))
      (f' 0 • (_root_.Dynamics.signedCurvature2D γ s • inwardUnitNormal γ s)) 0 := by
    have h1 := ((contDiff_deriv_of_contDiff_top hγ.contDiff_curve).differentiable
      (by simp) (s + f 0)).hasDerivAt
    rw [deriv_deriv_eq_signedCurvature2D_smul_inwardUnitNormal hγ] at h1
    have hc := h1.scomp 0 (hfd0.const_add s)
    refine hc.congr_deriv ?_
    simp [hf0]
  have hA'd0 : HasDerivAt A'
      ((deriv f' 0 * _root_.Dynamics.signedCurvature2D γ s +
        f' 0 * (deriv (_root_.Dynamics.signedCurvature2D γ) s * f' 0)) • deriv γ s +
        (f' 0 * _root_.Dynamics.signedCurvature2D γ s) •
          (f' 0 • (_root_.Dynamics.signedCurvature2D γ s • inwardUnitNormal γ s))) 0 := by
    have hc := (hf'd0.fun_mul hκd0).fun_smul hTd0
    refine hc.congr_deriv ?_
    simp [hf0, add_comm]
  have htot := ((hAd_all 0 ⟨by linarith, hθ₂_pos⟩).inner ℝ hB'd0).fun_add
    (hA'd0.inner ℝ (hBd_all 0))
  rw [(htot.congr_of_eventuallyEq hev_d1).deriv]
  simp only [A, B, A', B', hf0, add_zero, billiardRayDir, Real.sin_zero, neg_zero, zero_smul,
    Real.cos_zero, one_smul, zero_add, inner_neg_left, inner_neg_right,
    inner_inwardUnitNormal_deriv, inner_deriv_inwardUnitNormal, inner_add_left,
    real_inner_smul_left, inner_deriv_self hγ s, mul_one, mul_zero, hf'0, hf''0]
  have hκ2 : (_root_.Dynamics.signedCurvature2D γ s) ^ 2 ≠ 0 := pow_ne_zero 2 hκ_pos.ne'
  have hκ3 : (_root_.Dynamics.signedCurvature2D γ s) ^ 3 ≠ 0 := pow_ne_zero 3 hκ_pos.ne'
  field_simp [hκ_pos.ne', hκ2, hκ3]
  ring

private lemma billiard_collision_pair_of_chord_zero {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {L : ℝ}
    (hγ : _root_.Dynamics.IsStrictlyConvexBilliardCurve γ L) {s θ h θ' : ℝ}
    (hθ_pos : 0 < θ) (hθ_lt : θ < Real.pi / 2)
    (hh_pos : 0 < h) (hh_lt : h < L / 2)
    (hθ'_pos : 0 < θ') (hθ'_lt : θ' < Real.pi / 2)
    (heqn : billiardChordEqn γ ((s, θ), h) = 0)
    (hsin : Real.sin θ' = -(⟪inwardUnitNormal γ (s + h), billiardRayDir γ s θ⟫))
    (hc1 : 0 < ⟪deriv γ (s + h), billiardRayDir γ s θ⟫)
    (hc2 : 0 < ⟪∫ t in (0 : ℝ)..1, deriv γ (s + t * h), billiardRayDir γ s θ⟫) :
    _root_.Dynamics.IsBilliardCollisionPair γ s θ (s + h) θ' := by
  have hne : γ s ≠ γ (s + h) :=
    ne_of_pos_lt_period hγ hh_pos (lt_trans hh_lt (by linarith [hγ.period_pos]))
  have horth_ray : ⟪γ (s + h) - γ s, billiardRayNormal γ s θ⟫ = 0 := by
    rw [← mul_billiardChordEqn hγ, heqn, mul_zero]
  have hdir_norm : ‖billiardRayDir γ s θ‖ = 1 := by
    have hsq : ⟪billiardRayDir γ s θ, billiardRayDir γ s θ⟫ = 1 := by
      simp only [billiardRayDir, inner_add_left, inner_add_right, real_inner_smul_left,
        real_inner_smul_right, inner_deriv_self hγ s, inner_inwardUnitNormal_self hγ s,
        inner_deriv_inwardUnitNormal, inner_inwardUnitNormal_deriv]
      linear_combination Real.sin_sq_add_cos_sq θ
    rw [real_inner_self_eq_norm_sq] at hsq
    nlinarith [norm_nonneg (billiardRayDir γ s θ)]
  have hchord_expand : γ (s + h) - γ s =
      ⟪γ (s + h) - γ s, billiardRayDir γ s θ⟫ • billiardRayDir γ s θ := by
    set w := γ (s + h) - γ s
    have h1 := orthonormal_expand_2D hγ s w
    have hT : deriv γ s = Real.cos θ • billiardRayDir γ s θ -
        Real.sin θ • billiardRayNormal γ s θ := by
      simp only [billiardRayDir, billiardRayNormal, smul_add, smul_smul]
      ext i
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul]
        linear_combination -((deriv γ s).ofLp 0) * Real.sin_sq_add_cos_sq θ
      · simp only [Fin.mk_one, Fin.isValue, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul]
        linear_combination -((deriv γ s).ofLp 1) * Real.sin_sq_add_cos_sq θ
    have hN : inwardUnitNormal γ s = Real.sin θ • billiardRayDir γ s θ +
        Real.cos θ • billiardRayNormal γ s θ := by
      simp only [billiardRayDir, billiardRayNormal, smul_add, smul_smul]
      ext i
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        linear_combination -((inwardUnitNormal γ s).ofLp 0) * Real.sin_sq_add_cos_sq θ
      · simp only [Fin.mk_one, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        linear_combination -((inwardUnitNormal γ s).ofLp 1) * Real.sin_sq_add_cos_sq θ
    have hT_dot : ⟪w, deriv γ s⟫ = Real.cos θ * ⟪w, billiardRayDir γ s θ⟫ := by
      rw [hT, inner_sub_right, real_inner_smul_right, real_inner_smul_right, horth_ray, mul_zero,
        sub_zero]
    have hN_dot : ⟪w, inwardUnitNormal γ s⟫ = Real.sin θ * ⟪w, billiardRayDir γ s θ⟫ := by
      rw [hN, inner_add_right, real_inner_smul_right, real_inner_smul_right, horth_ray, mul_zero,
        add_zero]
    rw [hT_dot, hN_dot] at h1
    conv_lhs => rw [h1]
    rw [billiardRayDir, smul_add, smul_smul, smul_smul]
    congr 1 <;> rw [mul_comm]
  have hcoeff_pos : 0 < ⟪γ (s + h) - γ s, billiardRayDir γ s θ⟫ := by
    rw [← smul_chordAvg_eq_sub hγ s h, real_inner_smul_left]
    exact mul_pos hh_pos hc2
  have hchord_eq : _root_.Dynamics.billiardUnitChord γ s (s + h) = billiardRayDir γ s θ := by
    rw [_root_.Dynamics.billiardUnitChord_apply, hchord_expand, norm_smul, hdir_norm, mul_one,
      Real.norm_eq_abs, abs_of_pos hcoeff_pos, smul_smul, inv_mul_cancel₀ hcoeff_pos.ne', one_smul]
  refine ⟨⟨hθ_pos, lt_trans hθ_lt (by linarith [Real.pi_pos])⟩,
    ⟨hθ'_pos, lt_trans hθ'_lt (by linarith [Real.pi_pos])⟩, hne, ?_, ?_⟩
  · rw [hchord_eq, billiardRayDir, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      inner_deriv_self hγ s, inner_deriv_inwardUnitNormal]
    ring
  · rw [hchord_eq]
    have hcos_pos : 0 < Real.cos θ' :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ'_lt⟩
    have hpyth : ⟪deriv γ (s + h), billiardRayDir γ s θ⟫ ^ 2 + Real.sin θ' ^ 2 = 1 := by
      have hexp := orthonormal_expand_2D hγ (s + h) (billiardRayDir γ s θ)
      have hsq : ⟪billiardRayDir γ s θ, billiardRayDir γ s θ⟫ = 1 := by
        rw [real_inner_self_eq_norm_sq, hdir_norm, one_pow]
      conv_lhs at hsq => rw [hexp]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        inner_deriv_self hγ _, inner_inwardUnitNormal_self hγ _,
        inner_deriv_inwardUnitNormal, inner_inwardUnitNormal_deriv] at hsq
      rw [real_inner_comm (deriv γ (s + h)) (billiardRayDir γ s θ),
        real_inner_comm (inwardUnitNormal γ (s + h)) (billiardRayDir γ s θ)] at hsq
      rw [hsin, neg_sq]
      nlinarith
    have hsq_eq : ⟪deriv γ (s + h), billiardRayDir γ s θ⟫ ^ 2 = Real.cos θ' ^ 2 := by
      linear_combination hpyth - Real.sin_sq_add_cos_sq θ'
    nlinarith

/-! ### Main smooth near-boundary billiard map theorem -/

/-- **Smooth near-boundary billiard ball map and grazing-angle expansion.** For every strictly
convex `C^∞` planar billiard curve `γ` of period `L > 0`, there exist `θ₀ ∈ (0, π / 2)` and
`L`-periodic smooth functions `h, θ' : ℝ × ℝ → ℝ` on `ℝ × (-θ₀, θ₀)` representing the next
collision increment `s' = s + h(s, θ)` and reflection angle `θ'(s, θ)`, with exact first- and
second-order `θ`-derivatives at `θ = 0` and full specular collision verification on `(0, θ₀)`. -/
theorem exists_smooth_billiard_map {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {L : ℝ}
    (hγ : _root_.Dynamics.IsStrictlyConvexBilliardCurve γ L) :
    ∃ (θ₀ : ℝ) (h θ' : ℝ × ℝ → ℝ),
      0 < θ₀ ∧ θ₀ < Real.pi / 2 ∧
      ContDiffOn ℝ (⊤ : ℕ∞) h ((Set.univ : Set ℝ) ×ˢ Set.Ioo (-θ₀) θ₀) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) θ' ((Set.univ : Set ℝ) ×ˢ Set.Ioo (-θ₀) θ₀) ∧
      (∀ s θ : ℝ, h (s + L, θ) = h (s, θ)) ∧
      (∀ s θ : ℝ, θ' (s + L, θ) = θ' (s, θ)) ∧
      (∀ s : ℝ, h (s, 0) = 0 ∧ θ' (s, 0) = 0) ∧
      (∀ s : ℝ,
        deriv (fun θ : ℝ ↦ h (s, θ)) 0 = 2 / _root_.Dynamics.signedCurvature2D γ s ∧
        deriv (deriv (fun θ : ℝ ↦ h (s, θ))) 0 =
          -(8 / 3 : ℝ) * deriv (_root_.Dynamics.signedCurvature2D γ) s /
            (_root_.Dynamics.signedCurvature2D γ s) ^ 3) ∧
      (∀ s : ℝ,
        deriv (fun θ : ℝ ↦ θ' (s, θ)) 0 = 1 ∧
        deriv (deriv (fun θ : ℝ ↦ θ' (s, θ))) 0 =
          (4 / 3 : ℝ) * deriv (_root_.Dynamics.signedCurvature2D γ) s /
            (_root_.Dynamics.signedCurvature2D γ s) ^ 2) ∧
      ∀ s : ℝ, ∀ θ ∈ Set.Ioo 0 θ₀,
        0 < h (s, θ) ∧ h (s, θ) < L / 2 ∧
        0 < θ' (s, θ) ∧ θ' (s, θ) < Real.pi / 2 ∧
        _root_.Dynamics.IsBilliardCollisionPair γ s θ (s + h (s, θ)) (θ' (s, θ)) := by
  obtain ⟨θ₂, ρ₀, hfun, hθ₂_pos, hθ₂_le, hρ₀_pos, hρ₀_lt_L, hh_cd, hh_per, hh_zero, hh_spec⟩ :=
    exists_smooth_chord_increment hγ
  have hh_derivs := fun s ↦ chord_increment_derivs_zero hγ hθ₂_pos hh_cd hh_zero
    (fun s θ hθ ↦ (hh_spec s θ hθ).2) s
  let sinθ' : ℝ × ℝ → ℝ := fun p ↦ -(⟪inwardUnitNormal γ (p.1 + hfun p), billiardRayDir γ p.1 p.2⟫)
  let θ'fun : ℝ × ℝ → ℝ := fun p ↦ Real.arcsin (sinθ' p)
  have hsinθ'_cd : ContDiffOn ℝ (⊤ : ℕ∞) sinθ' ((Set.univ : Set ℝ) ×ˢ Set.Ioo (-θ₂) θ₂) := by
    have hN := (contDiff_inwardUnitNormal hγ).contDiffOn.comp
      (contDiffOn_fst.add hh_cd) (Set.mapsTo_univ _ _)
    exact (hN.inner ℝ (contDiff_billiardRayDir hγ).contDiffOn).neg
  have hsinθ'_zero : ∀ s : ℝ, sinθ' (s, 0) = 0 := fun s ↦ by
    simp [sinθ', hh_zero s, billiardRayDir, inner_inwardUnitNormal_deriv]
  have hsinθ'_per : ∀ s θ : ℝ, sinθ' (s + L, θ) = sinθ' (s, θ) := by
    intro s θ
    simp only [sinθ', hh_per s θ, billiardRayDir]
    have harg : s + L + hfun (s, θ) = (s + hfun (s, θ)) + L := by ring
    rw [harg, periodic_inwardUnitNormal hγ, hγ.periodic.deriv, periodic_inwardUnitNormal hγ]
  have hsinθ'_derivs := fun s ↦ sin_reflection_derivs_zero hγ hθ₂_pos hh_cd hh_zero
    (fun t ↦ (hh_derivs t).1) (fun t ↦ (hh_derivs t).2) s
  let c1 : ℝ × ℝ → ℝ := fun p ↦ ⟪deriv γ (p.1 + hfun p), billiardRayDir γ p.1 p.2⟫
  let c2 : ℝ × ℝ → ℝ := fun p ↦
    ⟪∫ t in (0 : ℝ)..1, deriv γ (p.1 + t * hfun p), billiardRayDir γ p.1 p.2⟫
  let dh_θ : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ hfun p (0, 1)
  let dsin_θ : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ sinθ' p (0, 1)
  have hopen_strip : IsOpen ((Set.univ : Set ℝ) ×ˢ Set.Ioo (-θ₂) θ₂) :=
    isOpen_univ.prod isOpen_Ioo
  have hcont_c1 : ContinuousOn c1 ((Set.univ : Set ℝ) ×ˢ Set.Ioo (-θ₂) θ₂) :=
    (((contDiff_deriv_of_contDiff_top hγ.contDiff_curve).contDiffOn.comp
      (contDiffOn_fst.add hh_cd) (Set.mapsTo_univ _ _)).inner ℝ
      (contDiff_billiardRayDir hγ).contDiffOn).continuousOn
  have hcont_c2 : ContinuousOn c2 ((Set.univ : Set ℝ) ×ˢ Set.Ioo (-θ₂) θ₂) :=
    (((contDiff_chordAvg hγ).contDiffOn.comp
      (contDiffOn_fst.prodMk hh_cd) (Set.mapsTo_univ _ _)).inner ℝ
      (contDiff_billiardRayDir hγ).contDiffOn).continuousOn
  have hcont_dh : ContinuousOn dh_θ ((Set.univ : Set ℝ) ×ˢ Set.Ioo (-θ₂) θ₂) := fun p hp ↦
    (((hh_cd.contDiffAt (hopen_strip.mem_nhds hp)).fderiv_right (m := 0) (by simp)).continuousAt
      |>.clm_apply continuousAt_const).continuousWithinAt
  have hcont_dsin : ContinuousOn dsin_θ ((Set.univ : Set ℝ) ×ˢ Set.Ioo (-θ₂) θ₂) := fun p hp ↦
    (((hsinθ'_cd.contDiffAt (hopen_strip.mem_nhds hp)).fderiv_right (m := 0) (by simp)).continuousAt
      |>.clm_apply continuousAt_const).continuousWithinAt
  have mkOpen : ∀ {g : ℝ × ℝ → ℝ} {V : Set ℝ}, IsOpen V →
      ContinuousOn g ((Set.univ : Set ℝ) ×ˢ Set.Ioo (-θ₂) θ₂) →
      IsOpen {p ∈ (Set.univ : Set ℝ) ×ˢ Set.Ioo (-θ₂) θ₂ | g p ∈ V} :=
    fun hV hg ↦ hg.isOpen_inter_preimage hopen_strip hV
  have hopen_geom : IsOpen {p : ℝ × ℝ |
      p ∈ (Set.univ : Set ℝ) ×ˢ Set.Ioo (-θ₂) θ₂ ∧
      |sinθ' p| < 1 / 2 ∧ 0 < c1 p ∧ 0 < c2 p ∧ 0 < dh_θ p ∧ 0 < dsin_θ p} := by
    have heq : {p : ℝ × ℝ | p ∈ (Set.univ : Set ℝ) ×ˢ Set.Ioo (-θ₂) θ₂ ∧
        |sinθ' p| < 1 / 2 ∧ 0 < c1 p ∧ 0 < c2 p ∧ 0 < dh_θ p ∧ 0 < dsin_θ p} =
        {p ∈ (Set.univ : Set ℝ) ×ˢ Set.Ioo (-θ₂) θ₂ | |sinθ' p| ∈ Set.Iio (1 / 2 : ℝ)} ∩
        {p ∈ (Set.univ : Set ℝ) ×ˢ Set.Ioo (-θ₂) θ₂ | c1 p ∈ Set.Ioi (0 : ℝ)} ∩
        {p ∈ (Set.univ : Set ℝ) ×ˢ Set.Ioo (-θ₂) θ₂ | c2 p ∈ Set.Ioi (0 : ℝ)} ∩
        {p ∈ (Set.univ : Set ℝ) ×ˢ Set.Ioo (-θ₂) θ₂ | dh_θ p ∈ Set.Ioi (0 : ℝ)} ∩
        {p ∈ (Set.univ : Set ℝ) ×ˢ Set.Ioo (-θ₂) θ₂ | dsin_θ p ∈ Set.Ioi (0 : ℝ)} := by
      ext p; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioi]; tauto
    rw [heq]
    exact ((((mkOpen isOpen_Iio (continuous_abs.comp_continuousOn hsinθ'_cd.continuousOn)).inter
      (mkOpen isOpen_Ioi hcont_c1)).inter (mkOpen isOpen_Ioi hcont_c2)).inter
      (mkOpen isOpen_Ioi hcont_dh)).inter (mkOpen isOpen_Ioi hcont_dsin)
  have hdh_eq : ∀ s θ : ℝ, |θ| < θ₂ → dh_θ (s, θ) = deriv (fun u ↦ hfun (s, u)) θ := by
    intro s θ hθ
    have hmem : (s, θ) ∈ (Set.univ : Set ℝ) ×ˢ Set.Ioo (-θ₂) θ₂ := ⟨trivial, abs_lt.mp hθ⟩
    have hfd := ((hh_cd.contDiffAt (hopen_strip.mem_nhds hmem)).differentiableAt
      (by simp)).hasFDerivAt
    simpa [dh_θ, Function.comp_def] using
      (hfd.comp_hasDerivAt θ (hasDerivAt_prod_snd s θ)).deriv.symm
  have hdsin_eq : ∀ s θ : ℝ, |θ| < θ₂ → dsin_θ (s, θ) = deriv (fun u ↦ sinθ' (s, u)) θ := by
    intro s θ hθ
    have hmem : (s, θ) ∈ (Set.univ : Set ℝ) ×ˢ Set.Ioo (-θ₂) θ₂ := ⟨trivial, abs_lt.mp hθ⟩
    have hfd := ((hsinθ'_cd.contDiffAt (hopen_strip.mem_nhds hmem)).differentiableAt
      (by simp)).hasFDerivAt
    simpa [dsin_θ, Function.comp_def] using
      (hfd.comp_hasDerivAt θ (hasDerivAt_prod_snd s θ)).deriv.symm
  have htube_geom : Set.Icc (0 : ℝ) L ×ˢ ({(0 : ℝ)} : Set ℝ) ⊆
      {p : ℝ × ℝ | p ∈ (Set.univ : Set ℝ) ×ˢ Set.Ioo (-θ₂) θ₂ ∧
        |sinθ' p| < 1 / 2 ∧ 0 < c1 p ∧ 0 < c2 p ∧ 0 < dh_θ p ∧ 0 < dsin_θ p} := by
    rintro ⟨s, θ⟩ ⟨_, hθ⟩
    simp only [Set.mem_singleton_iff] at hθ
    subst hθ
    refine ⟨⟨trivial, by linarith, hθ₂_pos⟩, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hsinθ'_zero s, abs_zero]; norm_num
    · simp only [c1, hh_zero s, add_zero, billiardRayDir, Real.cos_zero, Real.sin_zero, one_smul,
        zero_smul, inner_deriv_self hγ s]
      exact zero_lt_one
    · simp only [c2, hh_zero s, mul_zero, add_zero, intervalIntegral.integral_const, sub_zero,
        one_smul, billiardRayDir, Real.cos_zero, Real.sin_zero, zero_smul, inner_deriv_self hγ s]
      exact zero_lt_one
    · rw [hdh_eq s 0 (by simpa using hθ₂_pos), (hh_derivs s).1]
      exact div_pos two_pos (hγ.signedCurvature2D_pos s)
    · rw [hdsin_eq s 0 (by simpa using hθ₂_pos), (hsinθ'_derivs s).1]
      exact zero_lt_one
  obtain ⟨U₃, V₃, _, hV₃, hIcc_U₃, h0_V₃, hUV₃⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_singleton hopen_geom htube_geom
  obtain ⟨θ₃, hθ₃_pos, hθ₃_sub⟩ := Metric.isOpen_iff.mp hV₃ 0 (h0_V₃ rfl)
  set θ₀ : ℝ := min θ₃ θ₂
  have hθ₀_pos : 0 < θ₀ := lt_min hθ₃_pos hθ₂_pos
  have hθ₀_le : θ₀ ≤ θ₂ := min_le_right _ _
  have hθ₀_lt_pi2 : θ₀ < Real.pi / 2 := by linarith [Real.pi_pos]
  have hgeom_all : ∀ s θ : ℝ, |θ| < θ₀ →
      |sinθ' (s, θ)| < 1 / 2 ∧ 0 < c1 (s, θ) ∧ 0 < c2 (s, θ) ∧
      0 < deriv (fun u ↦ hfun (s, u)) θ ∧ 0 < deriv (fun u ↦ sinθ' (s, u)) θ := by
    intro s θ hθ
    obtain ⟨k, hk⟩ := exists_periodic_shift_mem_Icc hγ.period_pos s
    set r : ℝ := s - (k : ℝ) * L
    have hk' : r ∈ Set.Icc (0 : ℝ) L := hk
    have hs_eq : s = r + (k : ℝ) * L := by dsimp only [r]; ring
    have hmem : (r, θ) ∈ U₃ ×ˢ V₃ := ⟨hIcc_U₃ hk', hθ₃_sub <| by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero]
      exact lt_of_lt_of_le hθ (min_le_left _ _)⟩
    have hG := hUV₃ hmem
    have hθ_lt₂ : |θ| < θ₂ := lt_of_lt_of_le hθ hθ₀_le
    have hper_h : ∀ u, hfun (s, u) = hfun (r, u) := fun u ↦ by
      rw [hs_eq]
      have hp : Function.Periodic (fun t ↦ hfun (t, u)) L := fun t ↦ hh_per t u
      simpa [zsmul_eq_mul] using hp.int_mul k r
    have hper_sin : ∀ u, sinθ' (s, u) = sinθ' (r, u) := fun u ↦ by
      rw [hs_eq]
      have hp : Function.Periodic (fun t ↦ sinθ' (t, u)) L := fun t ↦ hsinθ'_per t u
      simpa [zsmul_eq_mul] using hp.int_mul k r
    have hper_c1 : c1 (s, θ) = c1 (r, θ) := by
      simp only [c1, hper_h θ, billiardRayDir]
      have harg : s + hfun (r, θ) = (r + hfun (r, θ)) + (k : ℝ) * L := by rw [hs_eq]; ring
      rw [harg, hs_eq]
      have hd1 := hγ.periodic.deriv
      have hn1 := periodic_inwardUnitNormal hγ
      simpa [zsmul_eq_mul] using congrArg₂ (inner ℝ) (hd1.int_mul k (r + hfun (r, θ)))
        (congrArg₂ (· + ·) (congrArg (Real.cos θ • ·) (hd1.int_mul k r))
          (congrArg (Real.sin θ • ·) (hn1.int_mul k r)))
    have hper_c2 : c2 (s, θ) = c2 (r, θ) := by
      simp only [c2, hper_h θ, billiardRayDir]
      have hd1 := hγ.periodic.deriv
      have hn1 := periodic_inwardUnitNormal hγ
      have hint_eq : ∫ t in (0 : ℝ)..1, deriv γ (s + t * hfun (r, θ)) =
          ∫ t in (0 : ℝ)..1, deriv γ (r + t * hfun (r, θ)) := by
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        have harg : s + t * hfun (r, θ) = (r + t * hfun (r, θ)) + (k : ℝ) * L := by
          rw [hs_eq]; ring
        rw [harg]
        simpa [zsmul_eq_mul] using hd1.int_mul k (r + t * hfun (r, θ))
      rw [hint_eq, hs_eq]
      simpa [zsmul_eq_mul] using congrArg (inner ℝ _)
        (congrArg₂ (· + ·) (congrArg (Real.cos θ • ·) (hd1.int_mul k r))
          (congrArg (Real.sin θ • ·) (hn1.int_mul k r)))
    refine ⟨by rw [hper_sin]; exact hG.2.1, by rw [hper_c1]; exact hG.2.2.1,
      by rw [hper_c2]; exact hG.2.2.2.1, ?_, ?_⟩
    · have : (fun u ↦ hfun (s, u)) = (fun u ↦ hfun (r, u)) := funext hper_h
      rw [this, ← hdh_eq r θ hθ_lt₂]; exact hG.2.2.2.2.1
    · have : (fun u ↦ sinθ' (s, u)) = (fun u ↦ sinθ' (r, u)) := funext hper_sin
      rw [this, ← hdsin_eq r θ hθ_lt₂]; exact hG.2.2.2.2.2
  have hsub_strip : (Set.univ : Set ℝ) ×ˢ Set.Ioo (-θ₀) θ₀ ⊆
      (Set.univ : Set ℝ) ×ˢ Set.Ioo (-θ₂) θ₂ :=
    Set.prod_mono Subset.rfl (Set.Ioo_subset_Ioo (neg_le_neg hθ₀_le) hθ₀_le)
  have hθ'_cd : ContDiffOn ℝ (⊤ : ℕ∞) θ'fun ((Set.univ : Set ℝ) ×ˢ Set.Ioo (-θ₀) θ₀) := by
    intro p hp
    have hsin_lt := (hgeom_all p.1 p.2 (abs_lt.mpr hp.2)).1
    exact (Real.contDiffAt_arcsin (by linarith [(abs_lt.mp hsin_lt).1])
      (by linarith [(abs_lt.mp hsin_lt).2])).comp_contDiffWithinAt p
      ((hsinθ'_cd.mono hsub_strip) p hp)
  have hθ'_derivs : ∀ s : ℝ,
      deriv (fun θ : ℝ ↦ θ'fun (s, θ)) 0 = 1 ∧
      deriv (deriv (fun θ : ℝ ↦ θ'fun (s, θ))) 0 =
        (4 / 3 : ℝ) * deriv (_root_.Dynamics.signedCurvature2D γ) s /
          (_root_.Dynamics.signedCurvature2D γ s) ^ 2 := by
    intro s
    set g : ℝ → ℝ := fun θ ↦ sinθ' (s, θ)
    have hg_cd : ContDiffOn ℝ (⊤ : ℕ∞) g (Set.Ioo (-θ₀) θ₀) :=
      (hsinθ'_cd.mono hsub_strip).comp (contDiffOn_const.prodMk contDiffOn_id) fun θ hθ ↦
        ⟨trivial, hθ⟩
    have hg0 : g 0 = 0 := hsinθ'_zero s
    have hIoo0 : Set.Ioo (-θ₀) θ₀ ∈ 𝓝 (0 : ℝ) := isOpen_Ioo.mem_nhds ⟨by linarith, hθ₀_pos⟩
    have hd_all : ∀ θ ∈ Set.Ioo (-θ₀) θ₀,
        HasDerivAt (fun u ↦ θ'fun (s, u)) ((√(1 - g θ ^ 2))⁻¹ * deriv g θ) θ := by
      intro θ hθ
      have hlt := (hgeom_all s θ (abs_lt.mpr hθ)).1
      have harcsin := Real.hasDerivAt_arcsin (x := g θ) (by linarith [(abs_lt.mp hlt).1])
        (by linarith [(abs_lt.mp hlt).2])
      have hgd :=
        ((hg_cd.contDiffAt (isOpen_Ioo.mem_nhds hθ)).differentiableAt (by simp)).hasDerivAt
      simpa [θ'fun, g, Function.comp_def, div_eq_inv_mul] using harcsin.comp θ hgd
    refine ⟨by rw [(hd_all 0 ⟨by linarith, hθ₀_pos⟩).deriv, hg0, (hsinθ'_derivs s).1]; simp, ?_⟩
    have hev : deriv (fun u ↦ θ'fun (s, u)) =ᶠ[𝓝 0]
        fun θ ↦ (√(1 - g θ ^ 2))⁻¹ * deriv g θ := by
      filter_upwards [hIoo0] with θ hθ
      exact (hd_all θ hθ).deriv
    have hsq : HasDerivAt (fun θ ↦ 1 - g θ ^ 2) 0 0 := by
      have hgd0 := ((hg_cd.contDiffAt hIoo0).differentiableAt (by simp)).hasDerivAt
      simpa [hg0] using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub (hgd0.pow 2)
    have hsqrt : HasDerivAt (fun θ ↦ (√(1 - g θ ^ 2))⁻¹) 0 0 := by
      have hs1 : HasDerivAt (fun θ ↦ √(1 - g θ ^ 2)) 0 0 := by
        simpa [Function.comp_def] using
          (Real.hasDerivAt_sqrt (by rw [hg0]; norm_num : (1 : ℝ) - g 0 ^ 2 ≠ 0)).comp 0 hsq
      have hs2 := hs1.fun_inv (by rw [hg0]; norm_num : √(1 - g 0 ^ 2) ≠ 0)
      refine hs2.congr_deriv ?_
      simp
    have hdg0 : HasDerivAt (deriv g) (deriv (deriv g) 0) 0 := by
      have hcd1 : ContDiffOn ℝ (⊤ : ℕ∞) (deriv g) (Set.Ioo (-θ₀) θ₀) := by
        intro θ hθ
        have hcd :=
          (hg_cd.contDiffAt (isOpen_Ioo.mem_nhds hθ)).fderiv_right (m := (⊤ : ℕ∞)) (by simp)
        have heq : deriv g = fun u ↦ fderiv ℝ g u 1 := rfl
        rw [heq]
        exact (hcd.clm_apply contDiffAt_const).contDiffWithinAt
      exact ((hcd1.contDiffAt hIoo0).differentiableAt (by simp)).hasDerivAt
    rw [((hsqrt.fun_mul hdg0).congr_of_eventuallyEq hev).deriv, hg0, (hsinθ'_derivs s).2]
    simp
  refine ⟨θ₀, hfun, θ'fun, hθ₀_pos, hθ₀_lt_pi2, hh_cd.mono hsub_strip, hθ'_cd,
    hh_per, fun s θ ↦ by simp [θ'fun, hsinθ'_per s θ],
    fun s ↦ ⟨hh_zero s, by simp [θ'fun, hsinθ'_zero s]⟩,
    hh_derivs, hθ'_derivs, fun s θ hθ ↦ ?_⟩
  have hθ_abs : |θ| < θ₀ := by rw [abs_of_pos hθ.1]; exact hθ.2
  have hspec := hh_spec s θ (lt_of_lt_of_le hθ_abs hθ₀_le)
  have hgeom := hgeom_all s θ hθ_abs
  have hh_mono : StrictMonoOn (fun u ↦ hfun (s, u)) (Set.Ioo (-θ₀) θ₀) :=
    strictMonoOn_of_deriv_pos (convex_Ioo (-θ₀) θ₀)
      ((hh_cd.mono hsub_strip).continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
        fun u hu ↦ ⟨trivial, hu⟩) fun u hu ↦ by
      rw [interior_Ioo] at hu; exact (hgeom_all s u (abs_lt.mpr hu)).2.2.2.1
  have hsin_mono : StrictMonoOn (fun u ↦ sinθ' (s, u)) (Set.Ioo (-θ₀) θ₀) :=
    strictMonoOn_of_deriv_pos (convex_Ioo (-θ₀) θ₀)
      ((hsinθ'_cd.mono hsub_strip).continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
        fun u hu ↦ ⟨trivial, hu⟩) fun u hu ↦ by
      rw [interior_Ioo] at hu; exact (hgeom_all s u (abs_lt.mpr hu)).2.2.2.2
  have hh_pos : 0 < hfun (s, θ) := by
    rw [← hh_zero s]
    exact hh_mono ⟨by linarith, hθ₀_pos⟩ ⟨by linarith [hθ.1], hθ.2⟩ hθ.1
  have hh_lt_halfL : hfun (s, θ) < L / 2 := lt_trans hspec.1.2 (by linarith)
  have hsin_pos : 0 < sinθ' (s, θ) := by
    rw [← hsinθ'_zero s]
    exact hsin_mono ⟨by linarith, hθ₀_pos⟩ ⟨by linarith [hθ.1], hθ.2⟩ hθ.1
  have hθ'_pos : 0 < θ'fun (s, θ) := Real.arcsin_pos.mpr hsin_pos
  have hθ'_lt_pi2 : θ'fun (s, θ) < Real.pi / 2 :=
    Real.arcsin_lt_pi_div_two.mpr (lt_trans (abs_lt.mp hgeom.1).2 (by norm_num))
  have hsin_val : Real.sin (θ'fun (s, θ)) = sinθ' (s, θ) :=
    Real.sin_arcsin (by linarith [(abs_lt.mp hgeom.1).1]) (by linarith [(abs_lt.mp hgeom.1).2])
  exact ⟨hh_pos, hh_lt_halfL, hθ'_pos, hθ'_lt_pi2,
    billiard_collision_pair_of_chord_zero hγ hθ.1 (lt_trans hθ.2 hθ₀_lt_pi2) hh_pos hh_lt_halfL
      hθ'_pos hθ'_lt_pi2 hspec.2 hsin_val hgeom.2.1 hgeom.2.2.1⟩

end PaperLib.Dynamics.Billiard

end
