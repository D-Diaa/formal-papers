module

public import PaperLib.Analysis.PDE.IdealMagnetohydrodynamics

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Symmetric Relaxed Ideal MHD Subsolutions and Weak-Limit Convergence

This module develops the Reynolds-stress relaxation and distributional weak-solution theory of
three-dimensional periodic incompressible ideal magnetohydrodynamics (MHD) over
`PDE.periodicCube 3 L`, building on `PaperLib.Analysis.PDE.IdealMagnetohydrodynamics`:

- Symmetric Reynolds-stress relaxed MHD subsolutions `IsRelaxedMHDSubsolution` solving
  $\partial_t v + \mathrm{div}(v \otimes v - B \otimes B) + \nabla p = \mathrm{div}\,R$ with
  exact Faraday--Ohm induction.
- Smooth compactly-time-supported spatially $L$-periodic test vector fields
  `IsPeriodicSpacetimeTestVec` and distributional weak solutions `IsWeakIdealMHD`.
- Weak momentum and induction identities (`IsRelaxedMHDSubsolution.weak_momentum_eq` and
  `IsRelaxedMHDSubsolution.weak_induction_eq`) and classical-to-weak consistency
  (`IsClassicalIdealMHD.isWeakIdealMHD`).
- Uniform-on-compacts weak-limit theorem
  (`isWeakIdealMHD_of_tendstoUniformlyOn_relaxedSubsolution`): if smooth relaxed subsolutions
  $(v_n, B_n, p_n, R_n)$ converge uniformly on `periodicCube 3 L × [-T, T]` for every $T > 0$ to
  continuous periodic $(v, B, p, 0)$, then $(v, B, p)$ solves Ideal MHD weakly.
- Non-vacuity witnesses for spacetime bump test fields and weak/relaxed Beltrami MHD solutions.

## Main declarations

- `IdealMHD.IsRelaxedMHDSubsolution`, `IdealMHD.IsPeriodicSpacetimeTestVec`,
  `IdealMHD.IsWeakIdealMHD`.
- `IdealMHD.IsClassicalIdealMHD.isRelaxedMHDSubsolution_zero`,
  `IdealMHD.IsRelaxedMHDSubsolution.weak_momentum_eq`,
  `IdealMHD.IsRelaxedMHDSubsolution.weak_induction_eq`,
  `IdealMHD.IsClassicalIdealMHD.isWeakIdealMHD`,
  `IdealMHD.isWeakIdealMHD_of_tendstoUniformlyOn_relaxedSubsolution`.
- `IdealMHD.exists_nontrivial_periodicSpacetimeTestVec`,
  `IdealMHD.beltrami_relaxed_and_weak_witness`.

## Source correspondence

- `\label{def:rmhd-subsolution-weak}`:
  `IdealMHD.IsRelaxedMHDSubsolution`, `IdealMHD.IsPeriodicSpacetimeTestVec`,
  `IdealMHD.IsWeakIdealMHD`.
- `\label{prop:rmhd-weak-identities}`:
  `IdealMHD.IsClassicalIdealMHD.isRelaxedMHDSubsolution_zero`,
  `IdealMHD.IsRelaxedMHDSubsolution.weak_momentum_eq`,
  `IdealMHD.IsRelaxedMHDSubsolution.weak_induction_eq`,
  `IdealMHD.IsClassicalIdealMHD.isWeakIdealMHD`.
- `\label{thm:rmhd-weak-limit}`:
  `IdealMHD.isWeakIdealMHD_of_tendstoUniformlyOn_relaxedSubsolution`.
- `\label{prop:rmhd-witnesses}`:
  `IdealMHD.exists_nontrivial_periodicSpacetimeTestVec`,
  `IdealMHD.beltrami_relaxed_and_weak_witness`.
-/

public section
noncomputable section

open Filter MeasureTheory Metric PDE Set TopologicalSpace VectorCalculus3D
open scoped ContDiff ENNReal InnerProductSpace Matrix Topology

namespace IdealMHD

/-! ### 1. Relaxed MHD Subsolutions and Distributional Weak Ideal MHD -/

/-- Spatially $L$-periodic $C^1$ relaxed ideal MHD subsolution $(v, B, p, R)$ with symmetric
Reynolds stress $R$, solving
$\partial_t v + \mathrm{div}(v \otimes v - B \otimes B) + \nabla p = \mathrm{div}\,R$ and exact
Faraday--Ohm induction. -/
def IsRelaxedMHDSubsolution (L : ℝ) (v B : Vec3 → ℝ → Vec3) (p : Vec3 → ℝ → ℝ)
    (R : Vec3 → ℝ → Mat3) : Prop :=
  IsFaradayOhm v B ∧
  ContDiff ℝ 1 (Function.uncurry p) ∧
  (∀ i j : Fin 3, ContDiff ℝ 1 (Function.uncurry fun x t ↦ R x t i j)) ∧
  (∀ t, IsCoordPeriodic L (fun x ↦ v x t)) ∧
  (∀ t, IsCoordPeriodic L (fun x ↦ B x t)) ∧
  (∀ t, IsCoordPeriodic L (fun x ↦ p x t)) ∧
  (∀ t, IsCoordPeriodic L (fun x ↦ R x t)) ∧
  (∀ x t, (R x t).IsSymm) ∧
  (∀ x t, timeDeriv v x t +
    matDiv3D (fun y ↦ outerProd3D (v y t) (v y t) - outerProd3D (B y t) (B y t)) x +
    grad3D (fun y ↦ p y t) x = matDiv3D (fun y ↦ R y t) x)

@[simp, grind =] lemma isRelaxedMHDSubsolution_iff (L : ℝ) (v B : Vec3 → ℝ → Vec3)
    (p : Vec3 → ℝ → ℝ) (R : Vec3 → ℝ → Mat3) :
    IsRelaxedMHDSubsolution L v B p R ↔
      IsFaradayOhm v B ∧
      ContDiff ℝ 1 (Function.uncurry p) ∧
      (∀ i j : Fin 3, ContDiff ℝ 1 (Function.uncurry fun x t ↦ R x t i j)) ∧
      (∀ t, IsCoordPeriodic L (fun x ↦ v x t)) ∧
      (∀ t, IsCoordPeriodic L (fun x ↦ B x t)) ∧
      (∀ t, IsCoordPeriodic L (fun x ↦ p x t)) ∧
      (∀ t, IsCoordPeriodic L (fun x ↦ R x t)) ∧
      (∀ x t, (R x t).IsSymm) ∧
      (∀ x t, timeDeriv v x t +
        matDiv3D (fun y ↦ outerProd3D (v y t) (v y t) - outerProd3D (B y t) (B y t)) x +
        grad3D (fun y ↦ p y t) x = matDiv3D (fun y ↦ R y t) x) := by rfl

/-- Smooth spatially $L$-periodic test vector field $\varphi : \mathbb{R}^3 \to \mathbb{R} \to
\mathbb{R}^3$ with bounded time support. -/
def IsPeriodicSpacetimeTestVec (L : ℝ) (φ : Vec3 → ℝ → Vec3) : Prop :=
  ContDiff ℝ ∞ (Function.uncurry φ) ∧
  (∀ t, IsCoordPeriodic L (fun x ↦ φ x t)) ∧
  (∃ T > 0, ∀ x t, T ≤ |t| → φ x t = 0)

@[simp, grind =] lemma isPeriodicSpacetimeTestVec_iff (L : ℝ) (φ : Vec3 → ℝ → Vec3) :
    IsPeriodicSpacetimeTestVec L φ ↔
      ContDiff ℝ ∞ (Function.uncurry φ) ∧
      (∀ t, IsCoordPeriodic L (fun x ↦ φ x t)) ∧
      (∃ T > 0, ∀ x t, T ≤ |t| → φ x t = 0) := by rfl

/-- Distributional weak solution $(v, B, p)$ of the three-dimensional periodic incompressible
ideal MHD equations on `periodicCube 3 L × ℝ`. -/
def IsWeakIdealMHD (L : ℝ) (v B : Vec3 → ℝ → Vec3) (p : Vec3 → ℝ → ℝ) : Prop :=
  Continuous (Function.uncurry v) ∧
  Continuous (Function.uncurry B) ∧
  Continuous (Function.uncurry p) ∧
  (∀ t, IsCoordPeriodic L (fun x ↦ v x t)) ∧
  (∀ t, IsCoordPeriodic L (fun x ↦ B x t)) ∧
  (∀ t, IsCoordPeriodic L (fun x ↦ p x t)) ∧
  (∀ t (ψ : Vec3 → ℝ), ContDiff ℝ 1 ψ → IsCoordPeriodic L ψ →
    ∫ x in periodicCube 3 L, ⟪v x t, grad3D ψ x⟫_ℝ = 0) ∧
  (∀ t (ψ : Vec3 → ℝ), ContDiff ℝ 1 ψ → IsCoordPeriodic L ψ →
    ∫ x in periodicCube 3 L, ⟪B x t, grad3D ψ x⟫_ℝ = 0) ∧
  (∀ φ : Vec3 → ℝ → Vec3, IsPeriodicSpacetimeTestVec L φ →
    ∫ t : ℝ, (∫ x in periodicCube 3 L,
      (⟪v x t, timeDeriv φ x t + convect3D (fun y ↦ v y t) (fun y ↦ φ y t) x⟫_ℝ -
       ⟪B x t, convect3D (fun y ↦ B y t) (fun y ↦ φ y t) x⟫_ℝ +
       p x t * div3D (fun y ↦ φ y t) x)) = 0) ∧
  (∀ φ : Vec3 → ℝ → Vec3, IsPeriodicSpacetimeTestVec L φ →
    ∫ t : ℝ, (∫ x in periodicCube 3 L,
      (⟪B x t, timeDeriv φ x t⟫_ℝ -
       ⟪cross3D (B x t) (v x t), curl3D (fun y ↦ φ y t) x⟫_ℝ)) = 0)

@[simp, grind =] lemma isWeakIdealMHD_iff (L : ℝ) (v B : Vec3 → ℝ → Vec3) (p : Vec3 → ℝ → ℝ) :
    IsWeakIdealMHD L v B p ↔
      Continuous (Function.uncurry v) ∧
      Continuous (Function.uncurry B) ∧
      Continuous (Function.uncurry p) ∧
      (∀ t, IsCoordPeriodic L (fun x ↦ v x t)) ∧
      (∀ t, IsCoordPeriodic L (fun x ↦ B x t)) ∧
      (∀ t, IsCoordPeriodic L (fun x ↦ p x t)) ∧
      (∀ t (ψ : Vec3 → ℝ), ContDiff ℝ 1 ψ → IsCoordPeriodic L ψ →
        ∫ x in periodicCube 3 L, ⟪v x t, grad3D ψ x⟫_ℝ = 0) ∧
      (∀ t (ψ : Vec3 → ℝ), ContDiff ℝ 1 ψ → IsCoordPeriodic L ψ →
        ∫ x in periodicCube 3 L, ⟪B x t, grad3D ψ x⟫_ℝ = 0) ∧
      (∀ φ : Vec3 → ℝ → Vec3, IsPeriodicSpacetimeTestVec L φ →
        ∫ t : ℝ, (∫ x in periodicCube 3 L,
          (⟪v x t, timeDeriv φ x t + convect3D (fun y ↦ v y t) (fun y ↦ φ y t) x⟫_ℝ -
           ⟪B x t, convect3D (fun y ↦ B y t) (fun y ↦ φ y t) x⟫_ℝ +
           p x t * div3D (fun y ↦ φ y t) x)) = 0) ∧
      (∀ φ : Vec3 → ℝ → Vec3, IsPeriodicSpacetimeTestVec L φ →
        ∫ t : ℝ, (∫ x in periodicCube 3 L,
          (⟪B x t, timeDeriv φ x t⟫_ℝ -
           ⟪cross3D (B x t) (v x t), curl3D (fun y ↦ φ y t) x⟫_ℝ)) = 0) := by rfl

/-! ### 2. Weak Formulation of Smooth Subsolutions and Uniform-on-Compacts Limit -/

private lemma contDiff_spaceSlice' {n : ℕ∞ω} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Vec3 → ℝ → F} (hf : ContDiff ℝ n (Function.uncurry f)) (t : ℝ) :
    ContDiff ℝ n (fun x ↦ f x t) :=
  hf.comp (contDiff_id.prodMk contDiff_const)

private lemma contDiff_timeSlice' {n : ℕ∞ω} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Vec3 → ℝ → F} (hf : ContDiff ℝ n (Function.uncurry f)) (x : Vec3) :
    ContDiff ℝ n (fun t ↦ f x t) :=
  hf.comp (contDiff_const.prodMk contDiff_id)

private lemma hasDerivAt_timeSlice' {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Vec3 → ℝ → F} (hf : ContDiff ℝ 1 (Function.uncurry f)) (x : Vec3) (t : ℝ) :
    HasDerivAt (fun s ↦ f x s) (timeDeriv f x t) t := by
  rw [timeDeriv_apply]
  exact ((contDiff_timeSlice' hf x).differentiable one_ne_zero t).hasDerivAt

private lemma continuous_uncurry_timeDeriv {u : Vec3 → ℝ → Vec3}
    (hu : ContDiff ℝ 1 (Function.uncurry u)) :
    Continuous (Function.uncurry (timeDeriv u)) := by
  have heq : Function.uncurry (timeDeriv u) =
      fun w ↦ fderiv ℝ (Function.uncurry u) w (0, (1 : ℝ)) := by
    ext ⟨x, t⟩ i
    dsimp only [Function.uncurry]
    rw [timeDeriv_apply]
    have hd : deriv (fun s ↦ u x s) t = fderiv ℝ (Function.uncurry u) (x, t) (0, (1 : ℝ)) :=
      ((hu.differentiable one_ne_zero (x, t)).hasFDerivAt.comp_hasDerivAt t
        (hasFDerivAt_prodMk_right (𝕜 := ℝ) x t).hasDerivAt).deriv
    exact congrArg (fun w : Vec3 ↦ w i) hd
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ Vec3 ((0 : Vec3), (1 : ℝ))).continuous.comp
    (hu.continuous_fderiv one_ne_zero)

private lemma continuous_uncurry_partialDeriv3D {φ : Vec3 → ℝ → Vec3}
    (hφ : ContDiff ℝ 1 (Function.uncurry φ)) (i j : Fin 3) :
    Continuous (Function.uncurry fun x t ↦ partialDeriv3D j (fun y ↦ φ y t i) x) := by
  have heq : (Function.uncurry fun x t ↦ partialDeriv3D j (fun y ↦ φ y t i) x) =
      fun w ↦ (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ)
        (fderiv ℝ (Function.uncurry φ) w (basisVec3D j, 0)) := by
    ext ⟨x, t⟩
    have h1 := ((hφ.differentiable one_ne_zero (x, t)).hasFDerivAt.comp x
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) x t)).fderiv
    have h2 := ((EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).hasFDerivAt.comp x
      ((contDiff_spaceSlice' hφ t).differentiable one_ne_zero x).hasFDerivAt).fderiv
    have hslice_eq : (fun y ↦ φ y t) = Function.uncurry φ ∘ fun e ↦ (e, t) := rfl
    dsimp only [Function.uncurry]
    rw [partialDeriv3D_apply]
    change (fderiv ℝ ((EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ) ∘ fun y ↦ φ y t) x)
      (basisVec3D j) = _
    rw [h2]; dsimp; rw [hslice_eq, h1]; rfl
  rw [heq]
  exact (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).continuous.comp
    ((ContinuousLinearMap.apply ℝ Vec3 (basisVec3D j, (0 : ℝ))).continuous.comp
      (hφ.continuous_fderiv one_ne_zero))

private lemma integral_real_eq_zero_of_hasDerivAt_compact {G g : ℝ → ℝ} {T : ℝ}
    (hT : 0 < T) (hg_cont : Continuous g)
    (hderiv : ∀ t, HasDerivAt G (g t) t)
    (hG_neg : G (-T) = 0) (hG_pos : G T = 0)
    (hg_zero : ∀ t, T ≤ |t| → g t = 0) :
    ∫ t : ℝ, g t = 0 := by
  have hcompl : ∀ t ∉ Set.Ioc (-T) T, g t = 0 := by
    intro t ht
    apply hg_zero t
    rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
    rcases ht with ht | ht
    · rw [abs_of_nonpos (by linarith)]; linarith
    · rw [abs_of_nonneg (by linarith)]; linarith
  rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hcompl,
    ← intervalIntegral.integral_of_le (by linarith : -T ≤ T),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t)
      (hg_cont.intervalIntegrable (-T) T),
    hG_pos, hG_neg, sub_self]

private lemma integral_time_inner_ibp {L : ℝ} {u φ : Vec3 → ℝ → Vec3}
    (hu : ContDiff ℝ 1 (Function.uncurry u))
    (hφ : IsPeriodicSpacetimeTestVec L φ) :
    ∫ t : ℝ, (∫ x in periodicCube 3 L,
      (⟪timeDeriv u x t, φ x t⟫_ℝ + ⟪u x t, timeDeriv φ x t⟫_ℝ)) = 0 := by
  rcases hφ with ⟨hφ_smooth, _, T, hT_pos, hφ_supp⟩
  have hφ_c1 : ContDiff ℝ 1 (Function.uncurry φ) := hφ_smooth.of_le (by simp)
  let f : Vec3 → ℝ → ℝ := fun x t ↦ ⟪u x t, φ x t⟫_ℝ
  have hf_c1 : ContDiff ℝ 1 (Function.uncurry f) := hu.inner ℝ hφ_c1
  have hderiv_pt (x : Vec3) (t : ℝ) :
      deriv (fun s ↦ f x s) t = ⟪timeDeriv u x t, φ x t⟫_ℝ + ⟪u x t, timeDeriv φ x t⟫_ℝ := by
    rw [add_comm]
    exact ((hasDerivAt_timeSlice' hu x t).inner ℝ (hasDerivAt_timeSlice' hφ_c1 x t)).deriv
  let G : ℝ → ℝ := fun t ↦ ∫ x in periodicCube 3 L, f x t
  let g : ℝ → ℝ := fun t ↦ ∫ x in periodicCube 3 L,
    (⟪timeDeriv u x t, φ x t⟫_ℝ + ⟪u x t, timeDeriv φ x t⟫_ℝ)
  have hG_deriv (t : ℝ) : HasDerivAt G (g t) t := by
    have hd := PDE.hasDerivAt_integral_periodicCube (d := 3) (F := ℝ) (L := L) (t₀ := t)
      isOpen_univ trivial hf_c1.contDiffOn
    simpa only [G, g, hderiv_pt] using hd
  have hg_cont : Continuous g := by
    have hint_cont : Continuous (Function.uncurry fun x t ↦
        ⟪timeDeriv u x t, φ x t⟫_ℝ + ⟪u x t, timeDeriv φ x t⟫_ℝ) :=
      (Continuous.inner (𝕜 := ℝ) (continuous_uncurry_timeDeriv hu) hφ_c1.continuous).add
        (Continuous.inner (𝕜 := ℝ) hu.continuous (continuous_uncurry_timeDeriv hφ_c1))
    rw [← continuousOn_univ]
    exact PDE.continuousOn_integral_periodicCube (d := 3) (F := ℝ)
      isOpen_univ hint_cont.continuousOn
  let T1 := T + 1
  have hT1_pos : 0 < T1 := by linarith
  have hG_neg1 : G (-T1) = 0 := by
    have h0 : ∀ x, f x (-T1) = 0 := fun x ↦ by
      simp [f, hφ_supp x (-T1) (by rw [abs_neg, abs_of_pos hT1_pos]; linarith)]
    simp [G, h0]
  have hG_pos1 : G T1 = 0 := by
    have h0 : ∀ x, f x T1 = 0 := fun x ↦ by
      simp [f, hφ_supp x T1 (by rw [abs_of_pos hT1_pos]; linarith)]
    simp [G, h0]
  have hg_zero1 : ∀ t, T1 ≤ |t| → g t = 0 := by
    intro t ht
    have hgt : T < |t| := by linarith
    have ht_ge : T ≤ |t| := le_of_lt hgt
    have hdt_zero : ∀ x, deriv (fun s ↦ φ x s) t = 0 := fun x ↦ by
      have hev : (fun s ↦ φ x s) =ᶠ[𝓝 t] fun _ ↦ (0 : Vec3) := by
        filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hgt] with s hs
        exact hφ_supp x s (le_of_lt hs)
      exact (hev.deriv_eq).trans (deriv_const t (0 : Vec3))
    simp [g, hφ_supp _ t ht_ge, hdt_zero]
  exact integral_real_eq_zero_of_hasDerivAt_compact hT1_pos hg_cont hG_deriv hG_neg1 hG_pos1
    hg_zero1

/-- Every classical periodic Ideal MHD solution is a symmetric relaxed MHD subsolution with zero
Reynolds stress $R = 0$. -/
theorem IsClassicalIdealMHD.isRelaxedMHDSubsolution_zero {L : ℝ} {v B : Vec3 → ℝ → Vec3}
    {p : Vec3 → ℝ → ℝ} (h : IsClassicalIdealMHD L v B p) :
    IsRelaxedMHDSubsolution L v B p (fun _ _ ↦ 0) := by
  rw [isClassicalIdealMHD_iff] at h
  rcases h with ⟨hFO, hp, hv_per, hB_per, hp_per, hmom⟩
  have hFO' := (isFaradayOhm_iff v B).mp hFO
  refine ⟨hFO, hp, fun _ _ ↦ contDiff_const, hv_per, hB_per, hp_per,
    fun _ ↦ isCoordPeriodic_const L 0, fun _ _ ↦ Matrix.isSymm_zero, fun x t ↦ ?_⟩
  have hdv : DifferentiableAt ℝ (fun y ↦ v y t) x :=
    (contDiff_spaceSlice' hFO'.1 t).differentiable one_ne_zero x
  have hdB : DifferentiableAt ℝ (fun y ↦ B y t) x :=
    (contDiff_spaceSlice' hFO'.2.1 t).differentiable one_ne_zero x
  have hdiv_diff : matDiv3D (fun y ↦ outerProd3D (v y t) (v y t) - outerProd3D (B y t) (B y t)) x =
      convect3D (fun y ↦ v y t) (fun y ↦ v y t) x -
        convect3D (fun y ↦ B y t) (fun y ↦ B y t) x := by
    have hsub : matDiv3D (fun y ↦ outerProd3D (v y t) (v y t) - outerProd3D (B y t) (B y t)) x =
        matDiv3D (fun y ↦ outerProd3D (v y t) (v y t)) x -
          matDiv3D (fun y ↦ outerProd3D (B y t) (B y t)) x := by
      ext i
      rw [matDiv3D_apply, PiLp.sub_apply, matDiv3D_apply, matDiv3D_apply, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hv_i : DifferentiableAt ℝ (fun y ↦ v y t i) x :=
        (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).differentiableAt.comp x hdv
      have hv_j : DifferentiableAt ℝ (fun y ↦ v y t j) x :=
        (EuclideanSpace.proj j : Vec3 →L[ℝ] ℝ).differentiableAt.comp x hdv
      have hB_i : DifferentiableAt ℝ (fun y ↦ B y t i) x :=
        (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).differentiableAt.comp x hdB
      have hB_j : DifferentiableAt ℝ (fun y ↦ B y t j) x :=
        (EuclideanSpace.proj j : Vec3 →L[ℝ] ℝ).differentiableAt.comp x hdB
      simp only [Matrix.sub_apply, outerProd3D_apply]
      rw [partialDeriv3D_apply, partialDeriv3D_apply, partialDeriv3D_apply,
        fderiv_fun_sub (hv_i.fun_mul hv_j) (hB_i.fun_mul hB_j), sub_apply]
    rw [hsub, matDiv3D_outerProd3D hdv hdv, matDiv3D_outerProd3D hdB hdB,
      hFO'.2.2.1 x t, hFO'.2.2.2.1 x t, zero_smul, zero_smul, add_zero, add_zero]
  have hmdiv_zero : matDiv3D (fun _ : Vec3 ↦ (0 : Mat3)) x = 0 := by
    ext i; simp [matDiv3D_apply]
  rw [hdiv_diff, hmdiv_zero]
  ext i
  have hi := congrArg (fun w : Vec3 ↦ w i) (hmom x t)
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.zero_apply] at hi ⊢
  linarith

/-- Weak momentum balance of a smooth relaxed MHD subsolution $(v, B, p, R)$ on
`periodicCube 3 L` (`0 ≤ L`). -/
theorem IsRelaxedMHDSubsolution.weak_momentum_eq {L : ℝ} (hL : 0 ≤ L)
    {v B : Vec3 → ℝ → Vec3} {p : Vec3 → ℝ → ℝ} {R : Vec3 → ℝ → Mat3}
    (hsub : IsRelaxedMHDSubsolution L v B p R) {φ : Vec3 → ℝ → Vec3}
    (hφ : IsPeriodicSpacetimeTestVec L φ) :
    ∫ t : ℝ, (∫ x in periodicCube 3 L,
      (⟪v x t, timeDeriv φ x t + convect3D (fun y ↦ v y t) (fun y ↦ φ y t) x⟫_ℝ -
       ⟪B x t, convect3D (fun y ↦ B y t) (fun y ↦ φ y t) x⟫_ℝ +
       p x t * div3D (fun y ↦ φ y t) x)) =
      ∫ t : ℝ, (∫ x in periodicCube 3 L,
        ∑ i : Fin 3, ∑ j : Fin 3, R x t i j * partialDeriv3D j (fun y ↦ φ y t i) x) := by
  rcases hsub with ⟨hFO_raw, hp, hR, hv_per, hB_per, hp_per, hR_per, _, hmom⟩
  have hFO := (isFaradayOhm_iff v B).mp hFO_raw
  have hφ_c1 : ContDiff ℝ 1 (Function.uncurry φ) := hφ.1.of_le (by simp)
  have htime := integral_time_inner_ibp hFO.1 hφ
  have hslice (t : ℝ) :
      ∫ x in periodicCube 3 L,
        (⟪timeDeriv v x t, φ x t⟫_ℝ + ⟪v x t, timeDeriv φ x t⟫_ℝ) =
      (∫ x in periodicCube 3 L,
        (⟪v x t, timeDeriv φ x t + convect3D (fun y ↦ v y t) (fun y ↦ φ y t) x⟫_ℝ -
         ⟪B x t, convect3D (fun y ↦ B y t) (fun y ↦ φ y t) x⟫_ℝ +
         p x t * div3D (fun y ↦ φ y t) x)) -
      (∫ x in periodicCube 3 L,
        ∑ i : Fin 3, ∑ j : Fin 3, R x t i j * partialDeriv3D j (fun y ↦ φ y t i) x) := by
    have hv_t : ContDiff ℝ 1 (fun x ↦ v x t) := contDiff_spaceSlice' hFO.1 t
    have hB_t : ContDiff ℝ 1 (fun x ↦ B x t) := contDiff_spaceSlice' hFO.2.1 t
    have hp_t : ContDiff ℝ 1 (fun x ↦ p x t) := contDiff_spaceSlice' hp t
    have hR_t (i j : Fin 3) : ContDiff ℝ 1 (fun x ↦ R x t i j) :=
      contDiff_spaceSlice' (hR i j) t
    have hφ_t : ContDiff ℝ 1 (fun x ↦ φ x t) := contDiff_spaceSlice' hφ_c1 t
    let Q' : Vec3 → Mat3 := fun x ↦ outerProd3D (v x t) (v x t) - outerProd3D (B x t) (B x t)
    have hQ_c1 (i j : Fin 3) : ContDiff ℝ 1 (fun x ↦ Q' x i j) := by
      have hvi : ContDiff ℝ 1 (fun x ↦ v x t i) :=
        (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).contDiff.comp hv_t
      have hvj : ContDiff ℝ 1 (fun x ↦ v x t j) :=
        (EuclideanSpace.proj j : Vec3 →L[ℝ] ℝ).contDiff.comp hv_t
      have hBi : ContDiff ℝ 1 (fun x ↦ B x t i) :=
        (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).contDiff.comp hB_t
      have hBj : ContDiff ℝ 1 (fun x ↦ B x t j) :=
        (EuclideanSpace.proj j : Vec3 →L[ℝ] ℝ).contDiff.comp hB_t
      have hQ_eq : (fun x ↦ Q' x i j) = fun x ↦ v x t i * v x t j - B x t i * B x t j := by
        ext x; simp [Q', outerProd3D_apply]
      rw [hQ_eq]
      exact (hvi.mul hvj).sub (hBi.mul hBj)
    have hQ_per : IsCoordPeriodic L Q' :=
      (hv_per t).comp₂ (hB_per t) fun a b ↦ outerProd3D a a - outerProd3D b b
    have hibp_Q := integral_inner_matDiv3D_periodicCube hL hQ_c1 hφ_t hQ_per (hφ.2.1 t)
    have hibp_p := integral_inner_grad3D_periodicCube hL hp_t hφ_t (hp_per t) (hφ.2.1 t)
    have hibp_R := integral_inner_matDiv3D_periodicCube hL hR_t hφ_t (hR_per t) (hφ.2.1 t)
    have hQ_sum : (fun x ↦ ∑ i : Fin 3, ∑ j : Fin 3,
        Q' x i j * partialDeriv3D j (fun y ↦ φ y t i) x) =
        fun x ↦ ⟪v x t, convect3D (fun y ↦ v y t) (fun y ↦ φ y t) x⟫_ℝ -
          ⟪B x t, convect3D (fun y ↦ B y t) (fun y ↦ φ y t) x⟫_ℝ := by
      ext x
      simp only [Q', Matrix.sub_apply, outerProd3D_apply, PiLp.inner_apply, convect3D_apply,
        RCLike.inner_apply, conj_trivial, Fin.sum_univ_three]
      ring
    rw [hQ_sum] at hibp_Q
    have hpt (x : Vec3) : ⟪timeDeriv v x t, φ x t⟫_ℝ + ⟪v x t, timeDeriv φ x t⟫_ℝ =
        ⟪matDiv3D (fun y ↦ R y t) x, φ x t⟫_ℝ - ⟪matDiv3D Q' x, φ x t⟫_ℝ -
          ⟪grad3D (fun y ↦ p y t) x, φ x t⟫_ℝ + ⟪v x t, timeDeriv φ x t⟫_ℝ := by
      have hm := hmom x t
      have heq_dt : timeDeriv v x t =
          matDiv3D (fun y ↦ R y t) x - matDiv3D Q' x - grad3D (fun y ↦ p y t) x := by
        ext i
        have hi := congrArg (fun w : Vec3 ↦ w i) hm
        simp only [Q', PiLp.add_apply, PiLp.sub_apply] at hi ⊢
        linarith
      rw [heq_dt, inner_sub_left, inner_sub_left]
    have hdt_φ_cont : Continuous (fun x ↦ timeDeriv φ x t) :=
      (continuous_uncurry_timeDeriv hφ_c1).comp (continuous_id.prodMk continuous_const)
    have hmdiv_cont (M : Vec3 → Mat3) (hM : ∀ i j : Fin 3, ContDiff ℝ 1 (fun x ↦ M x i j)) :
        Continuous (matDiv3D M) := by
      have hp_m (i j : Fin 3) : Continuous (partialDeriv3D j (fun y ↦ M y i j)) := by
        rw [partialDeriv3D_def]
        exact ((ContinuousLinearMap.apply ℝ ℝ (basisVec3D j)).contDiff.comp
          ((hM i j).fderiv_right (m := 0) le_rfl)).continuous
      refine (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.continuous.comp
        (continuous_pi fun i ↦ ?_)
      have heq : (fun x ↦ (matDiv3D M x).ofLp i) = fun x ↦
          partialDeriv3D 0 (fun y ↦ M y i 0) x + partialDeriv3D 1 (fun y ↦ M y i 1) x +
            partialDeriv3D 2 (fun y ↦ M y i 2) x := by
        ext x; rw [matDiv3D_apply, Fin.sum_univ_three]
      rw [heq]
      exact ((hp_m i 0).add (hp_m i 1)).add (hp_m i 2)
    have hgrad_cont : Continuous (grad3D (fun y ↦ p y t)) := by
      rw [grad3D_def]
      refine (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.continuous.comp
        (continuous_pi fun i ↦ ?_)
      rw [partialDeriv3D_def]
      exact ((ContinuousLinearMap.apply ℝ ℝ (basisVec3D i)).contDiff.comp
        (hp_t.fderiv_right (m := 0) le_rfl)).continuous
    have hdiv_φ_cont : Continuous (div3D (fun y ↦ φ y t)) := by
      have hp_d (i : Fin 3) : Continuous (fun x ↦ partialDeriv3D i (fun y ↦ φ y t i) x) :=
        (continuous_uncurry_partialDeriv3D hφ_c1 i i).comp (continuous_id.prodMk continuous_const)
      have heq : div3D (fun y ↦ φ y t) = fun x ↦
          partialDeriv3D 0 (fun y ↦ φ y t 0) x + partialDeriv3D 1 (fun y ↦ φ y t 1) x +
            partialDeriv3D 2 (fun y ↦ φ y t 2) x := by
        ext x; rw [div3D_apply, Fin.sum_univ_three]
      rw [heq]
      exact ((hp_d 0).add (hp_d 1)).add (hp_d 2)
    have hconv_cont (a : Vec3 → Vec3) (ha : Continuous a) :
        Continuous (convect3D a (fun y ↦ φ y t)) := by
      have hp_c (i j : Fin 3) :
          Continuous (fun x ↦ partialDeriv3D j (fun y ↦ φ y t i) x * a x j) :=
        ((continuous_uncurry_partialDeriv3D hφ_c1 i j).comp
          (continuous_id.prodMk continuous_const)).mul
          ((EuclideanSpace.proj j : Vec3 →L[ℝ] ℝ).continuous.comp ha)
      refine (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.continuous.comp
        (continuous_pi fun i ↦ ?_)
      have heq : (fun x ↦ (convect3D a (fun y ↦ φ y t) x).ofLp i) = fun x ↦
          partialDeriv3D 0 (fun y ↦ φ y t i) x * a x 0 +
            partialDeriv3D 1 (fun y ↦ φ y t i) x * a x 1 +
            partialDeriv3D 2 (fun y ↦ φ y t i) x * a x 2 := by
        ext x; rw [convect3D_apply, Fin.sum_univ_three]
      rw [heq]
      exact ((hp_c i 0).add (hp_c i 1)).add (hp_c i 2)
    let r₁ : Vec3 → ℝ := fun x ↦ ⟪matDiv3D (fun y ↦ R y t) x, φ x t⟫_ℝ
    let r₂ : Vec3 → ℝ := fun x ↦ ⟪matDiv3D Q' x, φ x t⟫_ℝ
    let r₃ : Vec3 → ℝ := fun x ↦ ⟪grad3D (fun y ↦ p y t) x, φ x t⟫_ℝ
    let r₄ : Vec3 → ℝ := fun x ↦ ⟪v x t, timeDeriv φ x t⟫_ℝ
    have hint_R : IntegrableOn r₁ (periodicCube 3 L) volume :=
      PDE.continuousOn_integrableOn_periodicCube (d := 3) (F := ℝ) (L := L)
        (Continuous.inner (𝕜 := ℝ) (hmdiv_cont _ hR_t) hφ_t.continuous).continuousOn
    have hint_Q : IntegrableOn r₂ (periodicCube 3 L) volume :=
      PDE.continuousOn_integrableOn_periodicCube (d := 3) (F := ℝ) (L := L)
        (Continuous.inner (𝕜 := ℝ) (hmdiv_cont _ hQ_c1) hφ_t.continuous).continuousOn
    have hint_p : IntegrableOn r₃ (periodicCube 3 L) volume :=
      PDE.continuousOn_integrableOn_periodicCube (d := 3) (F := ℝ) (L := L)
        (Continuous.inner (𝕜 := ℝ) hgrad_cont hφ_t.continuous).continuousOn
    have hint_vdt : IntegrableOn r₄ (periodicCube 3 L) volume :=
      PDE.continuousOn_integrableOn_periodicCube (d := 3) (F := ℝ) (L := L)
        (Continuous.inner (𝕜 := ℝ) hv_t.continuous hdt_φ_cont).continuousOn
    let r₅ : Vec3 → ℝ := fun x ↦
      ⟪v x t, convect3D (fun y ↦ v y t) (fun y ↦ φ y t) x⟫_ℝ -
        ⟪B x t, convect3D (fun y ↦ B y t) (fun y ↦ φ y t) x⟫_ℝ
    let r₆ : Vec3 → ℝ := fun x ↦ p x t * div3D (fun y ↦ φ y t) x
    have hint_Qrhs : IntegrableOn r₅ (periodicCube 3 L) volume :=
      PDE.continuousOn_integrableOn_periodicCube (d := 3) (F := ℝ) (L := L)
        ((Continuous.inner (𝕜 := ℝ) hv_t.continuous (hconv_cont _ hv_t.continuous)).sub
          (Continuous.inner (𝕜 := ℝ) hB_t.continuous (hconv_cont _ hB_t.continuous))).continuousOn
    have hint_prhs : IntegrableOn r₆ (periodicCube 3 L) volume :=
      PDE.continuousOn_integrableOn_periodicCube (d := 3) (F := ℝ) (L := L)
        (hp_t.continuous.mul hdiv_φ_cont).continuousOn
    have hlhs : ∫ x in periodicCube 3 L,
        (⟪timeDeriv v x t, φ x t⟫_ℝ + ⟪v x t, timeDeriv φ x t⟫_ℝ) =
        (∫ x in periodicCube 3 L, r₁ x) - (∫ x in periodicCube 3 L, r₂ x) -
          (∫ x in periodicCube 3 L, r₃ x) + (∫ x in periodicCube 3 L, r₄ x) := by
      have hcongr : ∫ x in periodicCube 3 L,
          (⟪timeDeriv v x t, φ x t⟫_ℝ + ⟪v x t, timeDeriv φ x t⟫_ℝ) =
          ∫ x in periodicCube 3 L, (((r₁ - r₂ - r₃) x) + r₄ x) :=
        setIntegral_congr_fun (PDE.measurableSet_periodicCube 3 L) fun x _ ↦ hpt x
      have hsub1 : ∫ x in periodicCube 3 L, (r₁ - r₂ - r₃) x =
          (∫ x in periodicCube 3 L, (r₁ - r₂) x) - ∫ x in periodicCube 3 L, r₃ x :=
        integral_sub (hint_R.sub hint_Q) hint_p
      have hsub2 : ∫ x in periodicCube 3 L, (r₁ - r₂) x =
          (∫ x in periodicCube 3 L, r₁ x) - ∫ x in periodicCube 3 L, r₂ x :=
        integral_sub hint_R hint_Q
      rw [hcongr]
      exact (integral_add ((hint_R.sub hint_Q).sub hint_p) hint_vdt).trans
        (by rw [hsub1, hsub2])
    have hcomb : (∫ x in periodicCube 3 L, r₄ x) + (∫ x in periodicCube 3 L, r₅ x) +
        (∫ x in periodicCube 3 L, r₆ x) =
        ∫ x in periodicCube 3 L,
          (⟪v x t, timeDeriv φ x t + convect3D (fun y ↦ v y t) (fun y ↦ φ y t) x⟫_ℝ -
           ⟪B x t, convect3D (fun y ↦ B y t) (fun y ↦ φ y t) x⟫_ℝ +
           p x t * div3D (fun y ↦ φ y t) x) := by
      have ha1 : (∫ x in periodicCube 3 L, r₄ x) + (∫ x in periodicCube 3 L, r₅ x) =
          ∫ x in periodicCube 3 L, (r₄ + r₅) x := (integral_add hint_vdt hint_Qrhs).symm
      have ha2 : (∫ x in periodicCube 3 L, (r₄ + r₅) x) + (∫ x in periodicCube 3 L, r₆ x) =
          ∫ x in periodicCube 3 L, ((r₄ + r₅) x + r₆ x) :=
        (integral_add (hint_vdt.add hint_Qrhs) hint_prhs).symm
      rw [ha1, ha2]
      refine setIntegral_congr_fun (PDE.measurableSet_periodicCube 3 L) fun x _ ↦ ?_
      dsimp only [Pi.add_apply, r₄, r₅, r₆]
      rw [inner_add_right]; ring
    rw [hlhs]
    dsimp only [r₁, r₂, r₃] at hibp_R hibp_Q hibp_p ⊢
    rw [hibp_R, hibp_Q, hibp_p]
    dsimp only [r₄, r₅, r₆] at hcomb
    linarith
  simp_rw [hslice] at htime
  rcases hφ.2.2 with ⟨T, hT_pos, hφ_supp⟩
  have hsupp_zero {h : ℝ → ℝ} (hh_cont : Continuous h)
      (hh_zero : ∀ t, T + 1 ≤ |t| → h t = 0) : Integrable h volume := by
    refine hh_cont.integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := -(T + 1)) (b := T + 1)) fun t ht ↦ ?_
    rw [Function.mem_support] at ht
    by_contra hnot
    apply ht (hh_zero t ?_)
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
    rcases hnot with h1 | h2
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  have hdt_φ_un := continuous_uncurry_timeDeriv hφ_c1
  have hpd_φ_un := continuous_uncurry_partialDeriv3D hφ_c1
  have hg1_cont : Continuous (fun t ↦ ∫ x in periodicCube 3 L,
      (⟪v x t, timeDeriv φ x t + convect3D (fun y ↦ v y t) (fun y ↦ φ y t) x⟫_ℝ -
       ⟪B x t, convect3D (fun y ↦ B y t) (fun y ↦ φ y t) x⟫_ℝ +
       p x t * div3D (fun y ↦ φ y t) x)) := by
    rw [← continuousOn_univ]
    refine PDE.continuousOn_integral_periodicCube (d := 3) (F := ℝ)
      isOpen_univ (Continuous.continuousOn ?_)
    have hconv_un (a : Vec3 → ℝ → Vec3) (ha : Continuous (Function.uncurry a)) :
        Continuous (Function.uncurry fun x t ↦ convect3D (fun y ↦ a y t) (fun y ↦ φ y t) x) := by
      refine (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.continuous.comp
        (continuous_pi fun i ↦ ?_)
      have ht (j : Fin 3) : Continuous (Function.uncurry fun x t ↦
          partialDeriv3D j (fun y ↦ φ y t i) x * a x t j) :=
        (hpd_φ_un i j).mul ((EuclideanSpace.proj j : Vec3 →L[ℝ] ℝ).continuous.comp ha)
      have heq : (fun w : Vec3 × ℝ ↦
          (convect3D (fun y ↦ a y w.2) (fun y ↦ φ y w.2) w.1).ofLp i) =
          fun w ↦ partialDeriv3D 0 (fun y ↦ φ y w.2 i) w.1 * a w.1 w.2 0 +
            partialDeriv3D 1 (fun y ↦ φ y w.2 i) w.1 * a w.1 w.2 1 +
            partialDeriv3D 2 (fun y ↦ φ y w.2 i) w.1 * a w.1 w.2 2 := by
        ext ⟨x, t⟩; rw [convect3D_apply, Fin.sum_univ_three]
      rw [heq]
      exact ((ht 0).add (ht 1)).add (ht 2)
    have hdiv_un : Continuous (Function.uncurry fun x t ↦ div3D (fun y ↦ φ y t) x) := by
      have heq : (Function.uncurry fun x t ↦ div3D (fun y ↦ φ y t) x) = fun w ↦
          partialDeriv3D 0 (fun y ↦ φ y w.2 0) w.1 +
            partialDeriv3D 1 (fun y ↦ φ y w.2 1) w.1 +
            partialDeriv3D 2 (fun y ↦ φ y w.2 2) w.1 := by
        ext ⟨x, t⟩; dsimp [Function.uncurry]; rw [div3D_apply, Fin.sum_univ_three]
      rw [heq]
      exact ((hpd_φ_un 0 0).add (hpd_φ_un 1 1)).add (hpd_φ_un 2 2)
    exact ((Continuous.inner (𝕜 := ℝ) hFO.1.continuous
      (hdt_φ_un.add (hconv_un v hFO.1.continuous))).sub
      (Continuous.inner (𝕜 := ℝ) hFO.2.1.continuous
        (hconv_un B hFO.2.1.continuous))).add (hp.continuous.mul hdiv_un)
  have hg2_cont : Continuous (fun t ↦ ∫ x in periodicCube 3 L,
      ∑ i : Fin 3, ∑ j : Fin 3, R x t i j * partialDeriv3D j (fun y ↦ φ y t i) x) := by
    rw [← continuousOn_univ]
    refine PDE.continuousOn_integral_periodicCube (d := 3) (F := ℝ)
      isOpen_univ (Continuous.continuousOn ?_)
    have row_c (i : Fin 3) : Continuous (fun w : Vec3 × ℝ ↦
        ∑ j : Fin 3, R w.1 w.2 i j * partialDeriv3D j (fun y ↦ φ y w.2 i) w.1) := by
      have ht (j : Fin 3) : Continuous (fun w : Vec3 × ℝ ↦
          R w.1 w.2 i j * partialDeriv3D j (fun y ↦ φ y w.2 i) w.1) :=
        (hR i j).continuous.mul (hpd_φ_un i j)
      have heq_r : (fun w : Vec3 × ℝ ↦
          ∑ j : Fin 3, R w.1 w.2 i j * partialDeriv3D j (fun y ↦ φ y w.2 i) w.1) =
          fun w ↦ R w.1 w.2 i 0 * partialDeriv3D 0 (fun y ↦ φ y w.2 i) w.1 +
            R w.1 w.2 i 1 * partialDeriv3D 1 (fun y ↦ φ y w.2 i) w.1 +
            R w.1 w.2 i 2 * partialDeriv3D 2 (fun y ↦ φ y w.2 i) w.1 := by
        ext w; rw [Fin.sum_univ_three]
      rw [heq_r]
      exact ((ht 0).add (ht 1)).add (ht 2)
    have heq_s : (Function.uncurry fun x t ↦
        ∑ i : Fin 3, ∑ j : Fin 3, R x t i j * partialDeriv3D j (fun y ↦ φ y t i) x) =
        fun w ↦ (∑ j : Fin 3, R w.1 w.2 0 j * partialDeriv3D j (fun y ↦ φ y w.2 0) w.1) +
          (∑ j : Fin 3, R w.1 w.2 1 j * partialDeriv3D j (fun y ↦ φ y w.2 1) w.1) +
          (∑ j : Fin 3, R w.1 w.2 2 j * partialDeriv3D j (fun y ↦ φ y w.2 2) w.1) := by
      ext ⟨x, t⟩; dsimp [Function.uncurry]; rw [Fin.sum_univ_three]
    rw [heq_s]
    exact ((row_c 0).add (row_c 1)).add (row_c 2)
  have hdt_zero_gt (t : ℝ) (ht : T + 1 ≤ |t|) (x : Vec3) : deriv (fun s ↦ φ x s) t = 0 := by
    have hgt : T < |t| := by linarith
    have hev : (fun s ↦ φ x s) =ᶠ[𝓝 t] fun _ ↦ (0 : Vec3) := by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hgt] with s hs
      exact hφ_supp x s (le_of_lt hs)
    exact (hev.deriv_eq).trans (deriv_const t (0 : Vec3))
  have hpd_zero_gt (t : ℝ) (ht : T + 1 ≤ |t|) (x : Vec3) (i j : Fin 3) :
      partialDeriv3D j (fun y ↦ φ y t i) x = 0 := by
    have hfi : (fun y ↦ φ y t i) = fun _ ↦ 0 := funext fun y ↦ by
      simp [hφ_supp y t (by linarith)]
    rw [hfi, partialDeriv3D_const]; rfl
  have hint1 : Integrable (fun t ↦ ∫ x in periodicCube 3 L,
      (⟪v x t, timeDeriv φ x t + convect3D (fun y ↦ v y t) (fun y ↦ φ y t) x⟫_ℝ -
       ⟪B x t, convect3D (fun y ↦ B y t) (fun y ↦ φ y t) x⟫_ℝ +
       p x t * div3D (fun y ↦ φ y t) x)) volume :=
    hsupp_zero hg1_cont fun t ht ↦ by
      have hφ_z : (fun y ↦ φ y t) = 0 := funext fun y ↦ hφ_supp y t (by linarith)
      have hcv_z (a : Vec3 → Vec3) (x : Vec3) : convect3D a (0 : Vec3 → Vec3) x = 0 := by
        ext k; simp [convect3D_apply]
      have hdv_z (x : Vec3) : div3D (0 : Vec3 → Vec3) x = 0 := by simp [div3D_apply]
      simp_rw [hφ_z, hcv_z, hdv_z, timeDeriv_apply, hdt_zero_gt t ht]
      simp
  have hint2 : Integrable (fun t ↦ ∫ x in periodicCube 3 L,
      ∑ i : Fin 3, ∑ j : Fin 3, R x t i j * partialDeriv3D j (fun y ↦ φ y t i) x) volume :=
    hsupp_zero hg2_cont fun t ht ↦ by
      simp only [hpd_zero_gt t ht, mul_zero, Finset.sum_const_zero, integral_zero]
  rw [integral_sub hint1 hint2, sub_eq_zero] at htime
  exact htime

/-- Weak magnetic induction identity of any smooth spatially $L$-periodic Faraday--Ohm pair
$(v, B)$ on `periodicCube 3 L` (`0 ≤ L`). -/
theorem IsRelaxedMHDSubsolution.weak_induction_eq {L : ℝ} (hL : 0 ≤ L)
    {v B : Vec3 → ℝ → Vec3} {p : Vec3 → ℝ → ℝ} {R : Vec3 → ℝ → Mat3}
    (hsub : IsRelaxedMHDSubsolution L v B p R) {φ : Vec3 → ℝ → Vec3}
    (hφ : IsPeriodicSpacetimeTestVec L φ) :
    ∫ t : ℝ, (∫ x in periodicCube 3 L,
      (⟪B x t, timeDeriv φ x t⟫_ℝ -
       ⟪cross3D (B x t) (v x t), curl3D (fun y ↦ φ y t) x⟫_ℝ)) = 0 := by
  rcases hsub with ⟨hFO_raw, _, _, hv_per, hB_per, _, _, _, _⟩
  have hFO := (isFaradayOhm_iff v B).mp hFO_raw
  have hφ_c1 : ContDiff ℝ 1 (Function.uncurry φ) := hφ.1.of_le (by simp)
  have htime := integral_time_inner_ibp hFO.2.1 hφ
  have hslice (t : ℝ) :
      ∫ x in periodicCube 3 L, (⟪timeDeriv B x t, φ x t⟫_ℝ + ⟪B x t, timeDeriv φ x t⟫_ℝ) =
      ∫ x in periodicCube 3 L,
        (⟪B x t, timeDeriv φ x t⟫_ℝ -
         ⟪cross3D (B x t) (v x t), curl3D (fun y ↦ φ y t) x⟫_ℝ) := by
    have hv_t : ContDiff ℝ 1 (fun x ↦ v x t) := contDiff_spaceSlice' hFO.1 t
    have hB_t : ContDiff ℝ 1 (fun x ↦ B x t) := contDiff_spaceSlice' hFO.2.1 t
    have hφ_t : ContDiff ℝ 1 (fun x ↦ φ x t) := contDiff_spaceSlice' hφ_c1 t
    have hcross_t : ContDiff ℝ 1 (fun x ↦ cross3D (B x t) (v x t)) := by
      have hcB (i : Fin 3) := (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).contDiff.comp hB_t
      have hcv (i : Fin 3) := (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).contDiff.comp hv_t
      refine (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.contDiff.comp
        (contDiff_pi.mpr fun k ↦ ?_)
      fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        cross3D_apply_zero, cross3D_apply_one, cross3D_apply_two]
      · exact ((hcB 1).mul (hcv 2)).sub ((hcB 2).mul (hcv 1))
      · exact ((hcB 2).mul (hcv 0)).sub ((hcB 0).mul (hcv 2))
      · exact ((hcB 0).mul (hcv 1)).sub ((hcB 1).mul (hcv 0))
    have hcross_per : IsCoordPeriodic L (fun x ↦ cross3D (B x t) (v x t)) :=
      (hB_per t).comp₂ (hv_per t) cross3D
    have hibp := integral_inner_curl3D_periodicCube hL hcross_t hφ_t hcross_per (hφ.2.1 t)
    have hpt (x : Vec3) : ⟪timeDeriv B x t, φ x t⟫_ℝ + ⟪B x t, timeDeriv φ x t⟫_ℝ =
        ⟪B x t, timeDeriv φ x t⟫_ℝ - ⟪curl3D (fun y ↦ cross3D (B y t) (v y t)) x, φ x t⟫_ℝ := by
      have heq_dt : timeDeriv B x t = -curl3D (fun y ↦ cross3D (B y t) (v y t)) x :=
        eq_neg_of_add_eq_zero_left (hFO.2.2.2.2 x t)
      rw [heq_dt, inner_neg_left]; ring
    have hdt_φ_cont : Continuous (fun x ↦ timeDeriv φ x t) :=
      (continuous_uncurry_timeDeriv hφ_c1).comp (continuous_id.prodMk continuous_const)
    have hcurl_cont (G : Vec3 → Vec3) (hG : ContDiff ℝ 1 G) : Continuous (curl3D G) := by
      have hp (i j : Fin 3) : Continuous (partialDeriv3D i (fun y ↦ G y j)) := by
        rw [partialDeriv3D_def]
        exact ((ContinuousLinearMap.apply ℝ ℝ (basisVec3D i)).contDiff.comp
          (((EuclideanSpace.proj j : Vec3 →L[ℝ] ℝ).contDiff.comp hG).fderiv_right
            (m := 0) le_rfl)).continuous
      refine (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.continuous.comp
        (continuous_pi fun k ↦ ?_)
      fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        curl3D_apply_zero, curl3D_apply_one, curl3D_apply_two]
      · exact (hp 1 2).sub (hp 2 1)
      · exact (hp 2 0).sub (hp 0 2)
      · exact (hp 0 1).sub (hp 1 0)
    have hint1 := PDE.continuousOn_integrableOn_periodicCube (d := 3) (F := ℝ) (L := L)
      (Continuous.inner (𝕜 := ℝ) hB_t.continuous hdt_φ_cont).continuousOn
    have hint2 := PDE.continuousOn_integrableOn_periodicCube (d := 3) (F := ℝ) (L := L)
      (Continuous.inner (𝕜 := ℝ) (hcurl_cont _ hcross_t) hφ_t.continuous).continuousOn
    have hint3 := PDE.continuousOn_integrableOn_periodicCube (d := 3) (F := ℝ) (L := L)
      (Continuous.inner (𝕜 := ℝ) hcross_t.continuous (hcurl_cont _ hφ_t)).continuousOn
    simp_rw [hpt]
    rw [integral_sub hint1 hint2, hibp, ← integral_sub hint1 hint3]
  simpa only [hslice] using htime

/-- Every classical $C^1$ spatially $L$-periodic Ideal MHD solution is a distributional weak
solution (`0 ≤ L`). -/
theorem IsClassicalIdealMHD.isWeakIdealMHD {L : ℝ} (hL : 0 ≤ L)
    {v B : Vec3 → ℝ → Vec3} {p : Vec3 → ℝ → ℝ} (h : IsClassicalIdealMHD L v B p) :
    IsWeakIdealMHD L v B p := by
  have hsub := h.isRelaxedMHDSubsolution_zero
  rcases (isClassicalIdealMHD_iff L v B p).mp h with ⟨hFO_raw, hp, hv_per, hB_per, hp_per, _⟩
  rcases (isFaradayOhm_iff v B).mp hFO_raw with ⟨hv, hB, hdiv_v, hdiv_B, _⟩
  refine ⟨hv.continuous, hB.continuous, hp.continuous,
    hv_per, hB_per, hp_per, ?_, ?_, ?_, ?_⟩
  · intro t ψ hψ hψ_per
    have hibp := integral_inner_grad3D_periodicCube hL hψ (contDiff_spaceSlice' hv t)
      hψ_per (hv_per t)
    have hcomm : (fun x ↦ ⟪v x t, grad3D ψ x⟫_ℝ) = fun x ↦ ⟪grad3D ψ x, v x t⟫_ℝ := by
      ext x; exact real_inner_comm _ _
    rw [hcomm, hibp]
    simp_rw [hdiv_v _ t, mul_zero, integral_zero, neg_zero]
  · intro t ψ hψ hψ_per
    have hibp := integral_inner_grad3D_periodicCube hL hψ (contDiff_spaceSlice' hB t)
      hψ_per (hB_per t)
    have hcomm : (fun x ↦ ⟪B x t, grad3D ψ x⟫_ℝ) = fun x ↦ ⟪grad3D ψ x, B x t⟫_ℝ := by
      ext x; exact real_inner_comm _ _
    rw [hcomm, hibp]
    simp_rw [hdiv_B _ t, mul_zero, integral_zero, neg_zero]
  · intro φ hφ
    simpa using hsub.weak_momentum_eq hL hφ
  · intro φ hφ
    exact hsub.weak_induction_eq hL hφ

private lemma tendsto_setIntegral_periodicCube_of_tendstoUniformlyOn {L : ℝ}
    {f : ℕ → Vec3 → ℝ} {g : Vec3 → ℝ}
    (hf_cont : ∀ n, ContinuousOn (f n) (periodicCube 3 L))
    (hg_cont : ContinuousOn g (periodicCube 3 L))
    (hunif : TendstoUniformlyOn f g atTop (periodicCube 3 L)) :
    Tendsto (fun n ↦ ∫ x in periodicCube 3 L, f n x) atTop
      (𝓝 (∫ x in periodicCube 3 L, g x)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let V := volume.real (periodicCube 3 L)
  have hV_nonneg : 0 ≤ V := ENNReal.toReal_nonneg
  have hδ : 0 < ε / (V + 1) := div_pos hε (by linarith)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif (ε / (V + 1)) hδ] with n hn
  rw [Real.dist_eq, ← integral_sub (PDE.continuousOn_integrableOn_periodicCube (hf_cont n))
    (PDE.continuousOn_integrableOn_periodicCube hg_cont)]
  have hle : |∫ x in periodicCube 3 L, (f n x - g x)| ≤
      ∫ x in periodicCube 3 L, (ε / (V + 1)) := by
    refine abs_integral_le_integral_abs.trans ?_
    refine setIntegral_mono_on
      ((PDE.continuousOn_integrableOn_periodicCube (hf_cont n)).sub
        (PDE.continuousOn_integrableOn_periodicCube hg_cont)).norm
      (integrableOn_const (PDE.isCompact_periodicCube 3 L).measure_lt_top.ne)
      (PDE.measurableSet_periodicCube 3 L) fun x hx ↦ ?_
    have hnx := hn x hx
    rw [dist_comm, Real.dist_eq] at hnx
    exact hnx.le
  rw [setIntegral_const, smul_eq_mul, mul_comm] at hle
  have hlt : ε / (V + 1) * V < ε := by
    have h1 : V < V + 1 := by linarith
    calc ε / (V + 1) * V < ε / (V + 1) * (V + 1) :=
          mul_lt_mul_of_pos_left h1 hδ
      _ = ε := div_mul_cancel₀ ε (by linarith)
  exact lt_of_le_of_lt hle hlt

private lemma tendsto_spacetime_integral_of_tendstoUniformlyOn {L T : ℝ}
    {F_seq : ℕ → Vec3 → ℝ → ℝ} {F_lim : Vec3 → ℝ → ℝ}
    (hseq_cont : ∀ n, Continuous (Function.uncurry (F_seq n)))
    (hlim_cont : Continuous (Function.uncurry F_lim))
    (hseq_supp : ∀ n t, T ≤ |t| → (∀ x, F_seq n x t = 0))
    (hlim_supp : ∀ t, T ≤ |t| → (∀ x, F_lim x t = 0))
    (hunif : TendstoUniformlyOn (fun n z ↦ F_seq n z.1 z.2) (fun z ↦ F_lim z.1 z.2)
      atTop (periodicCube 3 L ×ˢ Set.Icc (-T) T)) :
    Tendsto (fun n ↦ ∫ t : ℝ, (∫ x in periodicCube 3 L, F_seq n x t)) atTop
      (𝓝 (∫ t : ℝ, (∫ x in periodicCube 3 L, F_lim x t))) := by
  have htrim (H : Vec3 → ℝ → ℝ) (hH_supp : ∀ t, T ≤ |t| → ∀ x, H x t = 0) :
      (∫ t : ℝ, (∫ x in periodicCube 3 L, H x t)) =
        ∫ t in Set.Icc (-T) T, (∫ x in periodicCube 3 L, H x t) := by
    symm
    refine MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ ?_
    have hgt : T ≤ |t| := by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
      rcases ht with h1 | h2
      · exact (lt_neg.mp h1).le.trans (neg_le_abs t)
      · exact h2.le.trans (le_abs_self t)
    simp [hH_supp t hgt]
  simp_rw [htrim _ (fun t ht ↦ hseq_supp _ t ht), htrim F_lim hlim_supp]
  rw [Metric.tendsto_nhds]
  intro ε hε
  let V := volume.real (periodicCube 3 L)
  let W := volume.real (Set.Icc (-T) T)
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  have hW : 0 ≤ W := ENNReal.toReal_nonneg
  have hden_pos : 0 < (V + 1) * (W + 1) := mul_pos (by linarith) (by linarith)
  let η := ε / ((V + 1) * (W + 1))
  have hη : 0 < η := div_pos hε hden_pos
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif η hη] with n hn
  have hslice_cont (H : Vec3 → ℝ → ℝ) (hH : Continuous (Function.uncurry H)) :
      Continuous (fun t ↦ ∫ x in periodicCube 3 L, H x t) := by
    rw [← continuousOn_univ]
    exact PDE.continuousOn_integral_periodicCube (d := 3) (F := ℝ) isOpen_univ hH.continuousOn
  have hint_n : IntegrableOn (fun t ↦ ∫ x in periodicCube 3 L, F_seq n x t)
      (Set.Icc (-T) T) volume :=
    (hslice_cont _ (hseq_cont n)).continuousOn.integrableOn_compact isCompact_Icc
  have hint_l : IntegrableOn (fun t ↦ ∫ x in periodicCube 3 L, F_lim x t)
      (Set.Icc (-T) T) volume :=
    (hslice_cont _ hlim_cont).continuousOn.integrableOn_compact isCompact_Icc
  rw [Real.dist_eq, ← integral_sub hint_n hint_l]
  have hinner_le (t : ℝ) (ht : t ∈ Set.Icc (-T) T) :
      |(∫ x in periodicCube 3 L, F_seq n x t) - (∫ x in periodicCube 3 L, F_lim x t)| ≤
        η * V := by
    have hsn : IntegrableOn (fun x ↦ F_seq n x t) (periodicCube 3 L) volume :=
      PDE.continuousOn_integrableOn_periodicCube (d := 3) (F := ℝ)
        ((hseq_cont n).comp (continuous_id.prodMk continuous_const)).continuousOn
    have hsl : IntegrableOn (fun x ↦ F_lim x t) (periodicCube 3 L) volume :=
      PDE.continuousOn_integrableOn_periodicCube (d := 3) (F := ℝ)
        (hlim_cont.comp (continuous_id.prodMk continuous_const)).continuousOn
    rw [← integral_sub hsn hsl]
    have hle : |∫ x in periodicCube 3 L, (F_seq n x t - F_lim x t)| ≤
        ∫ x in periodicCube 3 L, η := by
      refine abs_integral_le_integral_abs.trans ?_
      refine setIntegral_mono_on (hsn.sub hsl).norm
        (integrableOn_const (PDE.isCompact_periodicCube 3 L).measure_lt_top.ne)
        (PDE.measurableSet_periodicCube 3 L) fun x hx ↦ ?_
      have hnx := hn (x, t) ⟨hx, ht⟩
      rw [dist_comm, Real.dist_eq] at hnx
      exact hnx.le
    rw [setIntegral_const, smul_eq_mul, mul_comm] at hle
    exact hle
  have houter_le : |∫ t in Set.Icc (-T) T,
      ((∫ x in periodicCube 3 L, F_seq n x t) - (∫ x in periodicCube 3 L, F_lim x t))| ≤
      (η * V) * W := by
    have hle : |∫ t in Set.Icc (-T) T,
        ((∫ x in periodicCube 3 L, F_seq n x t) - (∫ x in periodicCube 3 L, F_lim x t))| ≤
        ∫ t in Set.Icc (-T) T, (η * V) := by
      refine abs_integral_le_integral_abs.trans ?_
      exact setIntegral_mono_on (hint_n.sub hint_l).norm
        (integrableOn_const isCompact_Icc.measure_lt_top.ne)
        measurableSet_Icc hinner_le
    rw [setIntegral_const, smul_eq_mul, mul_comm] at hle
    exact hle
  have hstrict : (η * V) * W < ε := by
    have hVW : V * W < (V + 1) * (W + 1) := by nlinarith
    calc (η * V) * W = η * (V * W) := by ring
      _ < η * ((V + 1) * (W + 1)) := mul_lt_mul_of_pos_left hVW hη
      _ = ε := div_mul_cancel₀ ε hden_pos.ne'
  exact lt_of_le_of_lt houter_le hstrict

private lemma tendstoUniformlyOn_const_real {α : Type*} {K : Set α} (g : α → ℝ) :
    TendstoUniformlyOn (fun _ : ℕ ↦ g) g atTop K := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  exact Eventually.of_forall fun _ _ _ ↦ by simp [hε]

private lemma tendstoUniformlyOn_add_real {α : Type*} {K : Set α}
    {f₁ g₁ : ℕ → α → ℝ} {f₀ g₀ : α → ℝ}
    (hf : TendstoUniformlyOn f₁ f₀ atTop K) (hg : TendstoUniformlyOn g₁ g₀ atTop K) :
    TendstoUniformlyOn (fun n z ↦ f₁ n z + g₁ n z) (fun z ↦ f₀ z + g₀ z) atTop K := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hf (ε / 2) (half_pos hε),
    Metric.tendstoUniformlyOn_iff.mp hg (ε / 2) (half_pos hε)] with n hnf hng z hz
  rw [dist_comm, Real.dist_eq]
  have h1 : |f₁ n z - f₀ z| < ε / 2 := by
    have h := hnf z hz; rw [dist_comm, Real.dist_eq] at h; exact h
  have h2 : |g₁ n z - g₀ z| < ε / 2 := by
    have h := hng z hz; rw [dist_comm, Real.dist_eq] at h; exact h
  calc |(f₁ n z + g₁ n z) - (f₀ z + g₀ z)|
      = |(f₁ n z - f₀ z) + (g₁ n z - g₀ z)| := by ring_nf
    _ ≤ |f₁ n z - f₀ z| + |g₁ n z - g₀ z| := abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := add_halves ε

private lemma tendstoUniformlyOn_sub_real {α : Type*} {K : Set α}
    {f₁ g₁ : ℕ → α → ℝ} {f₀ g₀ : α → ℝ}
    (hf : TendstoUniformlyOn f₁ f₀ atTop K) (hg : TendstoUniformlyOn g₁ g₀ atTop K) :
    TendstoUniformlyOn (fun n z ↦ f₁ n z - g₁ n z) (fun z ↦ f₀ z - g₀ z) atTop K := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hf (ε / 2) (half_pos hε),
    Metric.tendstoUniformlyOn_iff.mp hg (ε / 2) (half_pos hε)] with n hnf hng z hz
  rw [dist_comm, Real.dist_eq]
  have h1 : |f₁ n z - f₀ z| < ε / 2 := by
    have h := hnf z hz; rw [dist_comm, Real.dist_eq] at h; exact h
  have h2 : |g₁ n z - g₀ z| < ε / 2 := by
    have h := hng z hz; rw [dist_comm, Real.dist_eq] at h; exact h
  calc |(f₁ n z - g₁ n z) - (f₀ z - g₀ z)|
      = |(f₁ n z - f₀ z) - (g₁ n z - g₀ z)| := by ring_nf
    _ ≤ |f₁ n z - f₀ z| + |g₁ n z - g₀ z| := abs_sub _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := add_halves ε

private lemma tendstoUniformlyOn_mul_of_isCompact {α : Type*} [TopologicalSpace α] {K : Set α}
    (hK : IsCompact K) {f₁ g₁ : ℕ → α → ℝ} {f₀ g₀ : α → ℝ}
    (hf₀_c : ContinuousOn f₀ K) (hg₀_c : ContinuousOn g₀ K)
    (hf_u : TendstoUniformlyOn f₁ f₀ atTop K) (hg_u : TendstoUniformlyOn g₁ g₀ atTop K) :
    TendstoUniformlyOn (fun n z ↦ f₁ n z * g₁ n z) (fun z ↦ f₀ z * g₀ z) atTop K := by
  obtain ⟨Cf, hCf⟩ := hK.exists_bound_of_continuousOn hf₀_c
  obtain ⟨Cg, hCg⟩ := hK.exists_bound_of_continuousOn hg₀_c
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let Bnd := max Cf 1 + max Cg 1 + 2
  have hBnd : 0 < Bnd := by positivity
  have hη : 0 < min 1 (ε / Bnd) := lt_min zero_lt_one (div_pos hε hBnd)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hf_u _ hη,
    Metric.tendstoUniformlyOn_iff.mp hg_u _ hη] with n hnf hng z hz
  rw [dist_comm, Real.dist_eq]
  have hdf : |f₁ n z - f₀ z| < min 1 (ε / Bnd) := by
    have h := hnf z hz; rw [dist_comm, Real.dist_eq] at h; exact h
  have hdg : |g₁ n z - g₀ z| < min 1 (ε / Bnd) := by
    have h := hng z hz; rw [dist_comm, Real.dist_eq] at h; exact h
  have hf₁_le : |f₁ n z| ≤ max Cf 1 + 1 := by
    have h1 : |f₀ z| ≤ max Cf 1 := (hCf z hz).trans (le_max_left _ _)
    have h2 : |f₁ n z - f₀ z| ≤ 1 := hdf.le.trans (min_le_left _ _)
    calc |f₁ n z| = |(f₁ n z - f₀ z) + f₀ z| := by ring_nf
      _ ≤ |f₁ n z - f₀ z| + |f₀ z| := abs_add_le _ _
      _ ≤ 1 + max Cf 1 := add_le_add h2 h1
      _ = max Cf 1 + 1 := add_comm _ _
  have hg₀_le : |g₀ z| ≤ max Cg 1 := (hCg z hz).trans (le_max_left _ _)
  have hsplit : f₁ n z * g₁ n z - f₀ z * g₀ z =
      f₁ n z * (g₁ n z - g₀ z) + (f₁ n z - f₀ z) * g₀ z := by ring
  rw [hsplit]
  have hle1 : |f₁ n z * (g₁ n z - g₀ z)| ≤ (max Cf 1 + 1) * (ε / Bnd) := by
    rw [abs_mul]
    exact mul_le_mul hf₁_le (hdg.le.trans (min_le_right _ _)) (abs_nonneg _) (by positivity)
  have hle2 : |(f₁ n z - f₀ z) * g₀ z| ≤ (ε / Bnd) * max Cg 1 := by
    rw [abs_mul]
    exact mul_le_mul (hdf.le.trans (min_le_right _ _)) hg₀_le (abs_nonneg _) (by positivity)
  have hsum_lt : (max Cf 1 + 1) * (ε / Bnd) + (ε / Bnd) * max Cg 1 < ε := by
    have hlt_b : max Cf 1 + 1 + max Cg 1 < Bnd := by simp [Bnd]; linarith
    calc (max Cf 1 + 1) * (ε / Bnd) + (ε / Bnd) * max Cg 1
        = (max Cf 1 + 1 + max Cg 1) * (ε / Bnd) := by ring
      _ < Bnd * (ε / Bnd) := mul_lt_mul_of_pos_right hlt_b (div_pos hε hBnd)
      _ = ε := mul_div_cancel₀ ε hBnd.ne'
  exact lt_of_le_of_lt ((abs_add_le _ _).trans (add_le_add hle1 hle2)) hsum_lt

/-- **Weak-limit theorem for relaxed MHD subsolutions**: if a sequence of smooth spatially
$L$-periodic relaxed MHD subsolutions $(v_n, B_n, p_n, R_n)$ (`0 ≤ L`) converges uniformly on
`periodicCube 3 L × [-T, T]` for every $T > 0$ to continuous spatially $L$-periodic fields
$(v, B, p, 0)$, then $(v, B, p)$ is a distributional weak solution of Ideal MHD. -/
theorem isWeakIdealMHD_of_tendstoUniformlyOn_relaxedSubsolution {L : ℝ} (hL : 0 ≤ L)
    {v_seq B_seq : ℕ → Vec3 → ℝ → Vec3} {p_seq : ℕ → Vec3 → ℝ → ℝ}
    {R_seq : ℕ → Vec3 → ℝ → Mat3}
    {v B : Vec3 → ℝ → Vec3} {p : Vec3 → ℝ → ℝ}
    (hsub : ∀ n, IsRelaxedMHDSubsolution L (v_seq n) (B_seq n) (p_seq n) (R_seq n))
    (hv_cont : Continuous (Function.uncurry v))
    (hB_cont : Continuous (Function.uncurry B))
    (hp_cont : Continuous (Function.uncurry p))
    (hv_per : ∀ t, IsCoordPeriodic L (fun x ↦ v x t))
    (hB_per : ∀ t, IsCoordPeriodic L (fun x ↦ B x t))
    (hp_per : ∀ t, IsCoordPeriodic L (fun x ↦ p x t))
    (hv_lim : ∀ T > 0, TendstoUniformlyOn (fun n z ↦ v_seq n z.1 z.2) (fun z ↦ v z.1 z.2)
      atTop (periodicCube 3 L ×ˢ Set.Icc (-T) T))
    (hB_lim : ∀ T > 0, TendstoUniformlyOn (fun n z ↦ B_seq n z.1 z.2) (fun z ↦ B z.1 z.2)
      atTop (periodicCube 3 L ×ˢ Set.Icc (-T) T))
    (hp_lim : ∀ T > 0, TendstoUniformlyOn (fun n z ↦ p_seq n z.1 z.2) (fun z ↦ p z.1 z.2)
      atTop (periodicCube 3 L ×ˢ Set.Icc (-T) T))
    (hR_lim : ∀ T > 0, ∀ i j : Fin 3,
      TendstoUniformlyOn (fun n z ↦ R_seq n z.1 z.2 i j) (fun _ ↦ (0 : ℝ))
        atTop (periodicCube 3 L ×ˢ Set.Icc (-T) T)) :
    IsWeakIdealMHD L v B p := by
  have hgrad_c {ψ : Vec3 → ℝ} (hψ : ContDiff ℝ 1 ψ) : Continuous (grad3D ψ) := by
    rw [grad3D_def]
    refine (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.continuous.comp
      (continuous_pi fun i ↦ ?_)
    rw [partialDeriv3D_def]
    exact ((ContinuousLinearMap.apply ℝ ℝ (basisVec3D i)).contDiff.comp
      (hψ.fderiv_right (m := 0) le_rfl)).continuous
  have hFO_n (n : ℕ) := (isFaradayOhm_iff (v_seq n) (B_seq n)).mp (hsub n).1
  refine ⟨hv_cont, hB_cont, hp_cont, hv_per, hB_per, hp_per, ?_, ?_, ?_, ?_⟩
  · intro t ψ hψ hψ_per
    let T := |t| + 1
    have hT : 0 < T := by positivity
    have ht_mem : t ∈ Set.Icc (-T) T := by
      constructor <;> [linarith [neg_abs_le t]; linarith [le_abs_self t]]
    obtain ⟨Mψ, hMψ⟩ := (PDE.isCompact_periodicCube 3 L).exists_bound_of_continuousOn
      (hgrad_c hψ).continuousOn
    have hunif : TendstoUniformlyOn (fun n x ↦ ⟪v_seq n x t, grad3D ψ x⟫_ℝ)
        (fun x ↦ ⟪v x t, grad3D ψ x⟫_ℝ) atTop (periodicCube 3 L) := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      have hMpos : 0 < max Mψ 1 := lt_max_of_lt_right zero_lt_one
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hv_lim T hT)
        (ε / max Mψ 1) (div_pos hε hMpos)] with n hn x hx
      rw [dist_comm, Real.dist_eq, ← inner_sub_left]
      have hnx := hn (x, t) ⟨hx, ht_mem⟩
      rw [dist_comm, dist_eq_norm] at hnx
      calc |⟪v_seq n x t - v x t, grad3D ψ x⟫_ℝ|
          ≤ ‖v_seq n x t - v x t‖ * ‖grad3D ψ x‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖v_seq n x t - v x t‖ * max Mψ 1 :=
          mul_le_mul_of_nonneg_left ((hMψ x hx).trans (le_max_left _ _)) (norm_nonneg _)
        _ < (ε / max Mψ 1) * max Mψ 1 := mul_lt_mul_of_pos_right hnx hMpos
        _ = ε := div_mul_cancel₀ ε hMpos.ne'
    have hzero_n (n : ℕ) : ∫ x in periodicCube 3 L, ⟪v_seq n x t, grad3D ψ x⟫_ℝ = 0 := by
      have hibp := integral_inner_grad3D_periodicCube hL hψ
        (contDiff_spaceSlice' (hFO_n n).1 t) hψ_per ((hsub n).2.2.2.1 t)
      have hcomm : (fun x ↦ ⟪v_seq n x t, grad3D ψ x⟫_ℝ) =
          fun x ↦ ⟪grad3D ψ x, v_seq n x t⟫_ℝ := funext fun _ ↦ real_inner_comm _ _
      rw [hcomm, hibp]
      simp_rw [(hFO_n n).2.2.1 _ t, mul_zero, integral_zero, neg_zero]
    have htend := tendsto_setIntegral_periodicCube_of_tendstoUniformlyOn
      (f := fun n x ↦ ⟪v_seq n x t, grad3D ψ x⟫_ℝ)
      (g := fun x ↦ ⟪v x t, grad3D ψ x⟫_ℝ)
      (fun n ↦ (Continuous.inner (𝕜 := ℝ)
        ((hFO_n n).1.continuous.comp (continuous_id.prodMk continuous_const))
        (hgrad_c hψ)).continuousOn)
      (Continuous.inner (𝕜 := ℝ)
        (hv_cont.comp (continuous_id.prodMk continuous_const)) (hgrad_c hψ)).continuousOn
      hunif
    simp_rw [hzero_n] at htend
    exact (tendsto_nhds_unique htend tendsto_const_nhds)
  · intro t ψ hψ hψ_per
    let T := |t| + 1
    have hT : 0 < T := by positivity
    have ht_mem : t ∈ Set.Icc (-T) T := by
      constructor <;> [linarith [neg_abs_le t]; linarith [le_abs_self t]]
    obtain ⟨Mψ, hMψ⟩ := (PDE.isCompact_periodicCube 3 L).exists_bound_of_continuousOn
      (hgrad_c hψ).continuousOn
    have hunif : TendstoUniformlyOn (fun n x ↦ ⟪B_seq n x t, grad3D ψ x⟫_ℝ)
        (fun x ↦ ⟪B x t, grad3D ψ x⟫_ℝ) atTop (periodicCube 3 L) := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      have hMpos : 0 < max Mψ 1 := lt_max_of_lt_right zero_lt_one
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hB_lim T hT)
        (ε / max Mψ 1) (div_pos hε hMpos)] with n hn x hx
      rw [dist_comm, Real.dist_eq, ← inner_sub_left]
      have hnx := hn (x, t) ⟨hx, ht_mem⟩
      rw [dist_comm, dist_eq_norm] at hnx
      calc |⟪B_seq n x t - B x t, grad3D ψ x⟫_ℝ|
          ≤ ‖B_seq n x t - B x t‖ * ‖grad3D ψ x‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖B_seq n x t - B x t‖ * max Mψ 1 :=
          mul_le_mul_of_nonneg_left ((hMψ x hx).trans (le_max_left _ _)) (norm_nonneg _)
        _ < (ε / max Mψ 1) * max Mψ 1 := mul_lt_mul_of_pos_right hnx hMpos
        _ = ε := div_mul_cancel₀ ε hMpos.ne'
    have hzero_n (n : ℕ) : ∫ x in periodicCube 3 L, ⟪B_seq n x t, grad3D ψ x⟫_ℝ = 0 := by
      have hibp := integral_inner_grad3D_periodicCube hL hψ
        (contDiff_spaceSlice' (hFO_n n).2.1 t) hψ_per ((hsub n).2.2.2.2.1 t)
      have hcomm : (fun x ↦ ⟪B_seq n x t, grad3D ψ x⟫_ℝ) =
          fun x ↦ ⟪grad3D ψ x, B_seq n x t⟫_ℝ := funext fun _ ↦ real_inner_comm _ _
      rw [hcomm, hibp]
      simp_rw [(hFO_n n).2.2.2.1 _ t, mul_zero, integral_zero, neg_zero]
    have htend := tendsto_setIntegral_periodicCube_of_tendstoUniformlyOn
      (f := fun n x ↦ ⟪B_seq n x t, grad3D ψ x⟫_ℝ)
      (g := fun x ↦ ⟪B x t, grad3D ψ x⟫_ℝ)
      (fun n ↦ (Continuous.inner (𝕜 := ℝ)
        ((hFO_n n).2.1.continuous.comp (continuous_id.prodMk continuous_const))
        (hgrad_c hψ)).continuousOn)
      (Continuous.inner (𝕜 := ℝ)
        (hB_cont.comp (continuous_id.prodMk continuous_const)) (hgrad_c hψ)).continuousOn
      hunif
    simp_rw [hzero_n] at htend
    exact (tendsto_nhds_unique htend tendsto_const_nhds)
  · intro φ hφ
    rcases hφ.2.2 with ⟨T₀, hT₀, hφ_supp⟩
    let T := T₀ + 1
    have hT : 0 < T := by linarith
    have hφ_c1 : ContDiff ℝ 1 (Function.uncurry φ) := hφ.1.of_le (by simp)
    let K := periodicCube 3 L ×ˢ Set.Icc (-T) T
    have hK : IsCompact K := (PDE.isCompact_periodicCube 3 L).prod isCompact_Icc
    have hdt_φ_un := continuous_uncurry_timeDeriv hφ_c1
    have hpd_φ_un := continuous_uncurry_partialDeriv3D hφ_c1
    have hdiv_φ_un : Continuous (Function.uncurry fun x t ↦ div3D (fun y ↦ φ y t) x) := by
      have heq : (Function.uncurry fun x t ↦ div3D (fun y ↦ φ y t) x) = fun w ↦
          partialDeriv3D 0 (fun y ↦ φ y w.2 0) w.1 +
            partialDeriv3D 1 (fun y ↦ φ y w.2 1) w.1 +
            partialDeriv3D 2 (fun y ↦ φ y w.2 2) w.1 := by
        ext ⟨x, t⟩; dsimp [Function.uncurry]; rw [div3D_apply, Fin.sum_univ_three]
      rw [heq]
      exact ((hpd_φ_un 0 0).add (hpd_φ_un 1 1)).add (hpd_φ_un 2 2)
    let M_integrand (u b : Vec3 → ℝ → Vec3) (q : Vec3 → ℝ → ℝ) (x : Vec3) (t : ℝ) : ℝ :=
      ⟪u x t, timeDeriv φ x t + convect3D (fun y ↦ u y t) (fun y ↦ φ y t) x⟫_ℝ -
        ⟪b x t, convect3D (fun y ↦ b y t) (fun y ↦ φ y t) x⟫_ℝ +
        q x t * div3D (fun y ↦ φ y t) x
    have hM_cont (u b : Vec3 → ℝ → Vec3) (q : Vec3 → ℝ → ℝ)
        (hu : Continuous (Function.uncurry u)) (hb : Continuous (Function.uncurry b))
        (hq : Continuous (Function.uncurry q)) :
        Continuous (Function.uncurry (M_integrand u b q)) := by
      have hconv (a : Vec3 → ℝ → Vec3) (ha : Continuous (Function.uncurry a)) :
          Continuous (Function.uncurry fun x t ↦ convect3D (fun y ↦ a y t) (fun y ↦ φ y t) x) := by
        refine (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.continuous.comp
          (continuous_pi fun i ↦ ?_)
        have ht (j : Fin 3) :=
          (hpd_φ_un i j).mul ((EuclideanSpace.proj j : Vec3 →L[ℝ] ℝ).continuous.comp ha)
        have heq : (fun w : Vec3 × ℝ ↦
            (convect3D (fun y ↦ a y w.2) (fun y ↦ φ y w.2) w.1).ofLp i) = fun w ↦
            partialDeriv3D 0 (fun y ↦ φ y w.2 i) w.1 * a w.1 w.2 0 +
              partialDeriv3D 1 (fun y ↦ φ y w.2 i) w.1 * a w.1 w.2 1 +
              partialDeriv3D 2 (fun y ↦ φ y w.2 i) w.1 * a w.1 w.2 2 := by
          ext ⟨x, t⟩; rw [convect3D_apply, Fin.sum_univ_three]
        rw [heq]
        exact ((ht 0).add (ht 1)).add (ht 2)
      exact ((Continuous.inner (𝕜 := ℝ) hu (hdt_φ_un.add (hconv u hu))).sub
        (Continuous.inner (𝕜 := ℝ) hb (hconv b hb))).add (hq.mul hdiv_φ_un)
    have hdt_zero (t : ℝ) (ht : T ≤ |t|) (x : Vec3) : deriv (fun s ↦ φ x s) t = 0 := by
      have hgt : T₀ < |t| := by linarith
      have hev : (fun s ↦ φ x s) =ᶠ[𝓝 t] fun _ ↦ (0 : Vec3) := by
        filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hgt] with s hs
        exact hφ_supp x s (le_of_lt hs)
      exact (hev.deriv_eq).trans (deriv_const t (0 : Vec3))
    have hpd_zero (t : ℝ) (ht : T ≤ |t|) (x : Vec3) (i j : Fin 3) :
        partialDeriv3D j (fun y ↦ φ y t i) x = 0 := by
      have hfi : (fun y ↦ φ y t i) = fun _ ↦ 0 := funext fun y ↦ by
        simp [hφ_supp y t (by linarith)]
      rw [hfi, partialDeriv3D_const]; rfl
    have hM_supp (u b : Vec3 → ℝ → Vec3) (q : Vec3 → ℝ → ℝ) (t : ℝ) (ht : T ≤ |t|) (x : Vec3) :
        M_integrand u b q x t = 0 := by
      have hφ_z : (fun y ↦ φ y t) = 0 := funext fun y ↦ hφ_supp y t (by linarith)
      have hcv_z (a : Vec3 → Vec3) : convect3D a (0 : Vec3 → Vec3) x = 0 := by
        ext k; simp [convect3D_apply]
      have hdv_z : div3D (0 : Vec3 → Vec3) x = 0 := by simp [div3D_apply]
      dsimp only [M_integrand]
      rw [hφ_z, hcv_z, hcv_z, hdv_z, timeDeriv_apply, hdt_zero t ht x]
      simp
    have hv_u := hv_lim T hT
    have hB_u := hB_lim T hT
    have hp_u := hp_lim T hT
    have hcoord_u {a_seq : ℕ → Vec3 → ℝ → Vec3} {a : Vec3 → ℝ → Vec3}
        (ha : TendstoUniformlyOn (fun n (z : Vec3 × ℝ) ↦ a_seq n z.1 z.2)
          (fun z ↦ a z.1 z.2) atTop K) (i : Fin 3) :
        TendstoUniformlyOn (fun n (z : Vec3 × ℝ) ↦ a_seq n z.1 z.2 i)
          (fun z ↦ a z.1 z.2 i) atTop K :=
      (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).uniformContinuous.comp_tendstoUniformlyOn ha
    have hsum3_u {f_s : Fin 3 → ℕ → Vec3 × ℝ → ℝ} {f_0 : Fin 3 → Vec3 × ℝ → ℝ}
        (hf : ∀ i, TendstoUniformlyOn (f_s i) (f_0 i) atTop K) :
        TendstoUniformlyOn (fun n z ↦ ∑ i : Fin 3, f_s i n z)
          (fun z ↦ ∑ i : Fin 3, f_0 i z) atTop K := by
      simpa only [Fin.sum_univ_three] using
        tendstoUniformlyOn_add_real (tendstoUniformlyOn_add_real (hf 0) (hf 1)) (hf 2)
    have hconv_term_u {a_seq : ℕ → Vec3 → ℝ → Vec3} {a : Vec3 → ℝ → Vec3}
        (ha_c : Continuous (Function.uncurry a))
        (ha_u : TendstoUniformlyOn (fun n (z : Vec3 × ℝ) ↦ a_seq n z.1 z.2)
          (fun z ↦ a z.1 z.2) atTop K) :
        TendstoUniformlyOn
          (fun n (z : Vec3 × ℝ) ↦
            ⟪a_seq n z.1 z.2, convect3D (fun y ↦ a_seq n y z.2) (fun y ↦ φ y z.2) z.1⟫_ℝ)
          (fun z ↦ ⟪a z.1 z.2, convect3D (fun y ↦ a y z.2) (fun y ↦ φ y z.2) z.1⟫_ℝ)
          atTop K := by
      have heq_inner (u : Vec3 → ℝ → Vec3) (z : Vec3 × ℝ) :
          ⟪u z.1 z.2, convect3D (fun y ↦ u y z.2) (fun y ↦ φ y z.2) z.1⟫_ℝ =
            ∑ i : Fin 3, ∑ j : Fin 3,
              (u z.1 z.2 i * u z.1 z.2 j) * partialDeriv3D j (fun y ↦ φ y z.2 i) z.1 := by
        rw [PiLp.inner_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [convect3D_apply, RCLike.inner_apply, conj_trivial, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
      simp_rw [heq_inner]
      refine hsum3_u fun i ↦ hsum3_u fun j ↦ ?_
      have hai_c : ContinuousOn (fun z : Vec3 × ℝ ↦ a z.1 z.2 i) K :=
        ((EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).continuous.comp ha_c).continuousOn
      have haj_c : ContinuousOn (fun z : Vec3 × ℝ ↦ a z.1 z.2 j) K :=
        ((EuclideanSpace.proj j : Vec3 →L[ℝ] ℝ).continuous.comp ha_c).continuousOn
      exact tendstoUniformlyOn_mul_of_isCompact hK (hai_c.mul haj_c) (hpd_φ_un i j).continuousOn
        (tendstoUniformlyOn_mul_of_isCompact hK hai_c haj_c (hcoord_u ha_u i) (hcoord_u ha_u j))
        (tendstoUniformlyOn_const_real _)
    have hv_dt_u : TendstoUniformlyOn
        (fun n (z : Vec3 × ℝ) ↦ ⟪v_seq n z.1 z.2, timeDeriv φ z.1 z.2⟫_ℝ)
        (fun z ↦ ⟪v z.1 z.2, timeDeriv φ z.1 z.2⟫_ℝ) atTop K := by
      have heq_in (u : Vec3 → ℝ → Vec3) (z : Vec3 × ℝ) :
          ⟪u z.1 z.2, timeDeriv φ z.1 z.2⟫_ℝ =
            ∑ i : Fin 3, u z.1 z.2 i * timeDeriv φ z.1 z.2 i := by
        rw [PiLp.inner_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [RCLike.inner_apply, mul_comm]
      simp_rw [heq_in]
      refine hsum3_u fun i ↦ tendstoUniformlyOn_mul_of_isCompact hK
        ((EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).continuous.comp hv_cont).continuousOn
        ((EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).continuous.comp hdt_φ_un).continuousOn
        (hcoord_u hv_u i) (tendstoUniformlyOn_const_real _)
    have hp_div_u := tendstoUniformlyOn_mul_of_isCompact hK hp_cont.continuousOn
      hdiv_φ_un.continuousOn hp_u (tendstoUniformlyOn_const_real _)
    have hM_unif : TendstoUniformlyOn
        (fun n (z : Vec3 × ℝ) ↦ M_integrand (v_seq n) (B_seq n) (p_seq n) z.1 z.2)
        (fun z ↦ M_integrand v B p z.1 z.2) atTop K := by
      have hrew (u b : Vec3 → ℝ → Vec3) (q : Vec3 → ℝ → ℝ) (z : Vec3 × ℝ) :
          M_integrand u b q z.1 z.2 =
            (⟪u z.1 z.2, timeDeriv φ z.1 z.2⟫_ℝ +
              ⟪u z.1 z.2, convect3D (fun y ↦ u y z.2) (fun y ↦ φ y z.2) z.1⟫_ℝ -
              ⟪b z.1 z.2, convect3D (fun y ↦ b y z.2) (fun y ↦ φ y z.2) z.1⟫_ℝ) +
              q z.1 z.2 * div3D (fun y ↦ φ y z.2) z.1 := by
        simp only [M_integrand, inner_add_right]
      simp_rw [hrew]
      exact tendstoUniformlyOn_add_real
        (tendstoUniformlyOn_sub_real
          (tendstoUniformlyOn_add_real hv_dt_u (hconv_term_u hv_cont hv_u))
          (hconv_term_u hB_cont hB_u)) hp_div_u
    have htend_lhs := tendsto_spacetime_integral_of_tendstoUniformlyOn
      (fun n ↦ hM_cont _ _ _ (hFO_n n).1.continuous (hFO_n n).2.1.continuous
        (hsub n).2.1.continuous)
      (hM_cont v B p hv_cont hB_cont hp_cont)
      (fun n t ht ↦ hM_supp _ _ _ t ht)
      (fun t ht ↦ hM_supp v B p t ht)
      hM_unif
    have hR_integrand_u : TendstoUniformlyOn
        (fun n (z : Vec3 × ℝ) ↦
          ∑ i : Fin 3, ∑ j : Fin 3, R_seq n z.1 z.2 i j *
            partialDeriv3D j (fun y ↦ φ y z.2 i) z.1)
        (fun _ ↦ (0 : ℝ)) atTop K := by
      have h0_eq : (fun _ : Vec3 × ℝ ↦ (0 : ℝ)) =
          fun z ↦ ∑ i : Fin 3, ∑ j : Fin 3,
            (0 : ℝ) * partialDeriv3D j (fun y ↦ φ y z.2 i) z.1 := by
        ext z; simp
      rw [h0_eq]
      exact hsum3_u fun i ↦ hsum3_u fun j ↦
        tendstoUniformlyOn_mul_of_isCompact hK continuousOn_const (hpd_φ_un i j).continuousOn
          (hR_lim T hT i j) (tendstoUniformlyOn_const_real _)
    have hR_seq_cont (n : ℕ) : Continuous (Function.uncurry fun x t ↦
        ∑ i : Fin 3, ∑ j : Fin 3, R_seq n x t i j * partialDeriv3D j (fun y ↦ φ y t i) x) := by
      have row_c (i : Fin 3) : Continuous (fun w : Vec3 × ℝ ↦
          ∑ j : Fin 3, R_seq n w.1 w.2 i j * partialDeriv3D j (fun y ↦ φ y w.2 i) w.1) := by
        have ht (j : Fin 3) : Continuous (fun w : Vec3 × ℝ ↦
            R_seq n w.1 w.2 i j * partialDeriv3D j (fun y ↦ φ y w.2 i) w.1) :=
          ((hsub n).2.2.1 i j).continuous.mul (hpd_φ_un i j)
        have heq_r : (fun w : Vec3 × ℝ ↦
            ∑ j : Fin 3, R_seq n w.1 w.2 i j * partialDeriv3D j (fun y ↦ φ y w.2 i) w.1) =
            fun w ↦ R_seq n w.1 w.2 i 0 * partialDeriv3D 0 (fun y ↦ φ y w.2 i) w.1 +
              R_seq n w.1 w.2 i 1 * partialDeriv3D 1 (fun y ↦ φ y w.2 i) w.1 +
              R_seq n w.1 w.2 i 2 * partialDeriv3D 2 (fun y ↦ φ y w.2 i) w.1 := by
          ext w; rw [Fin.sum_univ_three]
        rw [heq_r]
        exact ((ht 0).add (ht 1)).add (ht 2)
      have heq_s : (Function.uncurry fun x t ↦
          ∑ i : Fin 3, ∑ j : Fin 3, R_seq n x t i j * partialDeriv3D j (fun y ↦ φ y t i) x) =
          fun w ↦
            (∑ j : Fin 3, R_seq n w.1 w.2 0 j * partialDeriv3D j (fun y ↦ φ y w.2 0) w.1) +
            (∑ j : Fin 3, R_seq n w.1 w.2 1 j * partialDeriv3D j (fun y ↦ φ y w.2 1) w.1) +
            (∑ j : Fin 3, R_seq n w.1 w.2 2 j * partialDeriv3D j (fun y ↦ φ y w.2 2) w.1) := by
        ext ⟨x, t⟩; dsimp [Function.uncurry]; rw [Fin.sum_univ_three]
      rw [heq_s]
      exact ((row_c 0).add (row_c 1)).add (row_c 2)
    have htend_rhs := tendsto_spacetime_integral_of_tendstoUniformlyOn
      hR_seq_cont continuous_const
      (fun n t ht x ↦ by simp_rw [hpd_zero t ht x, mul_zero, Finset.sum_const_zero])
      (fun _ _ _ ↦ rfl)
      hR_integrand_u
    have heq_n (n : ℕ) :
        (∫ t : ℝ, (∫ x in periodicCube 3 L, M_integrand (v_seq n) (B_seq n) (p_seq n) x t)) =
          ∫ t : ℝ, (∫ x in periodicCube 3 L,
            ∑ i : Fin 3, ∑ j : Fin 3, R_seq n x t i j *
              partialDeriv3D j (fun y ↦ φ y t i) x) :=
      (hsub n).weak_momentum_eq hL hφ
    simp_rw [heq_n] at htend_lhs
    have hlim_eq := tendsto_nhds_unique htend_lhs htend_rhs
    simp only [integral_zero] at hlim_eq
    exact hlim_eq
  · intro φ hφ
    rcases hφ.2.2 with ⟨T₀, hT₀, hφ_supp⟩
    let T := T₀ + 1
    have hT : 0 < T := by linarith
    have hφ_c1 : ContDiff ℝ 1 (Function.uncurry φ) := hφ.1.of_le (by simp)
    let K := periodicCube 3 L ×ˢ Set.Icc (-T) T
    have hK : IsCompact K := (PDE.isCompact_periodicCube 3 L).prod isCompact_Icc
    have hdt_φ_un := continuous_uncurry_timeDeriv hφ_c1
    have hpd_φ_un := continuous_uncurry_partialDeriv3D hφ_c1
    have hcurl_φ_un : Continuous (Function.uncurry fun x t ↦ curl3D (fun y ↦ φ y t) x) := by
      refine (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.continuous.comp
        (continuous_pi fun k ↦ ?_)
      fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        curl3D_apply_zero, curl3D_apply_one, curl3D_apply_two]
      · exact (hpd_φ_un 2 1).sub (hpd_φ_un 1 2)
      · exact (hpd_φ_un 0 2).sub (hpd_φ_un 2 0)
      · exact (hpd_φ_un 1 0).sub (hpd_φ_un 0 1)
    let I_integrand (u b : Vec3 → ℝ → Vec3) (x : Vec3) (t : ℝ) : ℝ :=
      ⟪b x t, timeDeriv φ x t⟫_ℝ - ⟪cross3D (b x t) (u x t), curl3D (fun y ↦ φ y t) x⟫_ℝ
    have hI_cont (u b : Vec3 → ℝ → Vec3) (hu : Continuous (Function.uncurry u))
        (hb : Continuous (Function.uncurry b)) :
        Continuous (Function.uncurry (I_integrand u b)) := by
      have hcross_un : Continuous (Function.uncurry fun x t ↦ cross3D (b x t) (u x t)) := by
        have hcb (i : Fin 3) := (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).continuous.comp hb
        have hcu (i : Fin 3) := (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).continuous.comp hu
        refine (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.continuous.comp
          (continuous_pi fun k ↦ ?_)
        fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          cross3D_apply_zero, cross3D_apply_one, cross3D_apply_two]
        · exact ((hcb 1).mul (hcu 2)).sub ((hcb 2).mul (hcu 1))
        · exact ((hcb 2).mul (hcu 0)).sub ((hcb 0).mul (hcu 2))
        · exact ((hcb 0).mul (hcu 1)).sub ((hcb 1).mul (hcu 0))
      exact (Continuous.inner (𝕜 := ℝ) hb hdt_φ_un).sub
        (Continuous.inner (𝕜 := ℝ) hcross_un hcurl_φ_un)
    have hI_supp (u b : Vec3 → ℝ → Vec3) (t : ℝ) (ht : T ≤ |t|) (x : Vec3) :
        I_integrand u b x t = 0 := by
      have hdt_zero : deriv (fun s ↦ φ x s) t = 0 := by
        have hgt : T₀ < |t| := by linarith
        have hev : (fun s ↦ φ x s) =ᶠ[𝓝 t] fun _ ↦ (0 : Vec3) := by
          filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hgt] with s hs
          exact hφ_supp x s (le_of_lt hs)
        exact (hev.deriv_eq).trans (deriv_const t (0 : Vec3))
      have hφ_zero : (fun y ↦ φ y t) = 0 := funext fun y ↦ hφ_supp y t (by linarith)
      have hcurl_zero : curl3D (0 : Vec3 → Vec3) x = 0 := by
        ext k; fin_cases k <;> simp [curl3D_apply_zero, curl3D_apply_one, curl3D_apply_two]
      simp [I_integrand, hdt_zero, hφ_zero, hcurl_zero]
    have hv_u := hv_lim T hT
    have hB_u := hB_lim T hT
    have hcoord_u {a_seq : ℕ → Vec3 → ℝ → Vec3} {a : Vec3 → ℝ → Vec3}
        (ha : TendstoUniformlyOn (fun n (z : Vec3 × ℝ) ↦ a_seq n z.1 z.2)
          (fun z ↦ a z.1 z.2) atTop K) (i : Fin 3) :
        TendstoUniformlyOn (fun n (z : Vec3 × ℝ) ↦ a_seq n z.1 z.2 i)
          (fun z ↦ a z.1 z.2 i) atTop K :=
      (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).uniformContinuous.comp_tendstoUniformlyOn ha
    have hI_unif : TendstoUniformlyOn
        (fun n (z : Vec3 × ℝ) ↦ I_integrand (v_seq n) (B_seq n) z.1 z.2)
        (fun z ↦ I_integrand v B z.1 z.2) atTop K := by
      have heq_I (u b : Vec3 → ℝ → Vec3) (z : Vec3 × ℝ) :
          I_integrand u b z.1 z.2 =
            ((b z.1 z.2 0 * timeDeriv φ z.1 z.2 0 + b z.1 z.2 1 * timeDeriv φ z.1 z.2 1) +
              b z.1 z.2 2 * timeDeriv φ z.1 z.2 2) -
            ((((b z.1 z.2 1 * u z.1 z.2 2 - b z.1 z.2 2 * u z.1 z.2 1) *
                curl3D (fun y ↦ φ y z.2) z.1 0) +
              ((b z.1 z.2 2 * u z.1 z.2 0 - b z.1 z.2 0 * u z.1 z.2 2) *
                curl3D (fun y ↦ φ y z.2) z.1 1)) +
              ((b z.1 z.2 0 * u z.1 z.2 1 - b z.1 z.2 1 * u z.1 z.2 0) *
                curl3D (fun y ↦ φ y z.2) z.1 2)) := by
        simp only [I_integrand, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply,
          conj_trivial, cross3D_apply_zero, cross3D_apply_one, cross3D_apply_two]
        ring
      simp_rw [heq_I]
      have hBc (i : Fin 3) : ContinuousOn (fun z : Vec3 × ℝ ↦ B z.1 z.2 i) K :=
        ((EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).continuous.comp hB_cont).continuousOn
      have hvc (i : Fin 3) : ContinuousOn (fun z : Vec3 × ℝ ↦ v z.1 z.2 i) K :=
        ((EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).continuous.comp hv_cont).continuousOn
      have hdtc (i : Fin 3) : ContinuousOn (fun z : Vec3 × ℝ ↦ timeDeriv φ z.1 z.2 i) K :=
        ((EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).continuous.comp hdt_φ_un).continuousOn
      have hcc (i : Fin 3) : ContinuousOn
          (fun z : Vec3 × ℝ ↦ curl3D (fun y ↦ φ y z.2) z.1 i) K :=
        ((EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).continuous.comp hcurl_φ_un).continuousOn
      have hbdt (i : Fin 3) := tendstoUniformlyOn_mul_of_isCompact hK (hBc i) (hdtc i)
        (hcoord_u hB_u i) (tendstoUniformlyOn_const_real _)
      have hbvu (i j k : Fin 3) :=
        tendstoUniformlyOn_mul_of_isCompact hK
          ((hBc i).mul (hvc j) |>.sub ((hBc j).mul (hvc i))) (hcc k)
          (tendstoUniformlyOn_sub_real
            (tendstoUniformlyOn_mul_of_isCompact hK (hBc i) (hvc j)
              (hcoord_u hB_u i) (hcoord_u hv_u j))
            (tendstoUniformlyOn_mul_of_isCompact hK (hBc j) (hvc i)
              (hcoord_u hB_u j) (hcoord_u hv_u i)))
          (tendstoUniformlyOn_const_real _)
      exact tendstoUniformlyOn_sub_real
        (tendstoUniformlyOn_add_real (tendstoUniformlyOn_add_real (hbdt 0) (hbdt 1)) (hbdt 2))
        (tendstoUniformlyOn_add_real (tendstoUniformlyOn_add_real (hbvu 1 2 0) (hbvu 2 0 1))
          (hbvu 0 1 2))
    have htend := tendsto_spacetime_integral_of_tendstoUniformlyOn
      (fun n ↦ hI_cont _ _ (hFO_n n).1.continuous (hFO_n n).2.1.continuous)
      (hI_cont v B hv_cont hB_cont)
      (fun n t ht ↦ hI_supp _ _ t ht)
      (fun t ht ↦ hI_supp v B t ht)
      hI_unif
    have hzero_n (n : ℕ) :
        ∫ t : ℝ, (∫ x in periodicCube 3 L, I_integrand (v_seq n) (B_seq n) x t) = 0 :=
      (hsub n).weak_induction_eq hL hφ
    simp_rw [hzero_n] at htend
    exact (tendsto_nhds_unique htend tendsto_const_nhds)

/-! ### 3. Non-Vacuity Witnesses -/

/-- Existence of a non-vanishing smooth compactly-time-supported spatially $L$-periodic test
vector field on $\mathbb{R}^3 \times \mathbb{R}$. -/
theorem exists_nontrivial_periodicSpacetimeTestVec (L : ℝ) :
    ∃ φ : Vec3 → ℝ → Vec3, IsPeriodicSpacetimeTestVec L φ ∧ φ 0 0 ≠ 0 := by
  let χ : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let φ : Vec3 → ℝ → Vec3 := fun _ t ↦ χ t • basisVec3D 0
  refine ⟨φ, ⟨?_, fun _ ↦ isCoordPeriodic_const L _, 2, zero_lt_two, fun _ t ht ↦ ?_⟩, ?_⟩
  · have h_un : Function.uncurry φ = fun w : Vec3 × ℝ ↦ χ w.2 • basisVec3D 0 := rfl
    rw [h_un]
    exact (χ.contDiff.comp contDiff_snd).smul contDiff_const
  · have hdist : χ.rOut ≤ dist t 0 := by simpa [χ, Real.dist_eq] using ht
    simp [φ, χ.zero_of_le_dist hdist]
  · have h1 : χ 0 = 1 := χ.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)
    simp only [φ, h1, one_smul]
    intro h0
    have hc := congrArg (fun w : Vec3 ↦ w 0) h0
    simp [basisVec3D_apply] at hc

/-- Stationary Beltrami relaxed-subsolution and weak-solution witness on `[0, 2π]³`. -/
theorem beltrami_relaxed_and_weak_witness :
    IsRelaxedMHDSubsolution (2 * Real.pi)
      (fun _ _ ↦ 0) beltramiMagneticField (fun _ _ ↦ 0) (fun _ _ ↦ 0) ∧
    IsWeakIdealMHD (2 * Real.pi) (fun _ _ ↦ 0) beltramiMagneticField (fun _ _ ↦ 0) := by
  have hcl := beltrami_classicalIdealMHD_witness.1
  exact ⟨hcl.isRelaxedMHDSubsolution_zero, hcl.isWeakIdealMHD (by positivity)⟩

end IdealMHD
