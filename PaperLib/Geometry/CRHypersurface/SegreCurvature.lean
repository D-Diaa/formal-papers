/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.CRHypersurface.SegreMatrix
public import Mathlib.LinearAlgebra.Matrix.Adjugate

import Mathlib.Tactic.FieldSimp

/-!
# Segre Cofactor Derivations, Hachtroudi's Operator, and Segre Curvatures

Differential-algebraic curvature infrastructure for complexified graphing functions of
Cauchy--Riemann (CR) hypersurfaces in $\mathbb{C}^2$ and $(\mathrm{Fin}\, n \to \mathbb{C}) \times
\mathbb{C}$:
1. Scalar Segre cofactor derivation (`PaperLib.Geometry.CRHypersurface.segreDerivC2`) and scalar
   Segre sphericity (`PaperLib.Geometry.CRHypersurface.IsSegreSphericalAt`), with analyticity,
   recentering invariance, vanishing when $\Theta_{zz} = 0$, Heisenberg sphere sphericity, and
   unconditional agreement with `TauCeti.IsSphericalAt` on `TauCeti.heisenbergSphereC2`.
2. Bundled Segre--Levi adjugate cofactors (`PaperLib.Geometry.CRHypersurface.leviCofactor`) and
   Segre cofactor derivations (`PaperLib.Geometry.CRHypersurface.segreCofactorDerivCn1`),
   Cramer's rule row-expansion identities, analyticity, recentering invariance, and $n = 1$
   compatibility with `PaperLib.Geometry.CRHypersurface.segreDerivC2`.
3. Complex Kronecker delta (`PaperLib.Geometry.CRHypersurface.kroneckerDelta`), trace contractions
   (`PaperLib.Geometry.CRHypersurface.hachtroudiSingleTrace`,
   `PaperLib.Geometry.CRHypersurface.hachtroudiDoubleTrace`), Hachtroudi's $4$-tensor
   trace-elimination operator (`PaperLib.Geometry.CRHypersurface.hachtroudiOperator`),
   `PaperLib.Geometry.CRHypersurface.IsBiSymmetricTensor`, and
   `PaperLib.Geometry.CRHypersurface.projectiveTraceTensor`, with $\mathbb{C}$-linearity, symmetry
   preservation, trace annihilation, trace-freeness, idempotence, vanishing for $n = 1$, and
   nontriviality for $n \ge 2$.
4. Bundled Segre--Hachtroudi curvature $4$-tensor
   (`PaperLib.Geometry.CRHypersurface.segreHachtroudiCurvature`) and Segre--Hachtroudi flatness
   (`PaperLib.Geometry.CRHypersurface.IsSegreHachtroudiFlatAt`), with recentering invariance,
   Heisenberg pseudosphere flatness, and unconditional agreement with
   `TauCeti.IsSomePseudoSphericalAt` on `TauCeti.heisenbergPseudosphere`.

## Main declarations

- `PaperLib.Geometry.CRHypersurface.segreDerivC2`,
  `PaperLib.Geometry.CRHypersurface.IsSegreSphericalAt`,
  `PaperLib.Geometry.CRHypersurface.isSphericalAt_heisenbergSphereC2_iff_isSegreSphericalAt`.
- `PaperLib.Geometry.CRHypersurface.leviCofactor`,
  `PaperLib.Geometry.CRHypersurface.segreCofactorDerivCn1`,
  `PaperLib.Geometry.CRHypersurface.sum_leviMatrixCn1_mul_leviCofactor`,
  `PaperLib.Geometry.CRHypersurface.sum_leviCofactor_mul_leviMatrixCn1`.
- `PaperLib.Geometry.CRHypersurface.kroneckerDelta`,
  `PaperLib.Geometry.CRHypersurface.hachtroudiOperator`,
  `PaperLib.Geometry.CRHypersurface.IsBiSymmetricTensor`,
  `PaperLib.Geometry.CRHypersurface.projectiveTraceTensor`,
  `PaperLib.Geometry.CRHypersurface.hachtroudiOperator_projectiveTraceTensor`,
  `PaperLib.Geometry.CRHypersurface.sum_hachtroudiOperator_left_eq_zero`,
  `PaperLib.Geometry.CRHypersurface.hachtroudiOperator_idempotent`,
  `PaperLib.Geometry.CRHypersurface.hachtroudiOperator_one_eq_zero`,
  `PaperLib.Geometry.CRHypersurface.exists_hachtroudiOperator_ne_zero`.
- `PaperLib.Geometry.CRHypersurface.segreHachtroudiCurvature`,
  `PaperLib.Geometry.CRHypersurface.IsSegreHachtroudiFlatAt`,
  `PaperLib.Geometry.CRHypersurface.segreHachtroudiCurvature_heisenbergGraphingFunTBar`,
  `PaperLib.Geometry.CRHypersurface.isSegreHachtroudiFlatAt_heisenbergGraphingFunTBar`.
-/

namespace PaperLib.Geometry.CRHypersurface

public section

open TauCeti

/-! ### Part 1: Scalar Segre Cofactor Derivation and Sphericity on `ℂ³` -/

section ScalarSegreC2

open Filter Set
open scoped Topology

/-- Scalar Segre cofactor derivation
$\mathcal{D}(\Theta)(F)(x) = \frac{-\Theta_{\underline{w}}(x)\,\partial_{\underline{z}} F(x) +
\Theta_{\underline{z}}(x)\,\partial_{\underline{w}} F(x)}{\Delta_{(1)}(\Theta)(x)}$ on
$\mathbb{C} \times \mathbb{C} \times \mathbb{C}$. -/
@[expose] noncomputable def segreDerivC2 (Θ F : ℂ × ℂ × ℂ → ℂ) (x : ℂ × ℂ × ℂ) : ℂ :=
  (-partialDerivC3 0 0 1 Θ x * partialDerivC3 0 1 0 F x +
    partialDerivC3 0 1 0 Θ x * partialDerivC3 0 0 1 F x) / leviDetC2 Θ x

lemma segreDerivC2_def (Θ F : ℂ × ℂ × ℂ → ℂ) (x : ℂ × ℂ × ℂ) :
    segreDerivC2 Θ F x = (-partialDerivC3 0 0 1 Θ x * partialDerivC3 0 1 0 F x +
      partialDerivC3 0 1 0 Θ x * partialDerivC3 0 0 1 F x) / leviDetC2 Θ x := rfl

@[simp] lemma segreDerivC2_const (Θ : ℂ × ℂ × ℂ → ℂ) (c : ℂ) (x : ℂ × ℂ × ℂ) :
    segreDerivC2 Θ (fun _ ↦ c) x = 0 := by
  simp only [segreDerivC2_def, partialDerivC3_zero_one_zero_eq, partialDerivC3_zero_zero_one_eq,
    dirDeriv_const, mul_zero, add_zero, zero_div]

@[simp] lemma segreDerivC2_zero (Θ : ℂ × ℂ × ℂ → ℂ) (x : ℂ × ℂ × ℂ) : segreDerivC2 Θ 0 x = 0 :=
  segreDerivC2_const Θ 0 x

@[simp] lemma segreDerivC2_self (Θ : ℂ × ℂ × ℂ → ℂ) (x : ℂ × ℂ × ℂ) : segreDerivC2 Θ Θ x = 0 := by
  rw [segreDerivC2_def, show -partialDerivC3 0 0 1 Θ x * partialDerivC3 0 1 0 Θ x +
      partialDerivC3 0 1 0 Θ x * partialDerivC3 0 0 1 Θ x = 0 by ring, zero_div]

private lemma leviDetC2_eventuallyEq {Θ₁ Θ₂ : ℂ × ℂ × ℂ → ℂ} {x : ℂ × ℂ × ℂ}
    (hΘ : Θ₁ =ᶠ[𝓝 x] Θ₂) : leviDetC2 Θ₁ =ᶠ[𝓝 x] leviDetC2 Θ₂ := by
  filter_upwards [partialDerivC3_eventuallyEq hΘ 0 1 0, partialDerivC3_eventuallyEq hΘ 1 0 1,
    partialDerivC3_eventuallyEq hΘ 0 0 1, partialDerivC3_eventuallyEq hΘ 1 1 0] with y h1 h2 h3 h4
  rw [leviDetC2_eq, leviDetC2_eq, h1, h2, h3, h4]

/-- Local germ congruence of `segreDerivC2` in its second argument. -/
theorem segreDerivC2_eventuallyEq {Θ F₁ F₂ : ℂ × ℂ × ℂ → ℂ} {x : ℂ × ℂ × ℂ} (hF : F₁ =ᶠ[𝓝 x] F₂) :
    segreDerivC2 Θ F₁ =ᶠ[𝓝 x] segreDerivC2 Θ F₂ := by
  filter_upwards [partialDerivC3_eventuallyEq hF 0 1 0,
    partialDerivC3_eventuallyEq hF 0 0 1] with y hy1 hy2
  rw [segreDerivC2_def, segreDerivC2_def, hy1, hy2]

/-- Local germ congruence of `segreDerivC2` in both arguments simultaneously. -/
theorem segreDerivC2_congr_eventuallyEq {Θ₁ Θ₂ F₁ F₂ : ℂ × ℂ × ℂ → ℂ} {x : ℂ × ℂ × ℂ}
    (hΘ : Θ₁ =ᶠ[𝓝 x] Θ₂) (hF : F₁ =ᶠ[𝓝 x] F₂) :
    segreDerivC2 Θ₁ F₁ =ᶠ[𝓝 x] segreDerivC2 Θ₂ F₂ := by
  filter_upwards [partialDerivC3_eventuallyEq hΘ 0 0 1, partialDerivC3_eventuallyEq hΘ 0 1 0,
    partialDerivC3_eventuallyEq hF 0 1 0, partialDerivC3_eventuallyEq hF 0 0 1,
    leviDetC2_eventuallyEq hΘ] with y hΘ1 hΘ2 hF1 hF2 hΔ
  rw [segreDerivC2_def, segreDerivC2_def, hΘ1, hΘ2, hF1, hF2, hΔ]

/-- If $\Theta$ and $F$ are complex-analytic at $x$ and $\Theta$ is Segre--Levi nondegenerate at
$x$, then `segreDerivC2 Θ F` is complex-analytic at $x$. -/
theorem analyticAt_segreDerivC2 {Θ F : ℂ × ℂ × ℂ → ℂ} {x : ℂ × ℂ × ℂ}
    (hΘ : AnalyticAt ℂ Θ x) (hF : AnalyticAt ℂ F x) (hΔ : IsLeviNondegenerateC2At Θ x) :
    AnalyticAt ℂ (segreDerivC2 Θ F) x := by
  rw [funext (segreDerivC2_def Θ F)]
  exact (((analyticAt_partialDerivC3 hΘ 0 0 1).neg.mul (analyticAt_partialDerivC3 hF 0 1 0)).add
    ((analyticAt_partialDerivC3 hΘ 0 1 0).mul (analyticAt_partialDerivC3 hF 0 0 1))).div
    (analyticAt_leviDetC2 hΘ) (isLeviNondegenerateC2At_iff.mp hΔ)

/-- Translation invariance of `segreDerivC2` under recentering. -/
@[simp] theorem segreDerivC2_recenterGraphingFun (Θ F : ℂ × ℂ × ℂ → ℂ) (p x : ℂ × ℂ × ℂ) :
    segreDerivC2 (recenterGraphingFun Θ p) (fun y ↦ F (y + p)) x = segreDerivC2 Θ F (x + p) := by
  simp only [segreDerivC2_def, partialDerivC3_recenterGraphingFun (by omega : 1 ≤ 0 + 0 + 1),
    partialDerivC3_recenterGraphingFun (by omega : 1 ≤ 0 + 1 + 0), leviDetC2_recenterGraphingFun,
    partialDerivC3_zero_one_zero_eq, partialDerivC3_zero_zero_one_eq, dirDeriv_comp_add_right]

@[simp] lemma segreDerivC2_recenterGraphingFun_recenter (Θ F : ℂ × ℂ × ℂ → ℂ) (p x : ℂ × ℂ × ℂ) :
    segreDerivC2 (recenterGraphingFun Θ p) (recenterGraphingFun F p) x =
      segreDerivC2 Θ F (x + p) := by
  simp only [segreDerivC2_def, partialDerivC3_recenterGraphingFun (by omega : 1 ≤ 0 + 0 + 1),
    partialDerivC3_recenterGraphingFun (by omega : 1 ≤ 0 + 1 + 0), leviDetC2_recenterGraphingFun]

/-- Scalar Segre sphericity of $\Theta : \mathbb{C}^3 \to \mathbb{C}$ at $x_0 \in \mathbb{C}^3$:
$\Theta$ is complex-analytic and Segre--Levi nondegenerate at $x_0$, and the fourth iterate
$\mathcal{D}(\Theta)^4(\Theta_{zz})$ vanishes on a neighborhood of $x_0$. -/
@[expose] def IsSegreSphericalAt (Θ : ℂ × ℂ × ℂ → ℂ) (x₀ : ℂ × ℂ × ℂ) : Prop :=
  AnalyticAt ℂ Θ x₀ ∧ IsLeviNondegenerateC2At Θ x₀ ∧
    segreDerivC2 Θ (segreDerivC2 Θ (segreDerivC2 Θ (segreDerivC2 Θ (partialDerivC3 2 0 0 Θ))))
      =ᶠ[𝓝 x₀] 0

lemma isSegreSphericalAt_def (Θ : ℂ × ℂ × ℂ → ℂ) (x₀ : ℂ × ℂ × ℂ) :
    IsSegreSphericalAt Θ x₀ =
      (AnalyticAt ℂ Θ x₀ ∧ IsLeviNondegenerateC2At Θ x₀ ∧
        segreDerivC2 Θ (segreDerivC2 Θ (segreDerivC2 Θ (segreDerivC2 Θ (partialDerivC3 2 0 0 Θ))))
          =ᶠ[𝓝 x₀] 0) := rfl

lemma isSegreSphericalAt_iff {Θ : ℂ × ℂ × ℂ → ℂ} {x₀ : ℂ × ℂ × ℂ} :
    IsSegreSphericalAt Θ x₀ ↔
      AnalyticAt ℂ Θ x₀ ∧ IsLeviNondegenerateC2At Θ x₀ ∧
        segreDerivC2 Θ (segreDerivC2 Θ (segreDerivC2 Θ (segreDerivC2 Θ (partialDerivC3 2 0 0 Θ))))
          =ᶠ[𝓝 x₀] 0 := Iff.rfl

/-- Analyticity extracted from `IsSegreSphericalAt`. -/
lemma IsSegreSphericalAt.analyticAt {Θ : ℂ × ℂ × ℂ → ℂ} {x₀ : ℂ × ℂ × ℂ}
    (h : IsSegreSphericalAt Θ x₀) : AnalyticAt ℂ Θ x₀ := h.1

/-- Segre--Levi nondegeneracy extracted from `IsSegreSphericalAt`. -/
lemma IsSegreSphericalAt.isLeviNondegenerateC2At {Θ : ℂ × ℂ × ℂ → ℂ} {x₀ : ℂ × ℂ × ℂ}
    (h : IsSegreSphericalAt Θ x₀) : IsLeviNondegenerateC2At Θ x₀ := h.2.1

/-- Pointwise eventual vanishing of the fourth Segre derivative establishes `IsSegreSphericalAt`
when $\Theta$ is complex-analytic and Segre--Levi nondegenerate at $x_0$. -/
theorem isSegreSphericalAt_of_eventually {Θ : ℂ × ℂ × ℂ → ℂ} {x₀ : ℂ × ℂ × ℂ}
    (hΘ : AnalyticAt ℂ Θ x₀) (hΔ : IsLeviNondegenerateC2At Θ x₀)
    (h : ∀ᶠ x in 𝓝 x₀, segreDerivC2 Θ (segreDerivC2 Θ (segreDerivC2 Θ
      (segreDerivC2 Θ (partialDerivC3 2 0 0 Θ)))) x = 0) : IsSegreSphericalAt Θ x₀ :=
  ⟨hΘ, hΔ, h⟩

/-- The identically zero graphing function on $\mathbb{C}^3$ is nowhere Segre spherical. -/
theorem not_isSegreSphericalAt_zero (x₀ : ℂ × ℂ × ℂ) : ¬IsSegreSphericalAt (fun _ ↦ 0) x₀ :=
  fun h ↦ not_isLeviNondegenerateC2At_zero x₀ h.isLeviNondegenerateC2At

private lemma analyticAt_recenterGraphingFun_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (Θ : E → ℂ) (p x₀ : E) :
    AnalyticAt ℂ (recenterGraphingFun Θ p) x₀ ↔ AnalyticAt ℂ Θ (x₀ + p) := by
  refine ⟨fun h ↦ ?_, fun h ↦ analyticAt_recenterGraphingFun h⟩
  have heq : Θ = fun y ↦ recenterGraphingFun Θ p (y - p) + Θ p := funext fun y ↦ by
    simp [recenterGraphingFun_def]
  rw [heq]
  exact (h.comp_of_eq (analyticAt_id.sub analyticAt_const) (add_sub_cancel_right x₀ p)).add
    analyticAt_const

private lemma isLeviNondegenerateC2At_recenterGraphingFun_iff (Θ : ℂ × ℂ × ℂ → ℂ)
    (p x₀ : ℂ × ℂ × ℂ) :
    IsLeviNondegenerateC2At (recenterGraphingFun Θ p) x₀ ↔ IsLeviNondegenerateC2At Θ (x₀ + p) := by
  rw [isLeviNondegenerateC2At_iff, isLeviNondegenerateC2At_iff, leviDetC2_recenterGraphingFun]

private lemma segreDerivC2_iter4_recenterGraphingFun (Θ : ℂ × ℂ × ℂ → ℂ) (p x : ℂ × ℂ × ℂ) :
    segreDerivC2 (recenterGraphingFun Θ p) (segreDerivC2 (recenterGraphingFun Θ p)
      (segreDerivC2 (recenterGraphingFun Θ p) (segreDerivC2 (recenterGraphingFun Θ p)
        (partialDerivC3 2 0 0 (recenterGraphingFun Θ p))))) x =
      segreDerivC2 Θ (segreDerivC2 Θ (segreDerivC2 Θ (segreDerivC2 Θ
        (partialDerivC3 2 0 0 Θ)))) (x + p) := by
  have step : ∀ F : ℂ × ℂ × ℂ → ℂ,
      segreDerivC2 (recenterGraphingFun Θ p) (fun y ↦ F (y + p)) =
        fun y ↦ segreDerivC2 Θ F (y + p) := fun F ↦ funext (segreDerivC2_recenterGraphingFun Θ F p)
  have h0 : partialDerivC3 2 0 0 (recenterGraphingFun Θ p) =
      fun y ↦ partialDerivC3 2 0 0 Θ (y + p) :=
    funext (partialDerivC3_recenterGraphingFun (by omega : 1 ≤ 2 + 0 + 0) Θ p)
  rw [h0, step, step, step, segreDerivC2_recenterGraphingFun]

/-- Translation invariance of `IsSegreSphericalAt` under recentering. -/
theorem isSegreSphericalAt_recenterGraphingFun_iff (Θ : ℂ × ℂ × ℂ → ℂ) (p x₀ : ℂ × ℂ × ℂ) :
    IsSegreSphericalAt (recenterGraphingFun Θ p) x₀ ↔ IsSegreSphericalAt Θ (x₀ + p) := by
  rw [isSegreSphericalAt_iff, isSegreSphericalAt_iff, analyticAt_recenterGraphingFun_iff,
    isLeviNondegenerateC2At_recenterGraphingFun_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hsub : ContinuousAt (fun y : ℂ × ℂ × ℂ ↦ y - p) (x₀ + p) :=
      continuousAt_id.sub continuousAt_const
    have hlim : Tendsto (fun y : ℂ × ℂ × ℂ ↦ y - p) (𝓝 (x₀ + p)) (𝓝 x₀) := by
      simpa only [add_sub_cancel_right] using hsub.tendsto
    filter_upwards [hlim.eventually h] with y hy
    simpa [segreDerivC2_iter4_recenterGraphingFun, sub_add_cancel] using hy
  · have hadd : ContinuousAt (fun y : ℂ × ℂ × ℂ ↦ y + p) x₀ :=
      continuousAt_id.add continuousAt_const
    filter_upwards [hadd.tendsto.eventually h] with y hy
    exact (segreDerivC2_iter4_recenterGraphingFun Θ p y).trans hy

/-- Recentered Segre sphericity at $0$ is equivalent to Segre sphericity at $p$. -/
theorem isSegreSphericalAt_recenterGraphingFun_zero_iff (Θ : ℂ × ℂ × ℂ → ℂ) (p : ℂ × ℂ × ℂ) :
    IsSegreSphericalAt (recenterGraphingFun Θ p) 0 ↔ IsSegreSphericalAt Θ p := by
  rw [isSegreSphericalAt_recenterGraphingFun_iff, zero_add]

/-- Any complex-analytic, Segre--Levi nondegenerate graphing function
$\Theta : \mathbb{C}^3 \to \mathbb{C}$ whose second pure $z$-derivative $\Theta_{zz}$ vanishes near
$x_0$ is Segre spherical at $x_0$. -/
theorem isSegreSphericalAt_of_partialDerivC3_two_eventuallyEq_zero {Θ : ℂ × ℂ × ℂ → ℂ}
    {x₀ : ℂ × ℂ × ℂ} (hΘ : AnalyticAt ℂ Θ x₀) (hΔ : IsLeviNondegenerateC2At Θ x₀)
    (h : partialDerivC3 2 0 0 Θ =ᶠ[𝓝 x₀] 0) : IsSegreSphericalAt Θ x₀ := by
  have step : ∀ {F : ℂ × ℂ × ℂ → ℂ}, F =ᶠ[𝓝 x₀] 0 → segreDerivC2 Θ F =ᶠ[𝓝 x₀] 0 := fun hF ↦
    (segreDerivC2_eventuallyEq hF).trans (EventuallyEq.of_eq (funext (segreDerivC2_zero Θ)))
  exact ⟨hΘ, hΔ, step (step (step (step h)))⟩

/-- Any graphing function $\Theta : \mathbb{C}^3 \to \mathbb{C}$ that is complex-analytic and
Segre--Levi nondegenerate at $x_0$ and whose second pure $z$-derivative $\Theta_{zz}$ vanishes
identically is Segre spherical at $x_0$. -/
theorem isSegreSphericalAt_of_partialDerivC3_two_eq_zero {Θ : ℂ × ℂ × ℂ → ℂ} {x₀ : ℂ × ℂ × ℂ}
    (hΘ : AnalyticAt ℂ Θ x₀) (hΔ : IsLeviNondegenerateC2At Θ x₀)
    (h : ∀ x, partialDerivC3 2 0 0 Θ x = 0) : IsSegreSphericalAt Θ x₀ :=
  isSegreSphericalAt_of_partialDerivC3_two_eventuallyEq_zero hΘ hΔ (Eventually.of_forall h)

@[simp] lemma partialDerivC3_two_zero_zero_heisenbergSphereGraphingFunC2 (x : ℂ × ℂ × ℂ) :
    partialDerivC3 2 0 0 heisenbergSphereGraphingFunC2 x = 0 := by
  have h21 : DifferentiableAt ℂ (fun y : ℂ × ℂ × ℂ ↦ y.2.1) x :=
    differentiableAt_fst.comp x differentiableAt_snd
  rw [congr_fun (partialDerivC3_succ_z 1 0 0 heisenbergSphereGraphingFunC2) x,
    funext partialDerivC3_one_zero_zero_heisenbergSphereGraphingFunC2,
    dirDeriv_const_mul dirZ (2 * Complex.I) h21, dirDeriv_snd_fst_c3, dirZ_def]; simp

/-- The complexified graphing function `heisenbergSphereGraphingFunC2` of the model Heisenberg
sphere $\mathbb{S}_{\mathrm{H}}^3$ is Segre spherical at every point of $\mathbb{C}^3$. -/
theorem isSegreSphericalAt_heisenbergSphereGraphingFunC2 (x₀ : ℂ × ℂ × ℂ) :
    IsSegreSphericalAt heisenbergSphereGraphingFunC2 x₀ :=
  isSegreSphericalAt_of_partialDerivC3_two_eq_zero
    (analyticAt_heisenbergSphereGraphingFunC2 x₀)
    (isLeviNondegenerateC2At_heisenbergSphereGraphingFunC2 x₀)
    partialDerivC3_two_zero_zero_heisenbergSphereGraphingFunC2

/-- Every point of `heisenbergPseudosphere n k` is $(k, n-k)$-pseudospherical via Heisenberg left
translation. -/
theorem isPseudoSphericalAt_heisenbergPseudosphere {n k : ℕ} {p : (Fin n → ℂ) × ℂ}
    (hp : p ∈ heisenbergPseudosphere n k) :
    IsPseudoSphericalAt n k (heisenbergPseudosphere n k) p :=
  ⟨hp, ⟨(heisenbergTranslationBiholomorphism hp).symm⟩⟩

/-- For $k \le n$, every point of `heisenbergPseudosphere n k` satisfies
`IsSomePseudoSphericalAt`. -/
theorem isSomePseudoSphericalAt_heisenbergPseudosphere {n k : ℕ} (hk : k ≤ n)
    {p : (Fin n → ℂ) × ℂ} (hp : p ∈ heisenbergPseudosphere n k) :
    IsSomePseudoSphericalAt n (heisenbergPseudosphere n k) p :=
  (isPseudoSphericalAt_heisenbergPseudosphere hp).isSomePseudoSphericalAt hk

/-- Every point of `heisenbergSphereC2` satisfies `IsSphericalAt`. -/
theorem isSphericalAt_heisenbergSphereC2 {p : ℂ × ℂ} (hp : p ∈ heisenbergSphereC2) :
    IsSphericalAt heisenbergSphereC2 p := by
  have hq : equivFinOneCn1.symm p ∈ heisenbergPseudosphere 1 0 :=
    equivFinOneCn1_mem_heisenbergSphereC2_iff.mp (by simpa using hp)
  have hps := isSomePseudoSphericalAt_heisenbergPseudosphere (Nat.zero_le 1) hq
  rwa [isSomePseudoSphericalAt_one_iff_isSphericalAt, equivFinOneCn1_image_heisenbergPseudosphere,
    equivFinOneCn1.apply_symm_apply] at hps

/-- Unconditional agreement of local sphericity and scalar Segre sphericity at every point of the
model Heisenberg sphere `heisenbergSphereC2`. -/
theorem isSphericalAt_heisenbergSphereC2_iff_isSegreSphericalAt {p : ℂ × ℂ}
    (hp : p ∈ heisenbergSphereC2) :
    IsSphericalAt heisenbergSphereC2 p ↔
      IsSegreSphericalAt heisenbergSphereGraphingFunC2 (conjPtC2 p) :=
  ⟨fun _ ↦ isSegreSphericalAt_heisenbergSphereGraphingFunC2 (conjPtC2 p),
    fun _ ↦ isSphericalAt_heisenbergSphereC2 hp⟩

end ScalarSegreC2

/-! ### Part 2: Kronecker Delta, Bundled Segre Cofactors, and Cofactor Derivations -/

section KroneckerDelta

/-- Complex Kronecker delta $\delta_{i, j} \in \mathbb{C}$, equal to $1$ if $i = j$ and $0$ if
$i \ne j$. -/
@[expose] def kroneckerDelta {α : Type*} [DecidableEq α] (i j : α) : ℂ :=
  if i = j then 1 else 0

lemma kroneckerDelta_def {α : Type*} [DecidableEq α] (i j : α) :
    kroneckerDelta i j = if i = j then 1 else 0 := rfl

@[simp] lemma kroneckerDelta_self {α : Type*} [DecidableEq α] (i : α) : kroneckerDelta i i = 1 := by
  simp [kroneckerDelta]

lemma kroneckerDelta_of_ne {α : Type*} [DecidableEq α] {i j : α} (h : i ≠ j) :
    kroneckerDelta i j = 0 := by simp [kroneckerDelta, h]

lemma kroneckerDelta_comm {α : Type*} [DecidableEq α] (i j : α) :
    kroneckerDelta i j = kroneckerDelta j i := by
  by_cases h : i = j
  · subst h; rfl
  · rw [kroneckerDelta_of_ne h, kroneckerDelta_of_ne (Ne.symm h)]

@[simp] lemma sum_kroneckerDelta_mul {α : Type*} [Fintype α] [DecidableEq α] (j : α) (f : α → ℂ) :
    ∑ i : α, kroneckerDelta i j * f i = f j := by simp [kroneckerDelta]

@[simp] lemma sum_kroneckerDelta_right_mul {α : Type*} [Fintype α] [DecidableEq α] (j : α)
    (f : α → ℂ) : ∑ i : α, kroneckerDelta j i * f i = f j := by simp [kroneckerDelta]

end KroneckerDelta

section BundledSegreCofactor

open Matrix Finset Filter Set
open scoped Topology

private abbrev GraphDom (n : ℕ) := (Fin n → ℂ) × (Fin (n + 1) → ℂ)

/-- Bundled Segre--Levi cofactor $\mathrm{adj}(L_n(\Theta)(x))_{\mu, \ell + 1}$, the
$(\mu, \ell.\mathrm{succ})$-entry of the adjugate matrix of `leviMatrixCn1 n Θ x`. -/
@[expose] noncomputable def leviCofactor (n : ℕ) (Θ : (Fin n → ℂ) × (Fin (n + 1) → ℂ) → ℂ)
    (l : Fin n) (μ : Fin (n + 1)) (x : (Fin n → ℂ) × (Fin (n + 1) → ℂ)) : ℂ :=
  (leviMatrixCn1 n Θ x).adjugate μ l.succ

lemma leviCofactor_def (n : ℕ) (Θ : (Fin n → ℂ) × (Fin (n + 1) → ℂ) → ℂ)
    (l : Fin n) (μ : Fin (n + 1)) (x : (Fin n → ℂ) × (Fin (n + 1) → ℂ)) :
    leviCofactor n Θ l μ x = (leviMatrixCn1 n Θ x).adjugate μ l.succ := rfl

/-- Bundled $\ell$-th Segre cofactor derivation
$\mathcal{D}_\ell(\Theta)(F)(x) = \frac{1}{\Delta_n(\Theta)(x)} \sum_{\mu=0}^n
\mathrm{adj}(L_n(\Theta)(x))_{\mu, \ell + 1}\,\partial_{\underline{t}_\mu} F(x)$. -/
@[expose] noncomputable def segreCofactorDerivCn1 (n : ℕ)
    (Θ : (Fin n → ℂ) × (Fin (n + 1) → ℂ) → ℂ)
    (l : Fin n) (F : (Fin n → ℂ) × (Fin (n + 1) → ℂ) → ℂ)
    (x : (Fin n → ℂ) × (Fin (n + 1) → ℂ)) : ℂ :=
  (∑ μ : Fin (n + 1), leviCofactor n Θ l μ x * partialDerivTBarCn1 μ F x) / leviDetCn1 n Θ x

lemma segreCofactorDerivCn1_def (n : ℕ) (Θ : (Fin n → ℂ) × (Fin (n + 1) → ℂ) → ℂ)
    (l : Fin n) (F : (Fin n → ℂ) × (Fin (n + 1) → ℂ) → ℂ)
    (x : (Fin n → ℂ) × (Fin (n + 1) → ℂ)) :
    segreCofactorDerivCn1 n Θ l F x =
      (∑ μ : Fin (n + 1), leviCofactor n Θ l μ x * partialDerivTBarCn1 μ F x) /
        leviDetCn1 n Θ x := rfl

/-- Cramer's rule row-cofactor identity $\sum_\mu L_n(\Theta)(x)_{i, \mu}\,
\mathrm{adj}(L_n(\Theta)(x))_{\mu, \ell + 1} = \delta_{i, \ell + 1}\,\Delta_n(\Theta)(x)$. -/
theorem sum_leviMatrixCn1_mul_leviCofactor (n : ℕ) (Θ : (Fin n → ℂ) × (Fin (n + 1) → ℂ) → ℂ)
    (i : Fin (n + 1)) (l : Fin n) (x : (Fin n → ℂ) × (Fin (n + 1) → ℂ)) :
    ∑ μ : Fin (n + 1), leviMatrixCn1 n Θ x i μ * leviCofactor n Θ l μ x =
      if i = l.succ then leviDetCn1 n Θ x else 0 := by
  simpa [Matrix.mul_apply, leviCofactor_def, leviDetCn1_def, Matrix.one_apply] using
    congr_fun (congr_fun (Matrix.mul_adjugate (leviMatrixCn1 n Θ x)) i) l.succ

/-- Commuted Cramer's rule row-cofactor identity $\sum_\mu \mathrm{adj}(L_n(\Theta)(x))_{\mu,
\ell + 1}\,L_n(\Theta)(x)_{i, \mu} = \delta_{i, \ell + 1}\,\Delta_n(\Theta)(x)$. -/
theorem sum_leviCofactor_mul_leviMatrixCn1 (n : ℕ) (Θ : (Fin n → ℂ) × (Fin (n + 1) → ℂ) → ℂ)
    (i : Fin (n + 1)) (l : Fin n) (x : (Fin n → ℂ) × (Fin (n + 1) → ℂ)) :
    ∑ μ : Fin (n + 1), leviCofactor n Θ l μ x * leviMatrixCn1 n Θ x i μ =
      if i = l.succ then leviDetCn1 n Θ x else 0 := by
  rw [show (∑ μ : Fin (n + 1), leviCofactor n Θ l μ x * leviMatrixCn1 n Θ x i μ) =
      ∑ μ : Fin (n + 1), leviMatrixCn1 n Θ x i μ * leviCofactor n Θ l μ x from
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _, sum_leviMatrixCn1_mul_leviCofactor]

@[simp] lemma sum_leviCofactor_mul_partialDerivTBarCn1 (n : ℕ)
    (Θ : (Fin n → ℂ) × (Fin (n + 1) → ℂ) → ℂ) (l : Fin n) (x : (Fin n → ℂ) × (Fin (n + 1) → ℂ)) :
    ∑ μ : Fin (n + 1), leviCofactor n Θ l μ x * partialDerivTBarCn1 μ Θ x = 0 := by
  simpa [leviMatrixCn1_zero, (Fin.succ_ne_zero l).symm] using
    sum_leviCofactor_mul_leviMatrixCn1 n Θ 0 l x

lemma sum_leviCofactor_mul_partialDerivZCn1_partialDerivTBarCn1 (n : ℕ)
    (Θ : (Fin n → ℂ) × (Fin (n + 1) → ℂ) → ℂ) (k l : Fin n)
    (x : (Fin n → ℂ) × (Fin (n + 1) → ℂ)) :
    ∑ μ : Fin (n + 1), leviCofactor n Θ l μ x * partialDerivZCn1 k (partialDerivTBarCn1 μ Θ) x =
      kroneckerDelta k l * leviDetCn1 n Θ x := by
  have h := sum_leviCofactor_mul_leviMatrixCn1 n Θ k.succ l x
  simp only [leviMatrixCn1_succ, Fin.succ_inj] at h
  rw [h, kroneckerDelta_def]; split_ifs <;> ring

@[simp] lemma segreCofactorDerivCn1_const (n : ℕ) (Θ : (Fin n → ℂ) × (Fin (n + 1) → ℂ) → ℂ)
    (l : Fin n) (c : ℂ) (x : (Fin n → ℂ) × (Fin (n + 1) → ℂ)) :
    segreCofactorDerivCn1 n Θ l (fun _ ↦ c) x = 0 := by
  rw [segreCofactorDerivCn1_def, Finset.sum_eq_zero fun μ _ ↦ by
    rw [partialDerivTBarCn1_def, dirDeriv_const, mul_zero], zero_div]

@[simp] lemma segreCofactorDerivCn1_zero (n : ℕ) (Θ : (Fin n → ℂ) × (Fin (n + 1) → ℂ) → ℂ)
    (l : Fin n) (x : (Fin n → ℂ) × (Fin (n + 1) → ℂ)) :
    segreCofactorDerivCn1 n Θ l 0 x = 0 := segreCofactorDerivCn1_const n Θ l 0 x

@[simp] lemma segreCofactorDerivCn1_self (n : ℕ) (Θ : (Fin n → ℂ) × (Fin (n + 1) → ℂ) → ℂ)
    (l : Fin n) (x : (Fin n → ℂ) × (Fin (n + 1) → ℂ)) :
    segreCofactorDerivCn1 n Θ l Θ x = 0 := by
  rw [segreCofactorDerivCn1_def, sum_leviCofactor_mul_partialDerivTBarCn1, zero_div]

/-- At any Segre--Levi nondegenerate point where $\Theta$ is complex-analytic,
`segreCofactorDerivCn1 n Θ l` sends $\partial_{z_k} \Theta$ to $\delta_{k, \ell}$. -/
theorem segreCofactorDerivCn1_partialDerivZCn1 {n : ℕ}
    {Θ : (Fin n → ℂ) × (Fin (n + 1) → ℂ) → ℂ} {x : (Fin n → ℂ) × (Fin (n + 1) → ℂ)}
    (hΘ : AnalyticAt ℂ Θ x) (hΔ : IsLeviNondegenerateCn1At n Θ x) (k l : Fin n) :
    segreCofactorDerivCn1 n Θ l (partialDerivZCn1 k Θ) x = kroneckerDelta k l := by
  rw [segreCofactorDerivCn1_def, show (∑ μ : Fin (n + 1),
      leviCofactor n Θ l μ x * partialDerivTBarCn1 μ (partialDerivZCn1 k Θ) x) =
      ∑ μ : Fin (n + 1),
        leviCofactor n Θ l μ x * partialDerivZCn1 k (partialDerivTBarCn1 μ Θ) x from
    Finset.sum_congr rfl fun μ _ ↦ by rw [partialDerivZCn1_partialDerivTBarCn1_comm hΘ k μ],
    sum_leviCofactor_mul_partialDerivZCn1_partialDerivTBarCn1,
    mul_div_cancel_right₀ _ (isLeviNondegenerateCn1At_iff.mp hΔ)]

private lemma leviMatrixCn1_eventuallyEq {n : ℕ} {Θ₁ Θ₂ : GraphDom n → ℂ} {x : GraphDom n}
    (hΘ : Θ₁ =ᶠ[𝓝 x] Θ₂) : leviMatrixCn1 n Θ₁ =ᶠ[𝓝 x] leviMatrixCn1 n Θ₂ := by
  have h0 : ∀ μ, partialDerivTBarCn1 μ Θ₁ =ᶠ[𝓝 x] partialDerivTBarCn1 μ Θ₂ :=
    fun μ ↦ dirDeriv_eventuallyEq hΘ (dirTBarCn1 μ)
  have h1 : ∀ k μ, partialDerivZCn1 k (partialDerivTBarCn1 μ Θ₁) =ᶠ[𝓝 x]
      partialDerivZCn1 k (partialDerivTBarCn1 μ Θ₂) :=
    fun k μ ↦ dirDeriv_eventuallyEq (h0 μ) (dirZCn1 k)
  rw [Filter.eventuallyEq_iff_exists_mem]
  refine ⟨(⋂ μ, {y | partialDerivTBarCn1 μ Θ₁ y = partialDerivTBarCn1 μ Θ₂ y}) ∩
      ⋂ (k : Fin n) (μ : Fin (n + 1)),
        {y | partialDerivZCn1 k (partialDerivTBarCn1 μ Θ₁) y =
          partialDerivZCn1 k (partialDerivTBarCn1 μ Θ₂) y},
    inter_mem (iInter_mem.mpr h0) (iInter_mem.mpr fun k ↦ iInter_mem.mpr (h1 k)),
    fun y ⟨hy0, hy1⟩ ↦ Matrix.ext fun i μ ↦
      Fin.cases (mem_iInter.mp hy0 μ) (fun k ↦ mem_iInter.mp (mem_iInter.mp hy1 k) μ) i⟩

/-- Local germ congruence of `leviCofactor`. -/
theorem leviCofactor_eventuallyEq {n : ℕ}
    {Θ₁ Θ₂ : (Fin n → ℂ) × (Fin (n + 1) → ℂ) → ℂ} {x : (Fin n → ℂ) × (Fin (n + 1) → ℂ)}
    (hΘ : Θ₁ =ᶠ[𝓝 x] Θ₂) (l : Fin n) (μ : Fin (n + 1)) :
    leviCofactor n Θ₁ l μ =ᶠ[𝓝 x] leviCofactor n Θ₂ l μ :=
  (leviMatrixCn1_eventuallyEq hΘ).mono fun _ hy ↦ by rw [leviCofactor_def, leviCofactor_def, hy]

/-- Local germ congruence of `segreCofactorDerivCn1` in its function argument $F$. -/
theorem segreCofactorDerivCn1_eventuallyEq {n : ℕ}
    {Θ F₁ F₂ : (Fin n → ℂ) × (Fin (n + 1) → ℂ) → ℂ} {x : (Fin n → ℂ) × (Fin (n + 1) → ℂ)}
    (l : Fin n) (hF : F₁ =ᶠ[𝓝 x] F₂) :
    segreCofactorDerivCn1 n Θ l F₁ =ᶠ[𝓝 x] segreCofactorDerivCn1 n Θ l F₂ := by
  have hd : ∀ μ : Fin (n + 1), partialDerivTBarCn1 μ F₁ =ᶠ[𝓝 x] partialDerivTBarCn1 μ F₂ :=
    fun μ ↦ dirDeriv_eventuallyEq hF (dirTBarCn1 μ)
  filter_upwards [iInter_mem.mpr hd] with y hy
  rw [segreCofactorDerivCn1_def, segreCofactorDerivCn1_def]
  congr 1; exact Finset.sum_congr rfl fun μ _ ↦ by rw [mem_iInter.mp hy μ]

private lemma analyticAt_matrix_det_cn1 {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [Fintype ι] [DecidableEq ι] {A : E → Matrix ι ι ℂ} {x : E}
    (hA : ∀ i j, AnalyticAt ℂ (fun y ↦ A y i j) x) : AnalyticAt ℂ (fun y ↦ (A y).det) x := by
  rw [show (fun y ↦ (A y).det) =
      fun y ↦ ∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : ι, A y (σ i) i from
    funext fun y ↦ by
      rw [Matrix.det_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [Units.smul_def, zsmul_eq_mul]]
  exact Finset.analyticAt_fun_sum Finset.univ fun σ _ ↦
    analyticAt_const.mul (Finset.analyticAt_fun_prod Finset.univ fun i _ ↦ hA (σ i) i)

/-- Analyticity of `leviCofactor` whenever $\Theta$ is complex-analytic at $x$. -/
@[fun_prop] theorem analyticAt_leviCofactor {n : ℕ} {Θ : (Fin n → ℂ) × (Fin (n + 1) → ℂ) → ℂ}
    {x : (Fin n → ℂ) × (Fin (n + 1) → ℂ)} (hΘ : AnalyticAt ℂ Θ x) (l : Fin n) (μ : Fin (n + 1)) :
    AnalyticAt ℂ (leviCofactor n Θ l μ) x := by
  rw [show leviCofactor n Θ l μ =
      fun y ↦ ((leviMatrixCn1 n Θ y).updateRow l.succ (Pi.single μ 1)).det from
    funext fun y ↦ Matrix.adjugate_apply (leviMatrixCn1 n Θ y) μ l.succ]
  refine analyticAt_matrix_det_cn1 fun r c ↦ ?_
  by_cases hr : r = l.succ
  · subst hr; simpa [Matrix.updateRow_self] using (analyticAt_const (𝕜 := ℂ) (x := x))
  · simpa [Matrix.updateRow_ne hr] using analyticAt_leviMatrixCn1_entry hΘ r c

/-- If $\Theta$ and $F$ are complex-analytic at $x$ and $\Theta$ is Segre--Levi nondegenerate at
$x$, then `segreCofactorDerivCn1 n Θ l F` is complex-analytic at $x$. -/
theorem analyticAt_segreCofactorDerivCn1 {n : ℕ}
    {Θ F : (Fin n → ℂ) × (Fin (n + 1) → ℂ) → ℂ} {x : (Fin n → ℂ) × (Fin (n + 1) → ℂ)}
    (hΘ : AnalyticAt ℂ Θ x) (hF : AnalyticAt ℂ F x) (hΔ : IsLeviNondegenerateCn1At n Θ x)
    (l : Fin n) : AnalyticAt ℂ (segreCofactorDerivCn1 n Θ l F) x := by
  rw [funext (segreCofactorDerivCn1_def n Θ l F)]
  exact (Finset.analyticAt_fun_sum Finset.univ fun μ _ ↦
    (analyticAt_leviCofactor hΘ l μ).mul (analyticAt_partialDerivTBarCn1 hF μ)).div
    (analyticAt_leviDetCn1 hΘ) (isLeviNondegenerateCn1At_iff.mp hΔ)

/-- Translation invariance of `leviCofactor` under recentering. -/
@[simp] theorem leviCofactor_recenterGraphingFun (n : ℕ) (Θ : (Fin n → ℂ) × (Fin (n + 1) → ℂ) → ℂ)
    (p x : (Fin n → ℂ) × (Fin (n + 1) → ℂ)) (l : Fin n) (μ : Fin (n + 1)) :
    leviCofactor n (recenterGraphingFun Θ p) l μ x = leviCofactor n Θ l μ (x + p) := by
  rw [leviCofactor_def, leviCofactor_def, leviMatrixCn1_recenterGraphingFun]

/-- Translation invariance of `segreCofactorDerivCn1` under recentering. -/
@[simp] theorem segreCofactorDerivCn1_recenterGraphingFun (n : ℕ)
    (Θ F : (Fin n → ℂ) × (Fin (n + 1) → ℂ) → ℂ) (p x : (Fin n → ℂ) × (Fin (n + 1) → ℂ))
    (l : Fin n) : segreCofactorDerivCn1 n (recenterGraphingFun Θ p) l (fun y ↦ F (y + p)) x =
      segreCofactorDerivCn1 n Θ l F (x + p) := by
  simp only [segreCofactorDerivCn1_def, leviCofactor_recenterGraphingFun,
    leviDetCn1_recenterGraphingFun, partialDerivTBarCn1_def, dirDeriv_comp_add_right]

@[simp] lemma segreCofactorDerivCn1_recenterGraphingFun_recenter (n : ℕ)
    (Θ F : (Fin n → ℂ) × (Fin (n + 1) → ℂ) → ℂ) (p x : (Fin n → ℂ) × (Fin (n + 1) → ℂ))
    (l : Fin n) :
    segreCofactorDerivCn1 n (recenterGraphingFun Θ p) l (recenterGraphingFun F p) x =
      segreCofactorDerivCn1 n Θ l F (x + p) := by
  simp only [segreCofactorDerivCn1_def, leviCofactor_recenterGraphingFun,
    partialDerivTBarCn1_recenterGraphingFun, leviDetCn1_recenterGraphingFun]

/-- Under `equivFinOneGraphArg`, the $n = 1$ bundled Segre cofactor derivation coincides
identically with the scalar Segre cofactor derivation `segreDerivC2`. -/
@[simp] theorem segreCofactorDerivCn1_one_comp_equivFinOneGraphArg (Θ F : ℂ × ℂ × ℂ → ℂ)
    (x : (Fin 1 → ℂ) × (Fin 2 → ℂ)) :
    segreCofactorDerivCn1 1 (Θ ∘ equivFinOneGraphArg) 0 (F ∘ equivFinOneGraphArg) x =
      segreDerivC2 Θ F (equivFinOneGraphArg x) := by
  have hzb : equivFinOneGraphArg (dirTBarCn1 0) = dirZBar := by
    rw [equivFinOneGraphArg_apply, dirZBar_def]; simp
  have hwb : equivFinOneGraphArg (dirTBarCn1 1) = dirWBar := by
    rw [equivFinOneGraphArg_apply, dirWBar_def]; simp
  have hc0 : leviCofactor 1 (Θ ∘ equivFinOneGraphArg) 0 0 x =
      -partialDerivC3 0 0 1 Θ (equivFinOneGraphArg x) := by
    rw [leviCofactor_def, leviMatrixCn1_one_comp_equivFinOneGraphArg, Matrix.adjugate_fin_two]; rfl
  have hc1 : leviCofactor 1 (Θ ∘ equivFinOneGraphArg) 0 1 x =
      partialDerivC3 0 1 0 Θ (equivFinOneGraphArg x) := by
    rw [leviCofactor_def, leviMatrixCn1_one_comp_equivFinOneGraphArg, Matrix.adjugate_fin_two]; rfl
  rw [segreCofactorDerivCn1_def, Fin.sum_univ_two, hc0, hc1,
    leviDetCn1_one_comp_equivFinOneGraphArg, partialDerivTBarCn1_def, partialDerivTBarCn1_def,
    dirDeriv_comp_equivFinOneGraphArg, dirDeriv_comp_equivFinOneGraphArg, hzb, hwb,
    ← partialDerivC3_zero_one_zero_eq, ← partialDerivC3_zero_zero_one_eq, segreDerivC2_def]

end BundledSegreCofactor

/-! ### Part 3: Hachtroudi's 4-Tensor Trace-Elimination Operator -/

section HachtroudiOperator

private lemma natCast_add_one_ne_zero (n : ℕ) : (n : ℂ) + 1 ≠ 0 := by
  exact_mod_cast Nat.succ_ne_zero n

private lemma natCast_add_two_ne_zero (n : ℕ) : (n : ℂ) + 2 ≠ 0 := by
  exact_mod_cast Nat.succ_ne_zero (n + 1)

/-- Single-trace contraction sum
$\sum_{\ell_3} (\delta_{k_1, \ell_1} T_{\ell_3, k_2}^{\ell_3, \ell_2} +
\delta_{k_1, \ell_2} T_{\ell_3, k_2}^{\ell_1, \ell_3} +
\delta_{k_2, \ell_1} T_{k_1, \ell_3}^{\ell_3, \ell_2} +
\delta_{k_2, \ell_2} T_{k_1, \ell_3}^{\ell_1, \ell_3})$ in Hachtroudi's operator. -/
@[expose] noncomputable def hachtroudiSingleTrace {n : ℕ}
    (T : Fin n → Fin n → Fin n → Fin n → ℂ) (k₁ k₂ l₁ l₂ : Fin n) : ℂ :=
  ∑ l₃ : Fin n, (kroneckerDelta k₁ l₁ * T l₃ k₂ l₃ l₂ + kroneckerDelta k₁ l₂ * T l₃ k₂ l₁ l₃ +
    kroneckerDelta k₂ l₁ * T k₁ l₃ l₃ l₂ + kroneckerDelta k₂ l₂ * T k₁ l₃ l₁ l₃)

lemma hachtroudiSingleTrace_def {n : ℕ} (T : Fin n → Fin n → Fin n → Fin n → ℂ)
    (k₁ k₂ l₁ l₂ : Fin n) :
    hachtroudiSingleTrace T k₁ k₂ l₁ l₂ = ∑ l₃ : Fin n,
      (kroneckerDelta k₁ l₁ * T l₃ k₂ l₃ l₂ + kroneckerDelta k₁ l₂ * T l₃ k₂ l₁ l₃ +
        kroneckerDelta k₂ l₁ * T k₁ l₃ l₃ l₂ + kroneckerDelta k₂ l₂ * T k₁ l₃ l₁ l₃) := rfl

/-- Double-trace scalar contraction $\sum_{\ell_3, \ell_4} T_{\ell_3, \ell_4}^{\ell_3, \ell_4}$ in
Hachtroudi's operator. -/
@[expose] noncomputable def hachtroudiDoubleTrace {n : ℕ}
    (T : Fin n → Fin n → Fin n → Fin n → ℂ) : ℂ :=
  ∑ l₃ : Fin n, ∑ l₄ : Fin n, T l₃ l₄ l₃ l₄

lemma hachtroudiDoubleTrace_def {n : ℕ} (T : Fin n → Fin n → Fin n → Fin n → ℂ) :
    hachtroudiDoubleTrace T = ∑ l₃ : Fin n, ∑ l₄ : Fin n, T l₃ l₄ l₃ l₄ := rfl

/-- Hachtroudi's trace-elimination operator $\mathcal{H}_n(T)$ on complex $4$-tensors
$T : \mathrm{Fin}\, n \to \mathrm{Fin}\, n \to \mathrm{Fin}\, n \to \mathrm{Fin}\, n \to
\mathbb{C}$. -/
@[expose] noncomputable def hachtroudiOperator {n : ℕ}
    (T : Fin n → Fin n → Fin n → Fin n → ℂ) (k₁ k₂ l₁ l₂ : Fin n) : ℂ :=
  T k₁ k₂ l₁ l₂ - hachtroudiSingleTrace T k₁ k₂ l₁ l₂ / ((n : ℂ) + 2) +
    (kroneckerDelta k₁ l₁ * kroneckerDelta k₂ l₂ + kroneckerDelta k₂ l₁ * kroneckerDelta k₁ l₂) *
      hachtroudiDoubleTrace T / (((n : ℂ) + 1) * ((n : ℂ) + 2))

lemma hachtroudiOperator_def {n : ℕ} (T : Fin n → Fin n → Fin n → Fin n → ℂ)
    (k₁ k₂ l₁ l₂ : Fin n) :
    hachtroudiOperator T k₁ k₂ l₁ l₂ =
      T k₁ k₂ l₁ l₂ - hachtroudiSingleTrace T k₁ k₂ l₁ l₂ / ((n : ℂ) + 2) +
        (kroneckerDelta k₁ l₁ * kroneckerDelta k₂ l₂ +
            kroneckerDelta k₂ l₁ * kroneckerDelta k₁ l₂) *
          hachtroudiDoubleTrace T / (((n : ℂ) + 1) * ((n : ℂ) + 2)) := rfl

/-- Bi-symmetry of a complex $4$-tensor $T_{k_1, k_2}^{\ell_1, \ell_2}$ in $(k_1, k_2)$ and in
$(\ell_1, \ell_2)$. -/
@[expose] def IsBiSymmetricTensor {n : ℕ} (T : Fin n → Fin n → Fin n → Fin n → ℂ) : Prop :=
  (∀ k₁ k₂ l₁ l₂, T k₁ k₂ l₁ l₂ = T k₂ k₁ l₁ l₂) ∧
    (∀ k₁ k₂ l₁ l₂, T k₁ k₂ l₁ l₂ = T k₁ k₂ l₂ l₁)

lemma isBiSymmetricTensor_iff {n : ℕ} {T : Fin n → Fin n → Fin n → Fin n → ℂ} :
    IsBiSymmetricTensor T ↔
      (∀ k₁ k₂ l₁ l₂, T k₁ k₂ l₁ l₂ = T k₂ k₁ l₁ l₂) ∧
        (∀ k₁ k₂ l₁ l₂, T k₁ k₂ l₁ l₂ = T k₁ k₂ l₂ l₁) := Iff.rfl

/-- Pure projective-trace $4$-tensor
$\delta_{k_1, \ell_1} A_{k_2}^{\ell_2} + \delta_{k_1, \ell_2} A_{k_2}^{\ell_1} +
\delta_{k_2, \ell_1} A_{k_1}^{\ell_2} + \delta_{k_2, \ell_2} A_{k_1}^{\ell_1}$ associated to
$A : \mathrm{Fin}\, n \to \mathrm{Fin}\, n \to \mathbb{C}$. -/
@[expose] noncomputable def projectiveTraceTensor {n : ℕ} (A : Fin n → Fin n → ℂ)
    (k₁ k₂ l₁ l₂ : Fin n) : ℂ :=
  kroneckerDelta k₁ l₁ * A k₂ l₂ + kroneckerDelta k₁ l₂ * A k₂ l₁ +
    kroneckerDelta k₂ l₁ * A k₁ l₂ + kroneckerDelta k₂ l₂ * A k₁ l₁

lemma projectiveTraceTensor_def {n : ℕ} (A : Fin n → Fin n → ℂ) (k₁ k₂ l₁ l₂ : Fin n) :
    projectiveTraceTensor A k₁ k₂ l₁ l₂ =
      kroneckerDelta k₁ l₁ * A k₂ l₂ + kroneckerDelta k₁ l₂ * A k₂ l₁ +
        kroneckerDelta k₂ l₁ * A k₁ l₂ + kroneckerDelta k₂ l₂ * A k₁ l₁ := rfl

@[simp] lemma hachtroudiOperator_zero {n : ℕ} (k₁ k₂ l₁ l₂ : Fin n) :
    hachtroudiOperator (0 : Fin n → Fin n → Fin n → Fin n → ℂ) k₁ k₂ l₁ l₂ = 0 := by
  simp [hachtroudiOperator_def, hachtroudiSingleTrace_def, hachtroudiDoubleTrace_def]

/-- Additivity of `hachtroudiOperator`. -/
theorem hachtroudiOperator_add {n : ℕ} (T₁ T₂ : Fin n → Fin n → Fin n → Fin n → ℂ)
    (k₁ k₂ l₁ l₂ : Fin n) :
    hachtroudiOperator (T₁ + T₂) k₁ k₂ l₁ l₂ =
      hachtroudiOperator T₁ k₁ k₂ l₁ l₂ + hachtroudiOperator T₂ k₁ k₂ l₁ l₂ := by
  have h1 : hachtroudiSingleTrace (T₁ + T₂) k₁ k₂ l₁ l₂ =
      hachtroudiSingleTrace T₁ k₁ k₂ l₁ l₂ + hachtroudiSingleTrace T₂ k₁ k₂ l₁ l₂ := by
    simp only [hachtroudiSingleTrace_def, Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2 : hachtroudiDoubleTrace (T₁ + T₂) =
      hachtroudiDoubleTrace T₁ + hachtroudiDoubleTrace T₂ := by
    simp only [hachtroudiDoubleTrace_def, Pi.add_apply, Finset.sum_add_distrib]
  simp only [hachtroudiOperator_def, Pi.add_apply, h1, h2]; ring

/-- $\mathbb{C}$-homogeneity of `hachtroudiOperator`. -/
theorem hachtroudiOperator_smul {n : ℕ} (c : ℂ) (T : Fin n → Fin n → Fin n → Fin n → ℂ)
    (k₁ k₂ l₁ l₂ : Fin n) :
    hachtroudiOperator (c • T) k₁ k₂ l₁ l₂ = c * hachtroudiOperator T k₁ k₂ l₁ l₂ := by
  have h1 : hachtroudiSingleTrace (c • T) k₁ k₂ l₁ l₂ =
      c * hachtroudiSingleTrace T k₁ k₂ l₁ l₂ := by
    simp only [hachtroudiSingleTrace_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2 : hachtroudiDoubleTrace (c • T) = c * hachtroudiDoubleTrace T := by
    simp only [hachtroudiDoubleTrace_def, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  simp only [hachtroudiOperator_def, Pi.smul_apply, smul_eq_mul, h1, h2]; ring

lemma hachtroudiOperator_neg {n : ℕ} (T : Fin n → Fin n → Fin n → Fin n → ℂ)
    (k₁ k₂ l₁ l₂ : Fin n) :
    hachtroudiOperator (-T) k₁ k₂ l₁ l₂ = -hachtroudiOperator T k₁ k₂ l₁ l₂ := by
  rw [show -T = (-1 : ℂ) • T by ext; simp, hachtroudiOperator_smul]; ring

/-- Subtractivity of `hachtroudiOperator`. -/
theorem hachtroudiOperator_sub {n : ℕ} (T₁ T₂ : Fin n → Fin n → Fin n → Fin n → ℂ)
    (k₁ k₂ l₁ l₂ : Fin n) :
    hachtroudiOperator (T₁ - T₂) k₁ k₂ l₁ l₂ =
      hachtroudiOperator T₁ k₁ k₂ l₁ l₂ - hachtroudiOperator T₂ k₁ k₂ l₁ l₂ := by
  rw [sub_eq_add_neg, hachtroudiOperator_add, hachtroudiOperator_neg, ← sub_eq_add_neg]

/-- `hachtroudiOperator` preserves symmetry in the lower indices $(k_1, k_2)$. -/
theorem hachtroudiOperator_comm_lower {n : ℕ} {T : Fin n → Fin n → Fin n → Fin n → ℂ}
    (hT : ∀ a b c d, T a b c d = T b a c d) (k₁ k₂ l₁ l₂ : Fin n) :
    hachtroudiOperator T k₁ k₂ l₁ l₂ = hachtroudiOperator T k₂ k₁ l₁ l₂ := by
  have h1 : hachtroudiSingleTrace T k₁ k₂ l₁ l₂ = hachtroudiSingleTrace T k₂ k₁ l₁ l₂ :=
    Finset.sum_congr rfl fun l₃ _ ↦ by rw [hT l₃ k₂, hT l₃ k₂, hT k₁ l₃, hT k₁ l₃]; ring
  rw [hachtroudiOperator_def, hachtroudiOperator_def, hT k₁ k₂, h1]; ring

/-- `hachtroudiOperator` preserves symmetry in the upper indices $(\ell_1, \ell_2)$. -/
theorem hachtroudiOperator_comm_upper {n : ℕ} {T : Fin n → Fin n → Fin n → Fin n → ℂ}
    (hT : ∀ a b c d, T a b c d = T a b d c) (k₁ k₂ l₁ l₂ : Fin n) :
    hachtroudiOperator T k₁ k₂ l₁ l₂ = hachtroudiOperator T k₁ k₂ l₂ l₁ := by
  have h1 : hachtroudiSingleTrace T k₁ k₂ l₁ l₂ = hachtroudiSingleTrace T k₁ k₂ l₂ l₁ :=
    Finset.sum_congr rfl fun l₃ _ ↦ by
      rw [hT l₃ k₂ l₃ l₂, hT l₃ k₂ l₁ l₃, hT k₁ l₃ l₃ l₂, hT k₁ l₃ l₁ l₃]; ring
  rw [hachtroudiOperator_def, hachtroudiOperator_def, hT k₁ k₂ l₁ l₂, h1]; ring

/-- `hachtroudiOperator` preserves `IsBiSymmetricTensor`. -/
theorem isBiSymmetricTensor_hachtroudiOperator {n : ℕ} {T : Fin n → Fin n → Fin n → Fin n → ℂ}
    (hT : IsBiSymmetricTensor T) : IsBiSymmetricTensor (hachtroudiOperator T) :=
  ⟨hachtroudiOperator_comm_lower hT.1, hachtroudiOperator_comm_upper hT.2⟩

private lemma projectiveTraceTensor_comm_lower {n : ℕ} (A : Fin n → Fin n → ℂ)
    (k₁ k₂ l₁ l₂ : Fin n) :
    projectiveTraceTensor A k₁ k₂ l₁ l₂ = projectiveTraceTensor A k₂ k₁ l₁ l₂ := by
  rw [projectiveTraceTensor_def, projectiveTraceTensor_def]; ring

private lemma projectiveTraceTensor_comm_upper {n : ℕ} (A : Fin n → Fin n → ℂ)
    (k₁ k₂ l₁ l₂ : Fin n) :
    projectiveTraceTensor A k₁ k₂ l₁ l₂ = projectiveTraceTensor A k₁ k₂ l₂ l₁ := by
  rw [projectiveTraceTensor_def, projectiveTraceTensor_def]; ring

private lemma sum_projectiveTraceTensor_first_third {n : ℕ} (A : Fin n → Fin n → ℂ) (b d : Fin n) :
    (∑ l₃ : Fin n, projectiveTraceTensor A l₃ b l₃ d) =
      ((n : ℂ) + 2) * A b d + kroneckerDelta b d * ∑ l₃ : Fin n, A l₃ l₃ := by
  simp only [projectiveTraceTensor_def, Finset.sum_add_distrib, kroneckerDelta_self, one_mul,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    sum_kroneckerDelta_mul, sum_kroneckerDelta_right_mul, ← Finset.mul_sum]; ring

private lemma sum_projectiveTraceTensor_first_fourth {n : ℕ} (A : Fin n → Fin n → ℂ) (b c : Fin n) :
    (∑ l₃ : Fin n, projectiveTraceTensor A l₃ b c l₃) =
      ((n : ℂ) + 2) * A b c + kroneckerDelta b c * ∑ l₃ : Fin n, A l₃ l₃ := by
  simp_rw [projectiveTraceTensor_comm_upper A _ b c, sum_projectiveTraceTensor_first_third]

private lemma sum_projectiveTraceTensor_second_third {n : ℕ} (A : Fin n → Fin n → ℂ) (a d : Fin n) :
    (∑ l₃ : Fin n, projectiveTraceTensor A a l₃ l₃ d) =
      ((n : ℂ) + 2) * A a d + kroneckerDelta a d * ∑ l₃ : Fin n, A l₃ l₃ := by
  simp_rw [projectiveTraceTensor_comm_lower A a, sum_projectiveTraceTensor_first_third]

private lemma sum_projectiveTraceTensor_second_fourth {n : ℕ} (A : Fin n → Fin n → ℂ)
    (a c : Fin n) : (∑ l₃ : Fin n, projectiveTraceTensor A a l₃ c l₃) =
      ((n : ℂ) + 2) * A a c + kroneckerDelta a c * ∑ l₃ : Fin n, A l₃ l₃ := by
  simp_rw [projectiveTraceTensor_comm_lower A a, sum_projectiveTraceTensor_first_fourth]

private lemma hachtroudiDoubleTrace_projectiveTraceTensor {n : ℕ} (A : Fin n → Fin n → ℂ) :
    hachtroudiDoubleTrace (projectiveTraceTensor A) =
      2 * ((n : ℂ) + 1) * ∑ l₃ : Fin n, A l₃ l₃ := by
  rw [hachtroudiDoubleTrace_def, Finset.sum_comm]
  simp only [sum_projectiveTraceTensor_first_third, Finset.sum_add_distrib, ← Finset.mul_sum,
    kroneckerDelta_self, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]; ring

/-- `hachtroudiOperator` annihilates every pure projective-trace $4$-tensor
`projectiveTraceTensor A`. -/
@[simp] theorem hachtroudiOperator_projectiveTraceTensor {n : ℕ} (A : Fin n → Fin n → ℂ)
    (k₁ k₂ l₁ l₂ : Fin n) :
    hachtroudiOperator (projectiveTraceTensor A) k₁ k₂ l₁ l₂ = 0 := by
  have hn1 : (n : ℂ) + 1 ≠ 0 := natCast_add_one_ne_zero n
  have hn2 : (n : ℂ) + 2 ≠ 0 := natCast_add_two_ne_zero n
  rw [hachtroudiOperator_def, hachtroudiSingleTrace_def,
    hachtroudiDoubleTrace_projectiveTraceTensor]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_projectiveTraceTensor_first_third, sum_projectiveTraceTensor_first_fourth,
    sum_projectiveTraceTensor_second_third, sum_projectiveTraceTensor_second_fourth]
  rw [projectiveTraceTensor_def]
  field_simp [hn1, hn2]; ring

private lemma hachtroudiOperator_eq_sub_projectiveTraceTensor {n : ℕ}
    {T : Fin n → Fin n → Fin n → Fin n → ℂ} (hT : IsBiSymmetricTensor T)
    (k₁ k₂ l₁ l₂ : Fin n) :
    hachtroudiOperator T k₁ k₂ l₁ l₂ =
      T k₁ k₂ l₁ l₂ -
        projectiveTraceTensor (fun b d ↦ (∑ l₃ : Fin n, T l₃ b l₃ d) / ((n : ℂ) + 2) -
          hachtroudiDoubleTrace T * kroneckerDelta b d / (2 * ((n : ℂ) + 1) * ((n : ℂ) + 2)))
          k₁ k₂ l₁ l₂ := by
  have hn1 : (n : ℂ) + 1 ≠ 0 := natCast_add_one_ne_zero n
  have hn2 : (n : ℂ) + 2 ≠ 0 := natCast_add_two_ne_zero n
  have h12 : (∑ l₃ : Fin n, T l₃ k₂ l₁ l₃) = ∑ l₃ : Fin n, T l₃ k₂ l₃ l₁ :=
    Finset.sum_congr rfl fun l₃ _ ↦ hT.2 l₃ k₂ l₁ l₃
  have h21 : (∑ l₃ : Fin n, T k₁ l₃ l₃ l₂) = ∑ l₃ : Fin n, T l₃ k₁ l₃ l₂ :=
    Finset.sum_congr rfl fun l₃ _ ↦ hT.1 k₁ l₃ l₃ l₂
  have h22 : (∑ l₃ : Fin n, T k₁ l₃ l₁ l₃) = ∑ l₃ : Fin n, T l₃ k₁ l₃ l₁ :=
    Finset.sum_congr rfl fun l₃ _ ↦ by rw [hT.1 k₁ l₃ l₁ l₃, hT.2 l₃ k₁ l₁ l₃]
  rw [hachtroudiOperator_def, hachtroudiSingleTrace_def, projectiveTraceTensor_def]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, h12, h21, h22]
  field_simp [hn1, hn2]; ring

/-- For every bi-symmetric $4$-tensor $T$, the contracted trace
$\sum_{m} \mathcal{H}_n(T)_{m, k_2}^{m, \ell_2}$ vanishes identically. -/
theorem sum_hachtroudiOperator_left_eq_zero {n : ℕ} {T : Fin n → Fin n → Fin n → Fin n → ℂ}
    (hT : IsBiSymmetricTensor T) (k₂ l₂ : Fin n) :
    ∑ m : Fin n, hachtroudiOperator T m k₂ m l₂ = 0 := by
  have hn1 : (n : ℂ) + 1 ≠ 0 := natCast_add_one_ne_zero n
  have hn2 : (n : ℂ) + 2 ≠ 0 := natCast_add_two_ne_zero n
  let A : Fin n → Fin n → ℂ := fun b d ↦ (∑ l₃ : Fin n, T l₃ b l₃ d) / ((n : ℂ) + 2) -
    hachtroudiDoubleTrace T * kroneckerDelta b d / (2 * ((n : ℂ) + 1) * ((n : ℂ) + 2))
  have hdecomp : ∀ m : Fin n,
      hachtroudiOperator T m k₂ m l₂ = T m k₂ m l₂ - projectiveTraceTensor A m k₂ m l₂ :=
    fun m ↦ hachtroudiOperator_eq_sub_projectiveTraceTensor hT m k₂ m l₂
  have htr : (∑ a : Fin n, ∑ l₃ : Fin n, T l₃ a l₃ a) = hachtroudiDoubleTrace T := Finset.sum_comm
  simp_rw [hdecomp, Finset.sum_sub_distrib, sum_projectiveTraceTensor_first_third]
  simp only [A, Finset.sum_sub_distrib, ← Finset.sum_div, kroneckerDelta_self, mul_one,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, htr]
  field_simp [hn1, hn2]; ring

/-- Idempotence of Hachtroudi's operator on bi-symmetric $4$-tensors:
$\mathcal{H}_n(\mathcal{H}_n(T)) = \mathcal{H}_n(T)$. -/
theorem hachtroudiOperator_idempotent {n : ℕ} {T : Fin n → Fin n → Fin n → Fin n → ℂ}
    (hT : IsBiSymmetricTensor T) (k₁ k₂ l₁ l₂ : Fin n) :
    hachtroudiOperator (hachtroudiOperator T) k₁ k₂ l₁ l₂ =
      hachtroudiOperator T k₁ k₂ l₁ l₂ := by
  let A : Fin n → Fin n → ℂ := fun b d ↦ (∑ l₃ : Fin n, T l₃ b l₃ d) / ((n : ℂ) + 2) -
    hachtroudiDoubleTrace T * kroneckerDelta b d / (2 * ((n : ℂ) + 1) * ((n : ℂ) + 2))
  have hsub : hachtroudiOperator T = T - projectiveTraceTensor A :=
    funext fun a ↦ funext fun b ↦ funext fun c ↦ funext fun d ↦
      hachtroudiOperator_eq_sub_projectiveTraceTensor hT a b c d
  rw [hsub, hachtroudiOperator_sub, hachtroudiOperator_projectiveTraceTensor, sub_zero, ← hsub]

/-- In dimension $n = 1$, `hachtroudiOperator` vanishes identically on every $4$-tensor. -/
theorem hachtroudiOperator_one_eq_zero (T : Fin 1 → Fin 1 → Fin 1 → Fin 1 → ℂ)
    (k₁ k₂ l₁ l₂ : Fin 1) : hachtroudiOperator T k₁ k₂ l₁ l₂ = 0 := by
  rw [Fin.eq_zero k₁, Fin.eq_zero k₂, Fin.eq_zero l₁, Fin.eq_zero l₂,
    hachtroudiOperator_def, hachtroudiSingleTrace_def, hachtroudiDoubleTrace_def]
  simp only [Fin.sum_univ_one, kroneckerDelta_self, one_mul, Nat.cast_one]; ring

private def diagonalBasisTensor {n : ℕ} (i₀ : Fin n) (k₁ k₂ l₁ l₂ : Fin n) : ℂ :=
  if k₁ = i₀ ∧ k₂ = i₀ ∧ l₁ = i₀ ∧ l₂ = i₀ then 1 else 0

private lemma isBiSymmetricTensor_diagonalBasisTensor {n : ℕ} (i₀ : Fin n) :
    IsBiSymmetricTensor (diagonalBasisTensor i₀) := by
  refine ⟨fun a b c d ↦ ?_, fun a b c d ↦ ?_⟩ <;> simp only [diagonalBasisTensor]
  · exact if_congr ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h1, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h1, h3⟩⟩ rfl rfl
  · exact if_congr ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h4, h3⟩,
      fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h4, h3⟩⟩ rfl rfl

private lemma hachtroudiOperator_diagonalBasisTensor {n : ℕ} (i₀ : Fin n) :
    hachtroudiOperator (diagonalBasisTensor i₀) i₀ i₀ i₀ i₀ =
      (n : ℂ) * ((n : ℂ) - 1) / (((n : ℂ) + 1) * ((n : ℂ) + 2)) := by
  have hn1 : (n : ℂ) + 1 ≠ 0 := natCast_add_one_ne_zero n
  have hn2 : (n : ℂ) + 2 ≠ 0 := natCast_add_two_ne_zero n
  have h1 : hachtroudiSingleTrace (diagonalBasisTensor i₀) i₀ i₀ i₀ i₀ = 4 := by
    rw [hachtroudiSingleTrace_def, Finset.sum_eq_single i₀
      (fun j _ hji ↦ by simp [diagonalBasisTensor, hji])
      (fun hi ↦ False.elim (hi (Finset.mem_univ i₀)))]
    simp only [kroneckerDelta_self, diagonalBasisTensor, and_self, ↓reduceIte, mul_one]; ring
  have h2 : hachtroudiDoubleTrace (diagonalBasisTensor i₀) = 1 := by
    rw [hachtroudiDoubleTrace_def, Finset.sum_eq_single i₀
      (fun j _ hji ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [diagonalBasisTensor, hji])
      (fun hi ↦ False.elim (hi (Finset.mem_univ i₀))),
      Finset.sum_eq_single i₀ (fun j _ hji ↦ by simp [diagonalBasisTensor, hji])
      (fun hi ↦ False.elim (hi (Finset.mem_univ i₀)))]
    simp [diagonalBasisTensor]
  have h0 : diagonalBasisTensor i₀ i₀ i₀ i₀ i₀ = 1 := by simp [diagonalBasisTensor]
  rw [hachtroudiOperator_def, h0, h1, h2, kroneckerDelta_self]
  field_simp [hn1, hn2]; ring

/-- For every $n \ge 2$, `hachtroudiOperator` is nontrivial on bi-symmetric $4$-tensors
(evaluating to $\frac{n(n - 1)}{(n + 1)(n + 2)} \ne 0$ on the $(0, 0, 0, 0)$ basis tensor). -/
theorem exists_hachtroudiOperator_ne_zero {n : ℕ} (hn : 2 ≤ n) :
    ∃ (T : Fin n → Fin n → Fin n → Fin n → ℂ) (k₁ k₂ l₁ l₂ : Fin n),
      IsBiSymmetricTensor T ∧ hachtroudiOperator T k₁ k₂ l₁ l₂ ≠ 0 := by
  let i₀ : Fin n := ⟨0, by omega⟩
  refine ⟨diagonalBasisTensor i₀, i₀, i₀, i₀, i₀, isBiSymmetricTensor_diagonalBasisTensor i₀, ?_⟩
  rw [hachtroudiOperator_diagonalBasisTensor]
  have hn1' : (n : ℂ) - 1 ≠ 0 := by
    rw [sub_ne_zero, ← Nat.cast_one]; exact Nat.cast_injective.ne (by omega)
  exact div_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hn1')
    (mul_ne_zero (natCast_add_one_ne_zero n) (natCast_add_two_ne_zero n))

end HachtroudiOperator

/-! ### Part 4: Bundled Segre--Hachtroudi Curvature Tensor and Flatness -/

section SegreHachtroudiCurvature

open Filter Finset
open scoped Topology

/-- Bundled Segre--Hachtroudi curvature $4$-tensor
$\mathcal{W}_n(\Theta)(x)_{k_1, k_2}^{\ell_1, \ell_2}$ at
$x \in (\mathrm{Fin}\, n \to \mathbb{C}) \times (\mathrm{Fin}\, (n + 1) \to \mathbb{C})$. -/
@[expose] noncomputable def segreHachtroudiCurvature (n : ℕ)
    (Θ : (Fin n → ℂ) × (Fin (n + 1) → ℂ) → ℂ)
    (x : (Fin n → ℂ) × (Fin (n + 1) → ℂ)) (k₁ k₂ l₁ l₂ : Fin n) : ℂ :=
  hachtroudiOperator (fun a b c d ↦ segreCofactorDerivCn1 n Θ c
    (segreCofactorDerivCn1 n Θ d (partialDerivZCn1 a (partialDerivZCn1 b Θ))) x) k₁ k₂ l₁ l₂

lemma segreHachtroudiCurvature_def (n : ℕ) (Θ : (Fin n → ℂ) × (Fin (n + 1) → ℂ) → ℂ)
    (x : (Fin n → ℂ) × (Fin (n + 1) → ℂ)) (k₁ k₂ l₁ l₂ : Fin n) :
    segreHachtroudiCurvature n Θ x k₁ k₂ l₁ l₂ =
      hachtroudiOperator (fun a b c d ↦ segreCofactorDerivCn1 n Θ c
        (segreCofactorDerivCn1 n Θ d (partialDerivZCn1 a (partialDerivZCn1 b Θ))) x)
        k₁ k₂ l₁ l₂ := rfl

@[simp] lemma segreHachtroudiCurvature_one (Θ : (Fin 1 → ℂ) × (Fin 2 → ℂ) → ℂ)
    (x : (Fin 1 → ℂ) × (Fin 2 → ℂ)) (k₁ k₂ l₁ l₂ : Fin 1) :
    segreHachtroudiCurvature 1 Θ x k₁ k₂ l₁ l₂ = 0 := hachtroudiOperator_one_eq_zero _ k₁ k₂ l₁ l₂

/-- Bundled Segre--Hachtroudi flatness of $\Theta$ at $x_0$: $\Theta$ is complex-analytic and
Segre--Levi nondegenerate at $x_0$, and every component of `segreHachtroudiCurvature n Θ` vanishes
on a neighborhood of $x_0$. -/
@[expose] def IsSegreHachtroudiFlatAt (n : ℕ) (Θ : (Fin n → ℂ) × (Fin (n + 1) → ℂ) → ℂ)
    (x₀ : (Fin n → ℂ) × (Fin (n + 1) → ℂ)) : Prop :=
  AnalyticAt ℂ Θ x₀ ∧ IsLeviNondegenerateCn1At n Θ x₀ ∧
    ∀ k₁ k₂ l₁ l₂ : Fin n, (fun x ↦ segreHachtroudiCurvature n Θ x k₁ k₂ l₁ l₂) =ᶠ[𝓝 x₀] 0

lemma isSegreHachtroudiFlatAt_def (n : ℕ) (Θ : (Fin n → ℂ) × (Fin (n + 1) → ℂ) → ℂ)
    (x₀ : (Fin n → ℂ) × (Fin (n + 1) → ℂ)) :
    IsSegreHachtroudiFlatAt n Θ x₀ =
      (AnalyticAt ℂ Θ x₀ ∧ IsLeviNondegenerateCn1At n Θ x₀ ∧
        ∀ k₁ k₂ l₁ l₂ : Fin n,
          (fun x ↦ segreHachtroudiCurvature n Θ x k₁ k₂ l₁ l₂) =ᶠ[𝓝 x₀] 0) := rfl

lemma isSegreHachtroudiFlatAt_iff {n : ℕ}
    {Θ : (Fin n → ℂ) × (Fin (n + 1) → ℂ) → ℂ} {x₀ : (Fin n → ℂ) × (Fin (n + 1) → ℂ)} :
    IsSegreHachtroudiFlatAt n Θ x₀ ↔
      AnalyticAt ℂ Θ x₀ ∧ IsLeviNondegenerateCn1At n Θ x₀ ∧
        ∀ k₁ k₂ l₁ l₂ : Fin n,
          (fun x ↦ segreHachtroudiCurvature n Θ x k₁ k₂ l₁ l₂) =ᶠ[𝓝 x₀] 0 := Iff.rfl

/-- Analyticity extracted from `IsSegreHachtroudiFlatAt`. -/
lemma IsSegreHachtroudiFlatAt.analyticAt {n : ℕ}
    {Θ : (Fin n → ℂ) × (Fin (n + 1) → ℂ) → ℂ} {x₀ : (Fin n → ℂ) × (Fin (n + 1) → ℂ)}
    (h : IsSegreHachtroudiFlatAt n Θ x₀) : AnalyticAt ℂ Θ x₀ := h.1

/-- Segre--Levi nondegeneracy extracted from `IsSegreHachtroudiFlatAt`. -/
lemma IsSegreHachtroudiFlatAt.isLeviNondegenerateCn1At {n : ℕ}
    {Θ : (Fin n → ℂ) × (Fin (n + 1) → ℂ) → ℂ} {x₀ : (Fin n → ℂ) × (Fin (n + 1) → ℂ)}
    (h : IsSegreHachtroudiFlatAt n Θ x₀) : IsLeviNondegenerateCn1At n Θ x₀ := h.2.1

/-- The identically zero bundled graphing function is nowhere Segre--Hachtroudi flat. -/
theorem not_isSegreHachtroudiFlatAt_zero (n : ℕ)
    (x₀ : (Fin n → ℂ) × (Fin (n + 1) → ℂ)) : ¬IsSegreHachtroudiFlatAt n (fun _ ↦ 0) x₀ :=
  fun h ↦ not_isLeviNondegenerateCn1At_zero n x₀ h.isLeviNondegenerateCn1At

private lemma isLeviNondegenerateCn1At_recenterGraphingFun_iff (n : ℕ)
    (Θ : (Fin n → ℂ) × (Fin (n + 1) → ℂ) → ℂ) (p x₀ : (Fin n → ℂ) × (Fin (n + 1) → ℂ)) :
    IsLeviNondegenerateCn1At n (recenterGraphingFun Θ p) x₀ ↔
      IsLeviNondegenerateCn1At n Θ (x₀ + p) := by
  rw [isLeviNondegenerateCn1At_iff, isLeviNondegenerateCn1At_iff, leviDetCn1_recenterGraphingFun]

/-- Translation invariance of `segreHachtroudiCurvature` under recentering. -/
@[simp] theorem segreHachtroudiCurvature_recenterGraphingFun (n : ℕ)
    (Θ : (Fin n → ℂ) × (Fin (n + 1) → ℂ) → ℂ) (p x : (Fin n → ℂ) × (Fin (n + 1) → ℂ))
    (k₁ k₂ l₁ l₂ : Fin n) :
    segreHachtroudiCurvature n (recenterGraphingFun Θ p) x k₁ k₂ l₁ l₂ =
      segreHachtroudiCurvature n Θ (x + p) k₁ k₂ l₁ l₂ := by
  have hzz : ∀ a b : Fin n,
      partialDerivZCn1 a (partialDerivZCn1 b (recenterGraphingFun Θ p)) =
        fun y ↦ partialDerivZCn1 a (partialDerivZCn1 b Θ) (y + p) := fun a b ↦ by
    ext y
    rw [partialDerivZCn1_def, funext (partialDerivZCn1_recenterGraphingFun b Θ p),
      dirDeriv_comp_add_right, ← partialDerivZCn1_def]
  have hd1 : ∀ a b d : Fin n,
      segreCofactorDerivCn1 n (recenterGraphingFun Θ p) d
          (partialDerivZCn1 a (partialDerivZCn1 b (recenterGraphingFun Θ p))) =
        fun y ↦ segreCofactorDerivCn1 n Θ d (partialDerivZCn1 a (partialDerivZCn1 b Θ)) (y + p) :=
    fun a b d ↦ by
      rw [hzz a b]; exact funext fun y ↦ segreCofactorDerivCn1_recenterGraphingFun n Θ _ p y d
  have hd2 : (fun a b c d : Fin n ↦
      segreCofactorDerivCn1 n (recenterGraphingFun Θ p) c
        (segreCofactorDerivCn1 n (recenterGraphingFun Θ p) d
          (partialDerivZCn1 a (partialDerivZCn1 b (recenterGraphingFun Θ p)))) x) =
      fun a b c d ↦ segreCofactorDerivCn1 n Θ c
        (segreCofactorDerivCn1 n Θ d (partialDerivZCn1 a (partialDerivZCn1 b Θ))) (x + p) := by
    ext a b c d; rw [hd1 a b d, segreCofactorDerivCn1_recenterGraphingFun]
  rw [segreHachtroudiCurvature_def, segreHachtroudiCurvature_def, hd2]

/-- Translation invariance of `IsSegreHachtroudiFlatAt` under recentering. -/
theorem isSegreHachtroudiFlatAt_recenterGraphingFun_iff (n : ℕ)
    (Θ : (Fin n → ℂ) × (Fin (n + 1) → ℂ) → ℂ) (p x₀ : (Fin n → ℂ) × (Fin (n + 1) → ℂ)) :
    IsSegreHachtroudiFlatAt n (recenterGraphingFun Θ p) x₀ ↔
      IsSegreHachtroudiFlatAt n Θ (x₀ + p) := by
  rw [isSegreHachtroudiFlatAt_iff, isSegreHachtroudiFlatAt_iff, analyticAt_recenterGraphingFun_iff,
    isLeviNondegenerateCn1At_recenterGraphingFun_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h k₁ k₂ l₁ l₂ ↦ ?_, fun h k₁ k₂ l₁ l₂ ↦ ?_⟩
  · have hsub : ContinuousAt (fun y : (Fin n → ℂ) × (Fin (n + 1) → ℂ) ↦ y - p) (x₀ + p) :=
      continuousAt_id.sub continuousAt_const
    have hlim : Tendsto (fun y ↦ y - p) (𝓝 (x₀ + p)) (𝓝 x₀) := by
      simpa only [add_sub_cancel_right] using hsub.tendsto
    filter_upwards [hlim.eventually (h k₁ k₂ l₁ l₂)] with y hy
    simpa [segreHachtroudiCurvature_recenterGraphingFun, sub_add_cancel] using hy
  · have hadd : ContinuousAt (fun y : (Fin n → ℂ) × (Fin (n + 1) → ℂ) ↦ y + p) x₀ :=
      continuousAt_id.add continuousAt_const
    filter_upwards [hadd.tendsto.eventually (h k₁ k₂ l₁ l₂)] with y hy
    simpa [segreHachtroudiCurvature_recenterGraphingFun] using hy

/-- Recentered Segre--Hachtroudi flatness at $0$ is equivalent to Segre--Hachtroudi flatness at
$p$. -/
theorem isSegreHachtroudiFlatAt_recenterGraphingFun_zero_iff (n : ℕ)
    (Θ : (Fin n → ℂ) × (Fin (n + 1) → ℂ) → ℂ) (p : (Fin n → ℂ) × (Fin (n + 1) → ℂ)) :
    IsSegreHachtroudiFlatAt n (recenterGraphingFun Θ p) 0 ↔ IsSegreHachtroudiFlatAt n Θ p := by
  rw [isSegreHachtroudiFlatAt_recenterGraphingFun_iff, zero_add]

/-- If all second pure $z$-partial derivatives $\partial_{z_a}\partial_{z_b}\Theta$ vanish
identically, then `segreHachtroudiCurvature n Θ` vanishes everywhere. -/
theorem segreHachtroudiCurvature_of_partialDerivZCn1_two_eq_zero {n : ℕ}
    {Θ : (Fin n → ℂ) × (Fin (n + 1) → ℂ) → ℂ}
    (h : ∀ a b : Fin n, ∀ x, partialDerivZCn1 a (partialDerivZCn1 b Θ) x = 0)
    (x : (Fin n → ℂ) × (Fin (n + 1) → ℂ)) (k₁ k₂ l₁ l₂ : Fin n) :
    segreHachtroudiCurvature n Θ x k₁ k₂ l₁ l₂ = 0 := by
  have h0 : (fun a b c d : Fin n ↦ segreCofactorDerivCn1 n Θ c
      (segreCofactorDerivCn1 n Θ d (partialDerivZCn1 a (partialDerivZCn1 b Θ))) x) = 0 := by
    ext a b c d
    have hzz : partialDerivZCn1 a (partialDerivZCn1 b Θ) = 0 := funext (h a b)
    have hd : segreCofactorDerivCn1 n Θ d (0 : (Fin n → ℂ) × (Fin (n + 1) → ℂ) → ℂ) = 0 :=
      funext (segreCofactorDerivCn1_zero n Θ d)
    rw [hzz, hd, segreCofactorDerivCn1_zero]; rfl
  rw [segreHachtroudiCurvature_def, h0, hachtroudiOperator_zero]

/-- If $\Theta$ is complex-analytic and Segre--Levi nondegenerate at $x_0$ and all second pure
$z$-partial derivatives $\partial_{z_a}\partial_{z_b}\Theta$ vanish identically, then $\Theta$ is
Segre--Hachtroudi flat at $x_0$. -/
theorem isSegreHachtroudiFlatAt_of_partialDerivZCn1_two_eq_zero {n : ℕ}
    {Θ : (Fin n → ℂ) × (Fin (n + 1) → ℂ) → ℂ} {x₀ : (Fin n → ℂ) × (Fin (n + 1) → ℂ)}
    (hΘ : AnalyticAt ℂ Θ x₀) (hΔ : IsLeviNondegenerateCn1At n Θ x₀)
    (h : ∀ a b : Fin n, ∀ x, partialDerivZCn1 a (partialDerivZCn1 b Θ) x = 0) :
    IsSegreHachtroudiFlatAt n Θ x₀ :=
  ⟨hΘ, hΔ, fun k₁ k₂ l₁ l₂ ↦ Eventually.of_forall fun x ↦
    segreHachtroudiCurvature_of_partialDerivZCn1_two_eq_zero h x k₁ k₂ l₁ l₂⟩

@[simp] lemma partialDerivZCn1_heisenbergGraphingFunTBar (n k : ℕ) (m : Fin n)
    (x : (Fin n → ℂ) × (Fin (n + 1) → ℂ)) :
    partialDerivZCn1 m (heisenbergGraphingFunTBar n k) x =
      2 * Complex.I * heisenbergSign k m * x.2 (Fin.castSucc m) := by
  have hterm : ∀ j : Fin n, DifferentiableAt ℂ (fun q : (Fin n → ℂ) × (Fin (n + 1) → ℂ) ↦
      heisenbergSign k j * q.1 j * q.2 (Fin.castSucc j)) x := fun j ↦
    ((differentiableAt_fst_apply_cn1 j x).const_mul (heisenbergSign k j)).mul
      (differentiableAt_snd_apply_cn1 (Fin.castSucc j) x)
  have hsum : DifferentiableAt ℂ (fun q : (Fin n → ℂ) × (Fin (n + 1) → ℂ) ↦
      ∑ j : Fin n, heisenbergSign k j * q.1 j * q.2 (Fin.castSucc j)) x :=
    DifferentiableAt.fun_sum fun j _ ↦ hterm j
  rw [partialDerivZCn1_def, funext (heisenbergGraphingFunTBar_def n k),
    dirDeriv_add (dirZCn1 m) (differentiableAt_snd_apply_cn1 (Fin.last n) x)
      (hsum.const_mul (2 * Complex.I)),
    dirDeriv_snd_apply_cn1, dirZCn1_snd, zero_add,
    dirDeriv_const_mul (dirZCn1 m) (2 * Complex.I) hsum,
    dirDeriv_finset_sum (dirZCn1 m) Finset.univ (fun j _ ↦ hterm j)]
  have hstep : ∀ j : Fin n, dirDeriv ℂ (dirZCn1 m) (fun q : (Fin n → ℂ) × (Fin (n + 1) → ℂ) ↦
        heisenbergSign k j * q.1 j * q.2 (Fin.castSucc j)) x =
      heisenbergSign k j * Pi.single (M := fun _ ↦ ℂ) m 1 j * x.2 (Fin.castSucc j) := fun j ↦ by
    have h1 := differentiableAt_fst_apply_cn1 j x
    rw [dirDeriv_mul (dirZCn1 m) (h1.const_mul (heisenbergSign k j))
        (differentiableAt_snd_apply_cn1 (Fin.castSucc j) x),
      dirDeriv_const_mul (dirZCn1 m) (heisenbergSign k j) h1,
      dirDeriv_fst_apply_cn1, dirDeriv_snd_apply_cn1, dirZCn1_fst, dirZCn1_snd]; ring
  simp_rw [hstep]
  rw [Finset.sum_eq_single m (fun j _ hjm ↦ by simp [Pi.single_eq_of_ne hjm])
    (fun hm ↦ False.elim (hm (Finset.mem_univ m)))]; simp; ring

@[simp] lemma partialDerivZCn1_two_heisenbergGraphingFunTBar (n k : ℕ) (a b : Fin n)
    (x : (Fin n → ℂ) × (Fin (n + 1) → ℂ)) :
    partialDerivZCn1 a (partialDerivZCn1 b (heisenbergGraphingFunTBar n k)) x = 0 := by
  have hb : partialDerivZCn1 b (heisenbergGraphingFunTBar n k) =
      fun q : (Fin n → ℂ) × (Fin (n + 1) → ℂ) ↦
        (2 * Complex.I * heisenbergSign k b) * q.2 (Fin.castSucc b) :=
    funext (partialDerivZCn1_heisenbergGraphingFunTBar n k b)
  rw [hb, partialDerivZCn1_def, dirDeriv_const_mul (dirZCn1 a) (2 * Complex.I * heisenbergSign k b)
    (differentiableAt_snd_apply_cn1 (Fin.castSucc b) x), dirDeriv_snd_apply_cn1, dirZCn1_snd,
    mul_zero]

/-- Identical vanishing of `segreHachtroudiCurvature` on `heisenbergGraphingFunTBar n k`. -/
@[simp] theorem segreHachtroudiCurvature_heisenbergGraphingFunTBar (n k : ℕ)
    (x : (Fin n → ℂ) × (Fin (n + 1) → ℂ)) (k₁ k₂ l₁ l₂ : Fin n) :
    segreHachtroudiCurvature n (heisenbergGraphingFunTBar n k) x k₁ k₂ l₁ l₂ = 0 :=
  segreHachtroudiCurvature_of_partialDerivZCn1_two_eq_zero
    (partialDerivZCn1_two_heisenbergGraphingFunTBar n k) x k₁ k₂ l₁ l₂

/-- Every model Heisenberg $(k, n-k)$-pseudosphere graphing function `heisenbergGraphingFunTBar n k`
is Segre--Hachtroudi flat at every point. -/
theorem isSegreHachtroudiFlatAt_heisenbergGraphingFunTBar (n k : ℕ)
    (x₀ : (Fin n → ℂ) × (Fin (n + 1) → ℂ)) :
    IsSegreHachtroudiFlatAt n (heisenbergGraphingFunTBar n k) x₀ :=
  isSegreHachtroudiFlatAt_of_partialDerivZCn1_two_eq_zero
    (analyticAt_heisenbergGraphingFunTBar n k x₀)
    (isLeviNondegenerateCn1At_heisenbergGraphingFunTBar n k x₀)
    (partialDerivZCn1_two_heisenbergGraphingFunTBar n k)

/-- Unconditional agreement of local pseudosphericity and Segre--Hachtroudi flatness at every
point of the model Heisenberg $(k, n-k)$-pseudosphere ($k \le n$). -/
theorem isSomePseudoSphericalAt_heisenbergPseudosphere_iff_isSegreHachtroudiFlatAt {n k : ℕ}
    (hk : k ≤ n) {p : (Fin n → ℂ) × ℂ} (hp : p ∈ heisenbergPseudosphere n k) :
    IsSomePseudoSphericalAt n (heisenbergPseudosphere n k) p ↔
      IsSegreHachtroudiFlatAt n (heisenbergGraphingFunTBar n k) (conjTBar n p) :=
  ⟨fun _ ↦ isSegreHachtroudiFlatAt_heisenbergGraphingFunTBar n k (conjTBar n p),
    fun _ ↦ isSomePseudoSphericalAt_heisenbergPseudosphere hk hp⟩

end SegreHachtroudiCurvature

end

end PaperLib.Geometry.CRHypersurface
