module

public import PaperLib.Geometry.Manifold.ChartForm
public import PaperLib.Geometry.PseudoRiemannian.Curvature
public import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne
public import TauCeti.Geometry.Manifold.DifferentialForm.VectorField
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Existence

import TauCeti.Analysis.Normed.Module.Alternating.Uncurry.Fin
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Hom

/-!
# Metric Connections with Skew-Symmetric Torsion and Torsionful Killing–Yano Forms

Metric-compatible connections with skew torsion on `ContMDiffNondegenerateMetric`, covariant
derivatives of differential forms, and torsionful Killing–Yano forms: Hayden–Cartan existence and
uniqueness, `covariantDeriv` and `torsionExtDeriv` on `TauCeti.{RoughForm,SmoothForm}`,
symmetric-gradient equivalence, degree-one skew-torsion invariance, Killing-field duality, and a
Euclidean separation witness in `ℝ³`.
-/

public section
open Bundle CovariantDerivative FiberBundle Manifold Module VectorField
open scoped ContDiff Manifold Topology
noncomputable section

/-! ### Section 1: Nondegenerate contorsion and skew-torsion connections -/

namespace TauCeti.Manifold.ContMDiffNondegenerateMetric
section ContorsionAndConnection
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : ContMDiffNondegenerateMetric (I := I) (M := M))

private lemma upd3_0 {α : Type*} (a' a b c : α) :
    Function.update ![a, b, c] 0 a' = ![a', b, c] := by ext i; fin_cases i <;> rfl

private lemma upd3_1 {α : Type*} (b' a b c : α) :
    Function.update ![a, b, c] 1 b' = ![a, b', c] := by ext i; fin_cases i <;> rfl

private lemma upd3_2 {α : Type*} (c' a b c : α) :
    Function.update ![a, b, c] 2 c' = ![a, b, c'] := by ext i; fin_cases i <;> rfl

/-- The **contorsion one-form** `K(u, v) = (1/2)(τ(v, u) - g♯(g(u, τ(v, ·)) + g(v, τ(u, ·))))`. -/
def contorsionForm
    (τ : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x := by
  let _ := VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
  let B (u v : TangentSpace I x) : TangentSpace I x →ₗ[ℝ] ℝ :=
    ((g x u).comp (τ x v)).toLinearMap + ((g x v).comp (τ x u)).toLinearMap
  have hBa (u₁ u₂ v) : B (u₁ + u₂) v = B u₁ v + B u₂ v := by ext w; simp [B]; ring
  have hBs (c : ℝ) (u v) : B (c • u) v = c • B u v := by ext w; simp [B, smul_eq_mul]
  have hBc (u v) : B u v = B v u := add_comm _ _
  exact (LinearMap.mk₂ ℝ (fun u v ↦ (1 / 2 : ℝ) • (τ x v u - g.sharp x (B u v)))
    (fun u₁ u₂ v ↦ by rw [hBa, map_add, map_add]; simp [smul_sub, smul_add]; abel)
    (fun c u v ↦ by rw [map_smul, hBs, map_smul, ← smul_sub, smul_comm (1 / 2 : ℝ) c])
    (fun u v₁ v₂ ↦ by
      rw [hBc u, hBa, hBc v₁, hBc v₂, map_add, add_apply, map_add]
      simp [smul_sub, smul_add]; abel)
    (fun c u v ↦ by rw [hBc u, hBs, hBc v, map_smul, smul_apply, map_smul, ← smul_sub,
      smul_comm (1 / 2 : ℝ) c])).toContinuousBilinearMap

/-- Definitional unfolding of `ContMDiffNondegenerateMetric.contorsionForm`. -/
theorem contorsionForm_def
    (τ : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x) (x : M)
    (u v : TangentSpace I x) :
    g.contorsionForm τ x u v = (1 / 2 : ℝ) • (τ x v u - g.sharp x
      (((g x u).comp (τ x v)).toLinearMap + ((g x v).comp (τ x u)).toLinearMap)) := by
  rw [contorsionForm.eq_def]; rfl

/-- Pointwise evaluation of `ContMDiffNondegenerateMetric.contorsionForm`. -/
@[simp] theorem contorsionForm_apply
    (τ : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x) (x : M)
    (u v : TangentSpace I x) :
    g.contorsionForm τ x u v = (1 / 2 : ℝ) • (τ x v u - g.sharp x
      (((g x u).comp (τ x v)).toLinearMap + ((g x v).comp (τ x u)).toLinearMap)) :=
  g.contorsionForm_def τ x u v

/-- The contorsion form of the zero torsion tensor vanishes identically. -/
@[simp] theorem contorsionForm_zero : g.contorsionForm (0 : Π x : M,
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x) = 0 := by
  ext x u v; simp [contorsionForm_apply]

/-- **Cyclic metric identity for the nondegenerate contorsion form**. -/
theorem two_apply_contorsionForm
    {τ : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x} {x : M}
    (hτ : ∀ a b : TangentSpace I x, τ x a b = -τ x b a) (u v w : TangentSpace I x) :
    2 * g x (g.contorsionForm τ x u v) w =
      g x (τ x w v) u - g x (τ x u w) v + g x (τ x v u) w := by
  rw [contorsionForm_apply, map_smul, smul_apply, smul_eq_mul, map_sub, sub_apply,
    g.apply_sharp_apply, LinearMap.add_apply]
  simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply, hτ v w, hτ u w,
    map_neg, neg_apply]
  rw [g.apply_comm x u (τ x w v), g.apply_comm x v (τ x w u)]; ring

/-- When `τ x` is skew-symmetric, `g.contorsionForm τ x · v` is `g`-skew-adjoint. -/
theorem inner_contorsionForm_add_eq_zero
    {τ : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x} {x : M}
    (hτ : ∀ a b : TangentSpace I x, τ x a b = -τ x b a) (v u w : TangentSpace I x) :
    g x (g.contorsionForm τ x u v) w + g x u (g.contorsionForm τ x w v) = 0 := by
  have h1 := g.two_apply_contorsionForm hτ u v w; have h2 := g.two_apply_contorsionForm hτ w v u
  rw [g.apply_comm x u (g.contorsionForm τ x w v), hτ w v, hτ u w] at *
  rw [hτ u v] at h2; simp only [map_neg, neg_apply] at h1 h2; linarith

/-- The **metric connection with prescribed torsion** `τ` for `g`. -/
def connectionWithTorsion
    (τ : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x) :
    CovariantDerivative I E (TangentSpace I : M → Type _) :=
  g.leviCivitaConnection.addOneForm (g.contorsionForm τ)

/-- Definitional unfolding of `ContMDiffNondegenerateMetric.connectionWithTorsion`. -/
theorem connectionWithTorsion_def
    (τ : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x) :
    g.connectionWithTorsion τ = g.leviCivitaConnection.addOneForm (g.contorsionForm τ) :=
  connectionWithTorsion.eq_def g τ

/-- Pointwise evaluation of `ContMDiffNondegenerateMetric.connectionWithTorsion`. -/
@[simp] theorem connectionWithTorsion_apply
    (τ : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x)
    (Y : Π x : M, TangentSpace I x) (x : M) (v : TangentSpace I x) :
    g.connectionWithTorsion τ Y x v =
      g.leviCivitaConnection Y x v + g.contorsionForm τ x (Y x) v := by
  rw [connectionWithTorsion_def, CovariantDerivative.addOneForm_apply, add_apply]

/-- For zero torsion, `connectionWithTorsion` reduces to `g.leviCivitaConnection`. -/
@[simp] theorem connectionWithTorsion_zero : g.connectionWithTorsion (0 : Π x : M,
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x) = g.leviCivitaConnection := by
  ext Y x v; simp

/-- The `(1, 2)`-torsion tensor `τᵀ` of a `3`-form `T`: `g(τᵀ(u, v), w) = T(u, v, w)`. -/
def skewTorsionOfThreeForm (T : TauCeti.RoughForm I M ℝ 3) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x := by
  let _ := VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
  let hmk (u v : TangentSpace I x) : TangentSpace I x →ₗ[ℝ] ℝ :=
    { toFun := fun w ↦ T x ![u, v, w]
      map_add' := fun w₁ w₂ ↦ by simpa [upd3_2] using (T x).map_update_add ![u, v, w₁] 2 w₁ w₂
      map_smul' := fun c w ↦ by simpa [upd3_2] using (T x).map_update_smul ![u, v, w] 2 c w }
  exact (LinearMap.mk₂ ℝ (fun u v ↦ g.sharp x (hmk u v))
    (fun u₁ u₂ v ↦ ((g.eq_sharp_iff x _ _).2 fun w ↦ by simpa [hmk, upd3_0,
      g.apply_sharp_apply] using ((T x).map_update_add ![u₁, v, w] 0 u₁ u₂).symm).symm)
    (fun c u v ↦ ((g.eq_sharp_iff x _ _).2 fun w ↦ by simpa [hmk, upd3_0,
      g.apply_sharp_apply] using ((T x).map_update_smul ![u, v, w] 0 c u).symm).symm)
    (fun u v₁ v₂ ↦ ((g.eq_sharp_iff x _ _).2 fun w ↦ by simpa [hmk, upd3_1,
      g.apply_sharp_apply] using ((T x).map_update_add ![u, v₁, w] 1 v₁ v₂).symm).symm)
    (fun c u v ↦ ((g.eq_sharp_iff x _ _).2 fun w ↦ by simpa [hmk, upd3_1,
      g.apply_sharp_apply] using ((T x).map_update_smul ![u, v, w] 1 c v).symm).symm)
    ).toContinuousBilinearMap

/-- Metric evaluation of `skewTorsionOfThreeForm`. -/
@[simp] theorem skewTorsionOfThreeForm_apply (T : TauCeti.RoughForm I M ℝ 3) (x : M)
    (u v w : TangentSpace I x) : g x (g.skewTorsionOfThreeForm T x u v) w = T x ![u, v, w] := by
  change g x (g.sharp x _) w = T x ![u, v, w]; exact g.apply_sharp_apply x _ w

/-- The torsion tensor induced by the zero `3`-form vanishes identically. -/
@[simp] theorem skewTorsionOfThreeForm_zero :
    g.skewTorsionOfThreeForm (0 : TauCeti.RoughForm I M ℝ 3) = 0 := by
  ext x u v; exact (g.nondegenerate x).1 _ fun w ↦ by simp

/-- `skewTorsionOfThreeForm` is additive in the `3`-form. -/
@[simp] theorem skewTorsionOfThreeForm_add (T₁ T₂ : TauCeti.RoughForm I M ℝ 3) :
    g.skewTorsionOfThreeForm (T₁ + T₂) =
      g.skewTorsionOfThreeForm T₁ + g.skewTorsionOfThreeForm T₂ := by
  ext x u v; exact sub_eq_zero.mp ((g.nondegenerate x).1 _ fun w ↦ by simp [map_sub, map_add])

/-- `skewTorsionOfThreeForm` respects real scalar multiplication. -/
@[simp] theorem skewTorsionOfThreeForm_smul (c : ℝ) (T : TauCeti.RoughForm I M ℝ 3) :
    g.skewTorsionOfThreeForm (c • T) = c • g.skewTorsionOfThreeForm T := by
  ext x u v; exact sub_eq_zero.mp ((g.nondegenerate x).1 _ fun w ↦ by simp [map_sub, map_smul])

/-- `skewTorsionOfThreeForm` respects negation. -/
@[simp] theorem skewTorsionOfThreeForm_neg (T : TauCeti.RoughForm I M ℝ 3) :
    g.skewTorsionOfThreeForm (-T) = -g.skewTorsionOfThreeForm T := by
  ext x u v; exact eq_neg_of_add_eq_zero_left ((g.nondegenerate x).1 _ fun w ↦ by simp [map_add])

/-- `skewTorsionOfThreeForm` respects subtraction. -/
@[simp] theorem skewTorsionOfThreeForm_sub (T₁ T₂ : TauCeti.RoughForm I M ℝ 3) :
    g.skewTorsionOfThreeForm (T₁ - T₂) =
      g.skewTorsionOfThreeForm T₁ - g.skewTorsionOfThreeForm T₂ := by
  rw [sub_eq_add_neg, skewTorsionOfThreeForm_add, skewTorsionOfThreeForm_neg, ← sub_eq_add_neg]

/-- `g.skewTorsionOfThreeForm T x` is skew-symmetric in its two tangent arguments. -/
theorem skewTorsionOfThreeForm_antisymm (T : TauCeti.RoughForm I M ℝ 3) (x : M)
    (u v : TangentSpace I x) :
    g.skewTorsionOfThreeForm T x u v = -g.skewTorsionOfThreeForm T x v u := by
  refine eq_neg_of_add_eq_zero_left ((g.nondegenerate x).1 _ fun w ↦ ?_); change g x (_ + _) w = 0
  rw [map_add, add_apply, skewTorsionOfThreeForm_apply, skewTorsionOfThreeForm_apply,
    show ![v, u, w] = ![u, v, w] ∘ Equiv.swap (0 : Fin 3) 1 from by ext i; fin_cases i <;> rfl]
  exact (T x).toAlternatingMap.map_add_swap ![u, v, w] (by decide : (0 : Fin 3) ≠ 1)

/-- For any skew-symmetric `τ`, `g.connectionWithTorsion τ` is metric compatible with `g`. -/
theorem isMetricCompatible_connectionWithTorsion
    {τ : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x}
    (hτ : ∀ (x : M) (u v : TangentSpace I x), τ x u v = -τ x v u) :
    g.IsMetricCompatible (g.connectionWithTorsion τ) := by
  rw [isMetricCompatible_iff]; intro x X Y Z _ hY hZ
  have hLC :=
    g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible.mvfderiv_eq hY hZ (X x)
  have hskew := g.inner_contorsionForm_add_eq_zero (hτ x) (X x) (Y x) (Z x)
  simp only [connectionWithTorsion_apply, map_add, add_apply]; linarith

/-- For skew-symmetric `τ`, `(g.connectionWithTorsion τ).torsion = τ`. -/
theorem torsion_connectionWithTorsion
    {τ : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x}
    (hτ : ∀ (x : M) (u v : TangentSpace I x), τ x u v = -τ x v u) :
    (g.connectionWithTorsion τ).torsion = τ := by
  ext x u v
  have hLC : g.leviCivitaConnection.torsion x u v = 0 := by
    rw [g.isLeviCivitaConnection_leviCivitaConnection.torsion]; simp
  rw [torsion_apply_eq_extend] at hLC ⊢
  simp only [FiberBundle.extend_apply_self, connectionWithTorsion_apply] at hLC ⊢
  rw [show ∀ a b c d m : TangentSpace I x, (a + b) - (c + d) - m = (a - c - m) + (b - d) from
    fun _ _ _ _ _ ↦ by abel, hLC, zero_add, contorsionForm_apply, contorsionForm_apply,
    add_comm ((g x v).comp (τ x u)).toLinearMap ((g x u).comp (τ x v)).toLinearMap, ← smul_sub,
    sub_sub_sub_cancel_right, hτ x v u, sub_neg_eq_add, ← two_smul ℝ, smul_smul]; norm_num

/-- **3-form contorsion pairing formula**: `2 g(K^{g, τᵀ}(u, v), w) = -T(u, v, w)`. -/
theorem two_apply_connectionWithTorsion_threeForm
    (T : TauCeti.RoughForm I M ℝ 3) {x : M} (u v w : TangentSpace I x) :
    2 * g x (g.contorsionForm (g.skewTorsionOfThreeForm T) x u v) w = -T x ![u, v, w] := by
  rw [g.two_apply_contorsionForm (g.skewTorsionOfThreeForm_antisymm T x) u v w,
    skewTorsionOfThreeForm_apply, skewTorsionOfThreeForm_apply, skewTorsionOfThreeForm_apply]
  have hsw (a b : Fin 3) (hab : a ≠ b) (q : Fin 3 → TangentSpace I x)
      (hq : q = ![u, v, w] ∘ Equiv.swap a b) : T x q = -T x ![u, v, w] :=
    hq ▸ (T x).toAlternatingMap.map_swap ![u, v, w] hab
  rw [hsw 0 2 (by decide) ![w, v, u] (by ext i; fin_cases i <;> rfl),
    hsw 1 2 (by decide) ![u, w, v] (by ext i; fin_cases i <;> rfl),
    hsw 0 1 (by decide) ![v, u, w] (by ext i; fin_cases i <;> rfl)]; ring

/-- For a `3`-form `T`, `g.contorsionForm (g.skewTorsionOfThreeForm T)` is
`-(1/2) • g.skewTorsionOfThreeForm T`. -/
theorem contorsionForm_skewTorsionOfThreeForm_eq
    (T : TauCeti.RoughForm I M ℝ 3) (x : M) (u v : TangentSpace I x) :
    g.contorsionForm (g.skewTorsionOfThreeForm T) x u v =
      -(1 / 2 : ℝ) • g.skewTorsionOfThreeForm T x u v := by
  refine sub_eq_zero.mp ((g.nondegenerate x).1 _ fun w ↦ ?_)
  have h2 := g.two_apply_connectionWithTorsion_threeForm T u v w
  have hs := g.skewTorsionOfThreeForm_apply T x u v w; change g x (_ - -(1 / 2 : ℝ) • _) w = 0
  rw [map_sub, sub_apply, map_smul, smul_apply, smul_eq_mul, hs]; linarith

/-- The contorsion form induced by a `3`-form is skew-symmetric in its tangent arguments. -/
theorem contorsionForm_skewTorsionOfThreeForm_antisymm
    (T : TauCeti.RoughForm I M ℝ 3) (x : M) (u v : TangentSpace I x) :
    g.contorsionForm (g.skewTorsionOfThreeForm T) x u v =
      -g.contorsionForm (g.skewTorsionOfThreeForm T) x v u := by
  rw [g.contorsionForm_skewTorsionOfThreeForm_eq, g.contorsionForm_skewTorsionOfThreeForm_eq,
    g.skewTorsionOfThreeForm_antisymm T x u v]; simp only [smul_neg, neg_smul, neg_neg]

/-- The contorsion form induced by a `3`-form vanishes on repeated tangent arguments. -/
theorem contorsionForm_skewTorsionOfThreeForm_self
    (T : TauCeti.RoughForm I M ℝ 3) (x : M) (u : TangentSpace I x) :
    g.contorsionForm (g.skewTorsionOfThreeForm T) x u u = 0 := by
  have h := add_eq_zero_iff_eq_neg.mpr (g.contorsionForm_skewTorsionOfThreeForm_antisymm T x u u)
  rw [← two_smul ℝ] at h; exact (smul_eq_zero.mp h).resolve_left two_ne_zero

/-- **Full-connection 3-form Koszul identity**:
`2 g(∇^{g,τᵀ}_Y X, Z) = 2 g(∇^{LC}_Y X, Z) - T(X, Y, Z)`. -/
theorem two_apply_connectionWithTorsion_threeForm_eq
    (T : TauCeti.RoughForm I M ℝ 3) {x : M} (Y : Π y : M, TangentSpace I y)
    (u w : TangentSpace I x) :
    2 * g x (g.connectionWithTorsion (g.skewTorsionOfThreeForm T) Y x u) w =
      2 * g x (g.leviCivitaConnection Y x u) w - T x ![Y x, u, w] := by
  rw [connectionWithTorsion_apply, map_add, add_apply, mul_add,
    g.two_apply_connectionWithTorsion_threeForm T (Y x) u w]; ring

/-- The connection induced by a `3`-form `T` is compatible with `g`. -/
theorem isMetricCompatible_connectionWithTorsion_threeForm (T : TauCeti.RoughForm I M ℝ 3) :
    g.IsMetricCompatible (g.connectionWithTorsion (g.skewTorsionOfThreeForm T)) :=
  g.isMetricCompatible_connectionWithTorsion (g.skewTorsionOfThreeForm_antisymm T)

/-- The torsion of the connection induced by a `3`-form `T` is `τᵀ`. -/
theorem torsion_connectionWithTorsion_threeForm (T : TauCeti.RoughForm I M ℝ 3) :
    (g.connectionWithTorsion (g.skewTorsionOfThreeForm T)).torsion =
      g.skewTorsionOfThreeForm T :=
  g.torsion_connectionWithTorsion (g.skewTorsionOfThreeForm_antisymm T)

/-- **Uniqueness of nondegenerate metric connections with prescribed torsion**. -/
theorem eq_connectionWithTorsion_of_isMetricCompatible
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    {τ : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x}
    (hcov : g.IsMetricCompatible cov)
    (htors : ∀ (x : M) (u v : TangentSpace I x), cov.torsion x u v = τ x u v)
    {Y : Π x : M, TangentSpace I x} {x : M} (hY : MDiffAt (T% Y) x) (v : TangentSpace I x) :
    cov Y x v = g.connectionWithTorsion τ Y x v := by
  have hτ : ∀ (x : M) (u v : TangentSpace I x), τ x u v = -τ x v u := fun x u v ↦ by
    rw [← htors x u v, ← htors x v u]; exact cov.torsion_antisymm u v
  let K := g.connectionWithTorsion τ; let D := cov.difference K
  have h0 : D = 0 := by
    ext y y₀ x₀; change D y y₀ x₀ = 0
    have hskew (w u v : TangentSpace I y) : g y (D y u w) v + g y u (D y v w) = 0 := by
      have hu := mdifferentiableAt_extend I E u; have hv := mdifferentiableAt_extend I E v
      have h1 := hcov.mvfderiv_eq hu hv w
      have h2 := (g.isMetricCompatible_connectionWithTorsion hτ).mvfderiv_eq hu hv w
      simp only [FiberBundle.extend_apply_self, D, cov.difference_apply_eq_extend, sub_apply,
        map_sub] at h1 h2 ⊢; linarith
    have hsymm (u v : TangentSpace I y) : D y v u = D y u v := by
      have h1 := htors y u v; have h2 := congrArg (· y u v) (g.torsion_connectionWithTorsion hτ)
      simp only [torsion_apply_eq_extend, FiberBundle.extend_apply_self] at h1 h2
      rw [← sub_eq_zero]; simp only [D, cov.difference_apply_eq_extend, sub_apply]
      rw [show ∀ a b c d m : TangentSpace I y, (a - b) - (c - d) = (a - c - m) - (b - d - m) from
        fun _ _ _ _ _ ↦ by abel, h1, h2, sub_self]
    refine (g.nondegenerate y).1 (D y y₀ x₀) fun z ↦ ?_; change g y (D y y₀ x₀) z = 0
    have hs₁ := hskew x₀ y₀ z; have hs₂ := hskew z x₀ y₀; have hs₃ := hskew y₀ z x₀
    rw [hsymm x₀ z, g.apply_comm y y₀ (D y x₀ z)] at hs₁
    rw [g.apply_comm y x₀ (D y y₀ z), hsymm z y₀] at hs₂
    rw [g.apply_comm y z (D y x₀ y₀), hsymm y₀ x₀] at hs₃; linarith
  simpa only [D, cov.difference_apply K hY, sub_apply, Pi.zero_apply, zero_apply, sub_eq_zero]
    using congrArg (· x (Y x) v) h0
end ContorsionAndConnection
end TauCeti.Manifold.ContMDiffNondegenerateMetric

/-! ### Section 2: Totally antisymmetric torsion predicate -/

namespace CovariantDerivative
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A connection `cov` has **totally antisymmetric torsion** with respect to `g` if
`g_x(T(u, v), w) + g_x(v, T(u, w)) = 0`. -/
def IsSkewTorsion (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) : Prop :=
  ∀ (x : M) (u v w : TangentSpace I x), g x (cov.torsion x u v) w + g x v (cov.torsion x u w) = 0

/-- Definitional characterization of `CovariantDerivative.IsSkewTorsion`. -/
theorem isSkewTorsion_def (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) :
    cov.IsSkewTorsion g ↔ ∀ (x : M) (u v w : TangentSpace I x),
      g x (cov.torsion x u v) w + g x v (cov.torsion x u w) = 0 := Iff.rfl

/-- Equivalence unfolding `CovariantDerivative.IsSkewTorsion`. -/
@[simp, grind =] theorem isSkewTorsion_iff
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) :
    cov.IsSkewTorsion g ↔ ∀ (x : M) (u v w : TangentSpace I x),
      g x (cov.torsion x u v) w + g x v (cov.torsion x u w) = 0 := Iff.rfl

/-- Any connection `g.connectionWithTorsion (g.skewTorsionOfThreeForm T)` has skew torsion. -/
theorem isSkewTorsion_connectionWithTorsion_threeForm
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M))
    (T : TauCeti.RoughForm I M ℝ 3) :
    (g.connectionWithTorsion (g.skewTorsionOfThreeForm T)).IsSkewTorsion g := by
  intro x u v w
  rw [g.torsion_connectionWithTorsion_threeForm T, g.skewTorsionOfThreeForm_apply, g.apply_comm,
    g.skewTorsionOfThreeForm_apply, show ![u, w, v] = ![u, v, w] ∘ Equiv.swap (1 : Fin 3) 2 from
      by ext i; fin_cases i <;> rfl]
  simpa using (T x).toAlternatingMap.map_add_swap ![u, v, w] (by decide : (1 : Fin 3) ≠ 2)
end CovariantDerivative

/-! ### Section 3: Covariant derivatives of forms and torsionful Killing–Yano forms -/

namespace TauCeti.RoughForm
section CovariantDeriv
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

private lemma fun_update_eval {ι : Type*} [DecidableEq ι] {Y : ι → Π y : M, TangentSpace I y}
    (i : ι) (Z : Π y : M, TangentSpace I y) (y : M) :
    (fun j ↦ Function.update Y i Z j y) = Function.update (fun j ↦ Y j y) i (Z y) := by
  ext j; by_cases hji : j = i <;> simp [hji]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}
private lemma sum_φ_update_add {x : M} (φ : RoughForm I M F k)
    (v a b : Fin k → TangentSpace I x) :
    (∑ i : Fin k, φ x (Function.update v i (a i + b i))) =
      (∑ i : Fin k, φ x (Function.update v i (a i))) +
        ∑ i : Fin k, φ x (Function.update v i (b i)) := by
  rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ (φ x).map_update_add _ i _ _

private lemma sum_φ_update_smul {x : M} (φ : RoughForm I M F k) (c : ℝ)
    (v a : Fin k → TangentSpace I x) :
    (∑ i : Fin k, φ x (Function.update v i (c • a i))) =
      c • ∑ i : Fin k, φ x (Function.update v i (a i)) := by
  rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ ↦ (φ x).map_update_smul _ i c _
variable [IsManifold I 2 M]
private abbrev FormEvalDiffAt (φ : RoughForm I M F k) (x : M) : Prop :=
  ∀ Y : Fin k → Π y : M, TangentSpace I y,
    (∀ j, MDiffAt (T% (Y j)) x) → MDifferentiableAt I 𝓘(ℝ, F) (fun y ↦ φ y (fun j ↦ Y j y)) x

private lemma mdiff_update {x : M} {Y : Fin k → Π y : M, TangentSpace I y}
    (hY : ∀ j, MDiffAt (T% (Y j)) x) {i : Fin k} {Z : Π y : M, TangentSpace I y}
    (hZ : MDiffAt (T% Z) x) (j : Fin k) :
    MDiffAt (T% (Function.update Y i Z j)) x := by by_cases h : j = i <;> simp [h, hZ, hY]

/-- Evaluating a differentiable bundle form on differentiable vector fields is differentiable. -/
theorem mdifferentiableAt_apply_vectorField {φ : RoughForm I M F k} {x : M}
    (hφ : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F) y (φ y)) x)
    {Y : Fin k → Π y : M, TangentSpace I y} (hY : ∀ j, MDiffAt (T% (Y j)) x) :
    MDifferentiableAt I 𝓘(ℝ, F) (fun y ↦ φ y (fun j ↦ Y j y)) x := by
  simpa using ((mdifferentiableAt_totalSpace _ _).1
    (hφ.continuousAlternatingMap_bundle_apply (b := id) hY)).2

section CovAux
variable (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) (φ : RoughForm I M F k)
private def covDerivFormAux (x : M) (X : TangentSpace I x)
    (Y : Fin k → Π y : M, TangentSpace I y) : F :=
  mvfderiv I (fun y ↦ φ y (fun i ↦ Y i y)) x X -
    ∑ i : Fin k, φ x (Function.update (fun j ↦ Y j x) i (cov (Y i) x X))

private lemma covDerivFormAux_tensorialAt_slot {x : M} (hφ : FormEvalDiffAt φ x)
    (X : TangentSpace I x) (Y : Fin k → Π y : M, TangentSpace I y)
    (hY : ∀ j, MDiffAt (T% (Y j)) x) (i : Fin k) :
    TensorialAt I E (fun Z : Π y : M, TangentSpace I y ↦
      covDerivFormAux cov φ x X (Function.update Y i Z)) x where
  smul {f Z} hf hZ := by
    classical
    dsimp [covDerivFormAux]
    let Y' := Function.update Y i Z; let Y'' := Function.update Y i (f • Z)
    have hup'' (y) : (fun j ↦ Y'' j y) = Function.update (fun j ↦ Y' j y) i (f y • Z y) := by
      simp [Y'', Y', fun_update_eval]
    have hup' (y) : Function.update (fun j ↦ Y' j y) i (Z y) = fun j ↦ Y' j y := by
      simp [Y', fun_update_eval]
    have hmv := congrArg (· X) (mvfderiv_smul hf (hφ Y' (mdiff_update hY hZ)))
    rw [show (f • fun y ↦ φ y (fun j ↦ Y' j y)) = fun y ↦ φ y (fun j ↦ Y'' j y) from
        funext fun y ↦ by rw [hup'', (φ y).map_update_smul, hup']; rfl,
      add_apply, smul_apply, ContinuousLinearMap.smulRight_apply] at hmv
    have hsum : (∑ j : Fin k, φ x (Function.update (fun m ↦ Y'' m x) j (cov (Y'' j) x X))) =
        f x • (∑ j : Fin k, φ x (Function.update (fun m ↦ Y' m x) j (cov (Y' j) x X))) +
          d% f x X • φ x (fun m ↦ Y' m x) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
        show Y'' i = f • Z from Function.update_self _ _ _,
        show Y' i = Z from Function.update_self _ _ _,
        cov.isCovariantDerivativeOnUniv.leibniz hZ hf, add_apply, smul_apply,
        ContinuousLinearMap.smulRight_apply, hup'' x, Function.update_idem,
        (φ x).map_update_add, (φ x).map_update_smul, (φ x).map_update_smul, hup' x, smul_add,
        Finset.smul_sum, add_right_comm (f x • _)]
      refine congrArg (· + _) (congrArg (_ + ·) (Finset.sum_congr rfl fun j hj ↦ ?_))
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      rw [show Y'' j = Y' j by simp [Y'', Y', hji], Function.update_comm hji.symm,
        (φ x).map_update_smul, ← Function.update_comm hji.symm, hup' x]
    rw [hmv, hsum, smul_sub]; abel
  add {Z₁ Z₂} hZ₁ hZ₂ := by
    classical
    dsimp [covDerivFormAux]
    let Y₁ := Function.update Y i Z₁; let Y₂ := Function.update Y i Z₂
    let Y₁₂ := Function.update Y i (Z₁ + Z₂)
    have hmv := congrArg (· X)
      (mvfderiv_fun_add (hφ Y₁ (mdiff_update hY hZ₁)) (hφ Y₂ (mdiff_update hY hZ₂)))
    rw [show (fun y ↦ φ y (fun j ↦ Y₁ j y) + φ y (fun j ↦ Y₂ j y)) = fun y ↦ φ y (fun j ↦
        Y₁₂ j y) from funext fun y ↦ by simp [Y₁₂, Y₁, Y₂, fun_update_eval], add_apply] at hmv
    have hsum : (∑ j : Fin k, φ x (Function.update (fun m ↦ Y₁₂ m x) j (cov (Y₁₂ j) x X))) =
        (∑ j : Fin k, φ x (Function.update (fun m ↦ Y₁ m x) j (cov (Y₁ j) x X))) +
          ∑ j : Fin k, φ x (Function.update (fun m ↦ Y₂ m x) j (cov (Y₂ j) x X)) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp_rw [Y₁₂, Y₁, Y₂, fun_update_eval]; by_cases hji : j = i
      · subst hji; simp [cov.isCovariantDerivativeOnUniv.add hZ₁ hZ₂]
      · simp [hji, Function.update_comm (Ne.symm hji)]
    rw [hmv, hsum]; abel

private lemma covDerivFormAux_eq_zero_of_eq {x : M} (X : TangentSpace I x)
    (v : Fin k → TangentSpace I x) {i j : Fin k} (hv : v i = v j) (hij : i ≠ j) :
    covDerivFormAux cov φ x X (fun m ↦ extend E (v m)) = 0 := by
  classical
  let Y : Fin k → Π y : M, TangentSpace I y := fun m ↦ extend E (v m)
  dsimp [covDerivFormAux]
  rw [show (fun y ↦ φ y (fun m ↦ Y m y)) = fun _ ↦ (0 : F) from funext fun y ↦
      (φ y).map_eq_zero_of_eq _ (by simp [Y, hv]) hij, mvfderiv_const, zero_apply, zero_sub,
    neg_eq_zero, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase (Finset.univ.erase i) _
      (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
    Finset.sum_eq_zero fun m hm ↦ (φ x).map_eq_zero_of_eq _ (by
      simp [Function.update_of_ne (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1.symm,
        Function.update_of_ne (Finset.mem_erase.mp hm).1.symm, hv]) hij, add_zero,
    show Function.update (fun l ↦ Y l x) j (cov (Y j) x X) =
        Function.update (fun l ↦ Y l x) i (cov (Y i) x X) ∘ Equiv.swap i j from by
      ext m; by_cases hmi : m = i
      · subst hmi; simp [hij, hij.symm, Y, hv]
      · by_cases hmj : m = j
        · subst hmj; simp [Equiv.swap_apply_right, Y, hv]
        · simp [Equiv.swap_apply_of_ne_of_ne hmi hmj, hmi, hmj]]
  exact (φ x).toAlternatingMap.map_add_swap _ hij
variable [FiniteDimensional ℝ E]
private lemma covDerivFormAux_pointwise {x : M} (hφ : FormEvalDiffAt φ x) (X : TangentSpace I x)
    {Y Y' : Fin k → Π y : M, TangentSpace I y} (hY : ∀ j, MDiffAt (T% (Y j)) x)
    (hY' : ∀ j, MDiffAt (T% (Y' j)) x) (hYY' : ∀ j, Y j x = Y' j x) :
    covDerivFormAux cov φ x X Y = covDerivFormAux cov φ x X Y' := by
  let mix : ℕ → Fin k → Π y : M, TangentSpace I y := fun n j ↦ if (j : ℕ) < n then Y' j else Y j
  have hstep : ∀ n : ℕ, covDerivFormAux cov φ x X (mix n) = covDerivFormAux cov φ x X Y := by
    intro n; induction n with
    | zero => exact congrArg _ (funext fun j ↦ by simp [mix])
    | succ n ih =>
      by_cases hn : n < k
      · let i : Fin k := ⟨n, hn⟩
        have h1 : mix (n + 1) = Function.update (mix n) i (Y' i) := by
          ext j y; by_cases hji : j = i
          · subst hji; simp [mix, i]
          · by_cases hlt : (j : ℕ) < n
            · simp [mix, hji, hlt, Nat.lt_succ_of_lt hlt]
            · simp [mix, hji, hlt, show ¬ (j : ℕ) < n + 1 from fun h ↦
                hlt (lt_of_le_of_ne (Nat.lt_succ_iff.mp h) fun he ↦ hji (Fin.ext he))]
        have h0 : mix n = Function.update (mix n) i (Y i) := by
          ext j y; by_cases hji : j = i <;> simp [mix, i, hji]
        rw [h1, (covDerivFormAux_tensorialAt_slot cov φ hφ X (mix n) (fun j ↦ by
          dsimp [mix]; split_ifs <;> [exact hY' j; exact hY j]) i).pointwise
            (hY' i) (hY i) (hYY' i).symm, ← h0, ih]
      · rw [show mix (n + 1) = mix n from funext fun j ↦ funext fun _ ↦ by
          have hlt := lt_of_lt_of_le j.isLt (not_lt.mp hn)
          simp [mix, hlt, Nat.lt_succ_of_lt hlt], ih]
  rw [show Y' = mix k from funext fun j ↦ by simp [mix, j.isLt], hstep k]

private lemma covDerivFormAux_extend_update {x : M} (hφ : FormEvalDiffAt φ x)
    (X : TangentSpace I x) (v : Fin k → TangentSpace I x) (i : Fin k)
    (Z : Π y : M, TangentSpace I y) (hZ : MDiffAt (T% Z) x) :
    covDerivFormAux cov φ x X (fun j ↦ extend E (Function.update v i (Z x) j)) =
      covDerivFormAux cov φ x X (Function.update (fun j ↦ extend E (v j)) i Z) :=
  covDerivFormAux_pointwise cov φ hφ X (fun _ ↦ mdifferentiableAt_extend I E _)
    (mdiff_update (fun _ ↦ mdifferentiableAt_extend I E _) hZ)
    fun j ↦ by by_cases hji : j = i <;> simp [hji]

private lemma covDerivFormAux_update_add {x : M} (hφ : FormEvalDiffAt φ x)
    (X : TangentSpace I x) (v : Fin k → TangentSpace I x) (i : Fin k)
    (u₁ u₂ : TangentSpace I x) :
    covDerivFormAux cov φ x X (fun j ↦ extend E (Function.update v i (u₁ + u₂) j)) =
      covDerivFormAux cov φ x X (fun j ↦ extend E (Function.update v i u₁ j)) +
        covDerivFormAux cov φ x X (fun j ↦ extend E (Function.update v i u₂ j)) := by
  have hu₁ := mdifferentiableAt_extend I E u₁; have hu₂ := mdifferentiableAt_extend I E u₂
  have h1 := covDerivFormAux_extend_update cov φ hφ X v i (extend E u₁ + extend E u₂)
    (by simpa using mdifferentiableAt_add_section hu₁ hu₂)
  have h2 (u) := covDerivFormAux_extend_update cov φ hφ X v i (extend E u)
    (mdifferentiableAt_extend I E u)
  simp only [Pi.add_apply, extend_apply_self] at h1 h2
  rw [h1, (covDerivFormAux_tensorialAt_slot cov φ hφ X (fun j ↦ extend E (v j))
    (fun _ ↦ mdifferentiableAt_extend I E _) i).add hu₁ hu₂, ← h2 u₁, ← h2 u₂]

private lemma covDerivFormAux_update_smul {x : M} (hφ : FormEvalDiffAt φ x)
    (X : TangentSpace I x) (v : Fin k → TangentSpace I x) (i : Fin k)
    (c : ℝ) (u : TangentSpace I x) :
    covDerivFormAux cov φ x X (fun j ↦ extend E (Function.update v i (c • u) j)) =
      c • covDerivFormAux cov φ x X (fun j ↦ extend E (Function.update v i u j)) := by
  let cf : M → ℝ := fun _ ↦ c; have hu := mdifferentiableAt_extend I E u
  have h1 := covDerivFormAux_extend_update cov φ hφ X v i (cf • extend E u)
    (by simpa [cf] using mdifferentiableAt_const.smul_section hu)
  rw [show (cf • extend E u) x = c • u from by simp [cf]] at h1
  have h2 := covDerivFormAux_extend_update cov φ hφ X v i (extend E u) hu
  simp only [extend_apply_self] at h2
  rw [h1, (covDerivFormAux_tensorialAt_slot cov φ hφ X (fun j ↦ extend E (v j))
    (fun _ ↦ mdifferentiableAt_extend I E _) i).smul (mdifferentiableAt_const (c := c)) hu, ← h2]

private def covDerivLMOfDiff {x : M} (hφ : FormEvalDiffAt φ x) :
    TangentSpace I x →L[ℝ] (TangentSpace I x [⋀^Fin k]→L[ℝ] F) := by
  let e := VectorBundle.continuousLinearEquivAt ℝ E (TangentSpace I) x
  let _ := VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
  let _ := FiberBundle.t2Space E (TangentSpace I) x
  let _ := e.toContinuousAddEquiv.isTopologicalAddGroup; let _ := e.continuousSMul
  let alt (X : TangentSpace I x) : TangentSpace I x [⋀^Fin k]→L[ℝ] F :=
    AlternatingMap.toContinuousAlternatingMap
      { toFun := fun v ↦ covDerivFormAux cov φ x X (fun j ↦ extend E (v j))
        map_update_add' := fun v i _ _ ↦ by convert covDerivFormAux_update_add cov φ hφ X v i _ _
        map_update_smul' := fun v i _ _ ↦ by
          convert covDerivFormAux_update_smul cov φ hφ X v i _ _
        map_eq_zero_of_eq' := fun v i j hv hij ↦ covDerivFormAux_eq_zero_of_eq cov φ X v hv hij }
  have halt (X) (v) : alt X v = covDerivFormAux cov φ x X (fun j ↦ extend E (v j)) := by
    dsimp [alt]; rw [AlternatingMap.coe_toContinuousAlternatingMap]; rfl
  exact LinearMap.toContinuousLinearMap
    { toFun := alt
      map_add' := fun X₁ X₂ ↦ by
        ext v; simp only [halt, covDerivFormAux, map_add, ContinuousAlternatingMap.add_apply]
        rw [sum_φ_update_add φ (fun j ↦ extend E (v j) x) (fun i ↦ cov (extend E (v i)) x X₁)
          (fun i ↦ cov (extend E (v i)) x X₂)]; abel
      map_smul' := fun c X ↦ by
        ext v; simp only [halt, covDerivFormAux, map_smul, ContinuousAlternatingMap.smul_apply,
          RingHom.id_apply]
        rw [sum_φ_update_smul φ c (fun j ↦ extend E (v j) x) (fun i ↦ cov (extend E (v i)) x X),
          smul_sub] }
end CovAux

variable [FiniteDimensional ℝ E]

/-- The **covariant derivative of a rough `k`-form** `φ` at `x` along `cov`. -/
def covariantDerivLM (φ : RoughForm I M F k)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) (x : M) :
    TangentSpace I x →L[ℝ] (TangentSpace I x [⋀^Fin k]→L[ℝ] F) := by
  classical
  exact if hφ : ∀ (Y : Fin k → Π y : M, TangentSpace I y), (∀ j, MDiffAt (T% (Y j)) x) →
      MDifferentiableAt I 𝓘(ℝ, F) (fun y ↦ φ y (fun j ↦ Y j y)) x then
    covDerivLMOfDiff cov φ hφ else 0

/-- The **covariant derivative** `(∇_X φ)_x` of a rough `k`-form `φ` along `X : T_x M`. -/
def covariantDeriv (φ : RoughForm I M F k)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) (x : M)
    (X : TangentSpace I x) : TangentSpace I x [⋀^Fin k]→L[ℝ] F := φ.covariantDerivLM cov x X

/-- Definitional unfolding of `TauCeti.RoughForm.covariantDeriv`. -/
theorem covariantDeriv_def (φ : RoughForm I M F k)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) (x : M) (X : TangentSpace I x) :
    φ.covariantDeriv cov x X = φ.covariantDerivLM cov x X := covariantDeriv.eq_def φ cov x X

/-- Evaluating `covariantDerivLM` at a tangent vector yields `covariantDeriv`. -/
@[simp] theorem covariantDerivLM_apply (φ : RoughForm I M F k)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) (x : M) (X : TangentSpace I x) :
    φ.covariantDerivLM cov x X = φ.covariantDeriv cov x X := (covariantDeriv_def φ cov x X).symm

/-- When `φ` fails evaluation differentiability at `x`, `covariantDerivLM` vanishes at `x`. -/
theorem covariantDerivLM_eq_zero_of_not (φ : RoughForm I M F k)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) {x : M}
    (hφ : ¬ ∀ (Y : Fin k → Π y : M, TangentSpace I y), (∀ j, MDiffAt (T% (Y j)) x) →
      MDifferentiableAt I 𝓘(ℝ, F) (fun y ↦ φ y (fun j ↦ Y j y)) x) :
    φ.covariantDerivLM cov x = 0 := by
  classical
  rw [covariantDerivLM.eq_def]; exact dite_eq_right_iff.mpr fun h ↦ absurd h hφ

/-- When `φ` fails evaluation differentiability at `x`, `covariantDeriv` vanishes at `x`. -/
theorem covariantDeriv_eq_zero_of_not (φ : RoughForm I M F k)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) {x : M}
    (hφ : ¬ ∀ (Y : Fin k → Π y : M, TangentSpace I y), (∀ j, MDiffAt (T% (Y j)) x) →
      MDifferentiableAt I 𝓘(ℝ, F) (fun y ↦ φ y (fun j ↦ Y j y)) x)
    (X : TangentSpace I x) : φ.covariantDeriv cov x X = 0 := by
  rw [covariantDeriv_def, covariantDerivLM_eq_zero_of_not φ cov hφ, zero_apply]

/-- Evaluation of `φ.covariantDeriv cov x X` on differentiable vector fields `Y`. -/
theorem covariantDeriv_apply_vectorField (φ : RoughForm I M F k)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) {x : M}
    (hφ : ∀ (Y : Fin k → Π y : M, TangentSpace I y), (∀ j, MDiffAt (T% (Y j)) x) →
      MDifferentiableAt I 𝓘(ℝ, F) (fun y ↦ φ y (fun j ↦ Y j y)) x)
    (X : TangentSpace I x) {Y : Fin k → Π y : M, TangentSpace I y}
    (hY : ∀ j, MDiffAt (T% (Y j)) x) :
    φ.covariantDeriv cov x X (fun j ↦ Y j x) =
      mvfderiv I (fun y ↦ φ y (fun j ↦ Y j y)) x X -
        ∑ i : Fin k, φ x (Function.update (fun j ↦ Y j x) i (cov (Y i) x X)) := by
  classical
  rw [covariantDeriv_def, covariantDerivLM.eq_def]; split_ifs with h
  · rw [show covDerivLMOfDiff cov φ h X (fun j ↦ Y j x) =
        covDerivFormAux cov φ x X (fun j ↦ extend E (Y j x)) from by
      dsimp [covDerivLMOfDiff]; rw [AlternatingMap.coe_toContinuousAlternatingMap]; rfl]
    exact covDerivFormAux_pointwise cov φ h X (fun j ↦ mdifferentiableAt_extend I E (Y j x)) hY
      (fun j ↦ extend_apply_self E (Y j x))
  · exact absurd hφ h

/-- Evaluation of `φ.covariantDeriv cov x X` when `φ` is differentiable at `x`. -/
theorem covariantDeriv_apply_vectorField_of_mdifferentiableAt (φ : RoughForm I M F k)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) {x : M}
    (hφ : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F) y (φ y)) x)
    (X : TangentSpace I x) {Y : Fin k → Π y : M, TangentSpace I y}
    (hY : ∀ j, MDiffAt (T% (Y j)) x) :
    φ.covariantDeriv cov x X (fun j ↦ Y j x) =
      mvfderiv I (fun y ↦ φ y (fun j ↦ Y j y)) x X -
        ∑ i : Fin k, φ x (Function.update (fun j ↦ Y j x) i (cov (Y i) x X)) :=
  φ.covariantDeriv_apply_vectorField cov
    (fun _ hY' ↦ mdifferentiableAt_apply_vectorField hφ hY') X hY

/-- Evaluation of `φ.covariantDeriv cov x X` on tangent vectors `v` via `FiberBundle.extend`. -/
theorem covariantDeriv_apply_eq_extend (φ : RoughForm I M F k)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) {x : M}
    (hφ : ∀ (Y : Fin k → Π y : M, TangentSpace I y), (∀ j, MDiffAt (T% (Y j)) x) →
      MDifferentiableAt I 𝓘(ℝ, F) (fun y ↦ φ y (fun j ↦ Y j y)) x)
    (X : TangentSpace I x) (v : Fin k → TangentSpace I x) :
    φ.covariantDeriv cov x X v =
      mvfderiv I (fun y ↦ φ y (fun j ↦ FiberBundle.extend E (v j) y)) x X -
        ∑ i : Fin k, φ x (Function.update v i (cov (FiberBundle.extend E (v i)) x X)) := by
  simpa only [FiberBundle.extend_apply_self] using
    φ.covariantDeriv_apply_vectorField cov hφ X (fun j ↦ mdifferentiableAt_extend I E (v j))

/-- For a `0`-form `φ`, `φ.covariantDeriv cov x X` is `mvfderiv I (fun y ↦ φ y 0) x X`. -/
theorem covariantDeriv_apply_zero (φ : RoughForm I M F 0)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) {x : M}
    (hφ : MDifferentiableAt I 𝓘(ℝ, F) (fun y ↦ φ y 0) x)
    (X : TangentSpace I x) (v : Fin 0 → TangentSpace I x) :
    φ.covariantDeriv cov x X v = mvfderiv I (fun y ↦ φ y 0) x X := by
  have h0 (Y : Fin 0 → Π y : M, TangentSpace I y) :
      (fun y ↦ φ y (fun j ↦ Y j y)) = fun y ↦ φ y 0 :=
    funext fun y ↦ congrArg (φ y) (Subsingleton.elim _ _)
  have h := φ.covariantDeriv_apply_eq_extend cov (fun Y _ ↦ by rwa [h0 Y]) X v
  rwa [h0 _, Fin.sum_univ_zero, sub_zero] at h

/-- For a `1`-form `φ`, `(∇_X φ)_x(Y_x) = X(φ(Y)) - φ_x(∇_X Y)`. -/
theorem covariantDeriv_apply_one (φ : RoughForm I M F 1)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) {x : M}
    (hφ : ∀ (Y : Fin 1 → Π y : M, TangentSpace I y), (∀ j, MDiffAt (T% (Y j)) x) →
      MDifferentiableAt I 𝓘(ℝ, F) (fun y ↦ φ y (fun j ↦ Y j y)) x)
    (X : TangentSpace I x) {Y : Π y : M, TangentSpace I y} (hY : MDiffAt (T% Y) x) :
    φ.covariantDeriv cov x X ![Y x] = mvfderiv I (fun y ↦ φ y ![Y y]) x X - φ x ![cov Y x X] := by
  have h := φ.covariantDeriv_apply_vectorField cov hφ X (Y := fun _ ↦ Y) (fun _ ↦ hY)
  rwa [show (fun _ : Fin 1 ↦ Y x) = ![Y x] from funext fun j ↦ by fin_cases j; rfl,
    show (fun y ↦ φ y (fun _ : Fin 1 ↦ Y y)) = fun y ↦ φ y ![Y y] from
      funext fun y ↦ congrArg (φ y) (funext fun j ↦ by fin_cases j; rfl), Fin.sum_univ_one,
    show Function.update (![Y x] : Fin 1 → TangentSpace I x) 0 (cov Y x X) = ![cov Y x X] from by
      ext j; fin_cases j; rfl] at h

/-- For a `2`-form `φ`, `(∇_X φ)(Y, Z) = X(φ(Y, Z)) - φ(∇_X Y, Z) - φ(Y, ∇_X Z)`. -/
theorem covariantDeriv_apply_two (φ : RoughForm I M F 2)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) {x : M}
    (hφ : ∀ (Y : Fin 2 → Π y : M, TangentSpace I y), (∀ j, MDiffAt (T% (Y j)) x) →
      MDifferentiableAt I 𝓘(ℝ, F) (fun y ↦ φ y (fun j ↦ Y j y)) x)
    (X : TangentSpace I x) {Y Z : Π y : M, TangentSpace I y}
    (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x) :
    φ.covariantDeriv cov x X ![Y x, Z x] = mvfderiv I (fun y ↦ φ y ![Y y, Z y]) x X -
        φ x ![cov Y x X, Z x] - φ x ![Y x, cov Z x X] := by
  have h := φ.covariantDeriv_apply_vectorField cov hφ X (Y := ![Y, Z])
    (fun j ↦ by fin_cases j <;> assumption)
  have hev (y) : (fun j : Fin 2 ↦ ![Y, Z] j y) = ![Y y, Z y] := by ext j; fin_cases j <;> rfl
  simp_rw [hev, Fin.sum_univ_two] at h
  rwa [show Function.update ![Y x, Z x] 0 (cov (![Y, Z] 0) x X) = ![cov Y x X, Z x] from by
      ext j; fin_cases j <;> rfl, show Function.update ![Y x, Z x] 1 (cov (![Y, Z] 1) x X) =
      ![Y x, cov Z x X] from by ext j; fin_cases j <;> rfl, sub_add_eq_sub_sub] at h

/-- The covariant derivative of the zero form vanishes identically. -/
@[simp] theorem covariantDeriv_zero (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (x : M) (X : TangentSpace I x) : (0 : RoughForm I M F k).covariantDeriv cov x X = 0 := by
  ext v; rw [covariantDeriv_apply_eq_extend 0 cov (fun _ _ ↦ by
      simpa using (mdifferentiableAt_const (c := (0 : F)))) X v,
    show (fun y ↦ (0 : RoughForm I M F k) y (fun j ↦ extend E (v j) y)) = fun _ ↦ (0 : F) from
      rfl, mvfderiv_const, zero_apply]; simp

/-- Additivity of `covariantDeriv` at `x` for differentiable forms. -/
theorem covariantDeriv_add {φ η : RoughForm I M F k}
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) {x : M}
    (hφ : ∀ (Y : Fin k → Π y : M, TangentSpace I y), (∀ j, MDiffAt (T% (Y j)) x) →
      MDifferentiableAt I 𝓘(ℝ, F) (fun y ↦ φ y (fun j ↦ Y j y)) x)
    (hη : ∀ (Y : Fin k → Π y : M, TangentSpace I y), (∀ j, MDiffAt (T% (Y j)) x) →
      MDifferentiableAt I 𝓘(ℝ, F) (fun y ↦ η y (fun j ↦ Y j y)) x) (X : TangentSpace I x) :
    (φ + η).covariantDeriv cov x X = φ.covariantDeriv cov x X + η.covariantDeriv cov x X := by
  ext v; have he (j) := mdifferentiableAt_extend I E (v j)
  rw [ContinuousAlternatingMap.add_apply, covariantDeriv_apply_eq_extend (φ + η) cov
      (fun Y hY ↦ (hφ Y hY).add (hη Y hY)) X v, covariantDeriv_apply_eq_extend φ cov hφ X v,
    covariantDeriv_apply_eq_extend η cov hη X v, show (fun y ↦ (φ + η) y (fun j ↦
      extend E (v j) y)) = fun y ↦ φ y (fun j ↦ extend E (v j) y) + η y (fun j ↦
      extend E (v j) y) from rfl, mvfderiv_fun_add (hφ _ he) (hη _ he), add_apply]
  simp only [Pi.add_apply, ContinuousAlternatingMap.add_apply, Finset.sum_add_distrib]; abel

/-- Scalar homogeneity of `covariantDeriv` at `x` for differentiable forms. -/
theorem covariantDeriv_smul (c : ℝ) {φ : RoughForm I M F k}
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) {x : M}
    (hφ : ∀ (Y : Fin k → Π y : M, TangentSpace I y), (∀ j, MDiffAt (T% (Y j)) x) →
      MDifferentiableAt I 𝓘(ℝ, F) (fun y ↦ φ y (fun j ↦ Y j y)) x) (X : TangentSpace I x) :
    (c • φ).covariantDeriv cov x X = c • φ.covariantDeriv cov x X := by
  ext v; rw [ContinuousAlternatingMap.smul_apply, covariantDeriv_apply_eq_extend (c • φ) cov
      (fun Y hY ↦ (hφ Y hY).const_smul c) X v, covariantDeriv_apply_eq_extend φ cov hφ X v,
    show (fun y ↦ (c • φ) y (fun j ↦ extend E (v j) y)) = (fun _ : M ↦ c) • fun y ↦ φ y
      (fun j ↦ extend E (v j) y) from rfl, mvfderiv_smul mdifferentiableAt_const
      (hφ _ fun j ↦ mdifferentiableAt_extend I E (v j)), add_apply, smul_apply, mvfderiv_const,
    ContinuousLinearMap.smulRight_apply, zero_apply, zero_smul, add_zero]
  simp only [Pi.smul_apply, ContinuousAlternatingMap.smul_apply, Finset.smul_sum, smul_sub]

/-- Negation of `covariantDeriv` at `x` for differentiable forms. -/
theorem covariantDeriv_neg {φ : RoughForm I M F k}
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) {x : M}
    (hφ : ∀ (Y : Fin k → Π y : M, TangentSpace I y), (∀ j, MDiffAt (T% (Y j)) x) →
      MDifferentiableAt I 𝓘(ℝ, F) (fun y ↦ φ y (fun j ↦ Y j y)) x) (X : TangentSpace I x) :
    (-φ).covariantDeriv cov x X = -φ.covariantDeriv cov x X := by
  rw [← neg_one_smul ℝ φ, covariantDeriv_smul (-1) cov hφ X, neg_one_smul]

/-- Subtraction of `covariantDeriv` at `x` for differentiable forms. -/
theorem covariantDeriv_sub {φ η : RoughForm I M F k}
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) {x : M}
    (hφ : ∀ (Y : Fin k → Π y : M, TangentSpace I y), (∀ j, MDiffAt (T% (Y j)) x) →
      MDifferentiableAt I 𝓘(ℝ, F) (fun y ↦ φ y (fun j ↦ Y j y)) x)
    (hη : ∀ (Y : Fin k → Π y : M, TangentSpace I y), (∀ j, MDiffAt (T% (Y j)) x) →
      MDifferentiableAt I 𝓘(ℝ, F) (fun y ↦ η y (fun j ↦ Y j y)) x) (X : TangentSpace I x) :
    (φ - η).covariantDeriv cov x X = φ.covariantDeriv cov x X - η.covariantDeriv cov x X := by
  rw [sub_eq_add_neg, covariantDeriv_add cov hφ (fun Y hY ↦ (hη Y hY).neg) X,
    covariantDeriv_neg cov hη X, ← sub_eq_add_neg]

/-- The covariant derivative of `RoughForm.ofFunction I f` is the manifold derivative of `f`. -/
theorem covariantDeriv_ofFunction
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) {f : M → F} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, F) f x) (X : TangentSpace I x) (v : Fin 0 → TangentSpace I x) :
    (RoughForm.ofFunction I f).covariantDeriv cov x X v = mvfderiv I f x X := by
  simpa only [RoughForm.ofFunction_apply] using covariantDeriv_apply_zero
    (RoughForm.ofFunction I f) cov (by simpa only [RoughForm.ofFunction_apply] using hf) X v

/-- **Change of covariant derivative under adding a contorsion/endomorphism 1-form**. -/
theorem covariantDeriv_addOneForm (φ : RoughForm I M F k)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (K : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] TangentSpace I y) {x : M}
    (hφ : ∀ (Y : Fin k → Π y : M, TangentSpace I y), (∀ j, MDiffAt (T% (Y j)) x) →
      MDifferentiableAt I 𝓘(ℝ, F) (fun y ↦ φ y (fun j ↦ Y j y)) x)
    (X : TangentSpace I x) (v : Fin k → TangentSpace I x) :
    φ.covariantDeriv (cov.addOneForm K) x X v =
      φ.covariantDeriv cov x X v - ∑ i : Fin k, φ x (Function.update v i (K x (v i) X)) := by
  rw [φ.covariantDeriv_apply_eq_extend (cov.addOneForm K) hφ X v,
    φ.covariantDeriv_apply_eq_extend cov hφ X v]
  simp_rw [cov.addOneForm_apply, add_apply, extend_apply_self]
  rw [sum_φ_update_add φ v (fun i ↦ cov (extend E (v i)) x X) (fun i ↦ K x (v i) X)]; abel

/-- Degree-one specialization of `covariantDeriv_addOneForm`. -/
theorem covariantDeriv_addOneForm_one (φ : RoughForm I M F 1)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (K : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] TangentSpace I y) {x : M}
    (hφ : ∀ (Y : Fin 1 → Π y : M, TangentSpace I y), (∀ j, MDiffAt (T% (Y j)) x) →
      MDifferentiableAt I 𝓘(ℝ, F) (fun y ↦ φ y (fun j ↦ Y j y)) x) (u v : TangentSpace I x) :
    φ.covariantDeriv (cov.addOneForm K) x u ![v] =
      φ.covariantDeriv cov x u ![v] - φ x ![K x v u] := by
  have h := φ.covariantDeriv_addOneForm cov K hφ u ![v]
  rwa [Fin.sum_univ_one, show Function.update (![v] : Fin 1 → TangentSpace I x) 0
    (K x (![v] 0) u) = ![K x v u] from by ext j; fin_cases j; rfl] at h
end CovariantDeriv

section WedgeCovector
variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}

/-- Pointwise left exterior multiplication `α ∧ β` on a topological real vector space `V`. -/
def wedgeCovector (α : V →L[ℝ] ℝ) (β : V [⋀^Fin k]→L[ℝ] F) : V [⋀^Fin (k + 1)]→L[ℝ] F :=
  let A := AlternatingMap.alternatizeUncurryFin (α.toLinearMap.smulRight β.toAlternatingMap)
  have hcont : Continuous A := by
    rw [show ⇑A = fun v ↦ ∑ i : Fin (k + 1), ((-1 : ℤ) ^ (i : ℕ)) •
        (α (v i) • β (i.removeNth v)) from
      funext fun v ↦ AlternatingMap.alternatizeUncurryFin_apply _ v]
    exact continuous_multiset_sum Finset.univ.val fun i _ ↦ (continuous_const_smul _).comp
      ((α.continuous.comp (continuous_apply i)).smul
        (β.cont.comp (continuous_pi fun j ↦ continuous_apply (i.succAbove j))))
  { A with cont := hcont }

/-- Definitional unfolding of `TauCeti.RoughForm.wedgeCovector` at the alternating-map level. -/
theorem wedgeCovector_def (α : V →L[ℝ] ℝ) (β : V [⋀^Fin k]→L[ℝ] F) :
    (wedgeCovector α β).toAlternatingMap = AlternatingMap.alternatizeUncurryFin
      (α.toLinearMap.smulRight β.toAlternatingMap) := by rw [wedgeCovector.eq_def]

/-- Pointwise evaluation of `TauCeti.RoughForm.wedgeCovector`. -/
@[simp, grind =] theorem wedgeCovector_apply (α : V →L[ℝ] ℝ) (β : V [⋀^Fin k]→L[ℝ] F)
    (v : Fin (k + 1) → V) :
    wedgeCovector α β v =
      ∑ i : Fin (k + 1), (-1 : ℝ) ^ (i : ℕ) • α (v i) • β (i.removeNth v) := by
  change AlternatingMap.alternatizeUncurryFin (α.toLinearMap.smulRight β.toAlternatingMap) v = _
  rw [AlternatingMap.alternatizeUncurryFin_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [LinearMap.smulRight_apply, ← Int.cast_smul_eq_zsmul ℝ]; push_cast; rfl

/-- Over a normed space, `wedgeCovector` equals `ContinuousAlternatingMap.wedgeCovector`. -/
theorem wedgeCovector_eq_continuousAlternatingMap {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] (α : W →L[ℝ] ℝ) (β : W [⋀^Fin k]→L[ℝ] F) :
    wedgeCovector α β = ContinuousAlternatingMap.wedgeCovector α β := by
  ext v; simp [ContinuousAlternatingMap.wedgeCovector_apply]
end WedgeCovector

section TorsionfulKillingYano
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}

/-- The **torsion-modified exterior derivative** `d^∇ φ` of `φ` with respect to `cov`. -/
def torsionExtDeriv (φ : RoughForm I M F k)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) (x : M) :
    TangentSpace I x [⋀^Fin (k + 1)]→L[ℝ] F := by
  let e := VectorBundle.continuousLinearEquivAt ℝ E (TangentSpace I) x
  let _ := VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
  let _ := FiberBundle.t2Space E (TangentSpace I) x
  let _ := e.toContinuousAddEquiv.isTopologicalAddGroup; let _ := e.continuousSMul
  exact AlternatingMap.toContinuousAlternatingMap (AlternatingMap.alternatizeUncurryFin
    { toFun := fun X ↦ (φ.covariantDerivLM cov x X).toAlternatingMap
      map_add' := fun a b ↦ by rw [map_add]; ext v; rfl
      map_smul' := fun c a ↦ by rw [map_smul]; ext v; rfl })

/-- Pointwise evaluation of `torsionExtDeriv`. -/
@[simp, grind =] theorem torsionExtDeriv_apply (φ : RoughForm I M F k)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) (x : M)
    (w : Fin (k + 1) → TangentSpace I x) :
    φ.torsionExtDeriv cov x w =
      ∑ i : Fin (k + 1), (-1 : ℝ) ^ (i : ℕ) • φ.covariantDeriv cov x (w i) (i.removeNth w) := by
  rw [torsionExtDeriv.eq_def]; dsimp only
  rw [AlternatingMap.coe_toContinuousAlternatingMap, AlternatingMap.alternatizeUncurryFin_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [LinearMap.coe_mk, AddHom.coe_mk, ContinuousAlternatingMap.coe_toAlternatingMap,
      covariantDerivLM_apply, ← Int.cast_smul_eq_zsmul ℝ]; push_cast; rfl

/-- Degree-one evaluation of `torsionExtDeriv`. -/
theorem torsionExtDeriv_one_apply (φ : RoughForm I M F 1)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) (x : M)
    (u v : TangentSpace I x) :
    φ.torsionExtDeriv cov x ![u, v] =
      φ.covariantDeriv cov x u ![v] - φ.covariantDeriv cov x v ![u] := by
  rw [torsionExtDeriv_apply, Fin.sum_univ_two,
    show Fin.removeNth (0 : Fin 2) ![u, v] = ![v] from by ext i; fin_cases i; rfl,
    show Fin.removeNth (1 : Fin 2) ![u, v] = ![u] from by ext i; fin_cases i; rfl]
  simp [sub_eq_add_neg]

private lemma sum_basis_covariantDeriv {ι : Type*} [Fintype ι] {x : M}
    (b : Module.Basis ι ℝ (TangentSpace I x)) (φ : RoughForm I M F k)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) (v : TangentSpace I x) :
    (∑ a : ι, b.repr v a • φ.covariantDerivLM cov x (b a)) = φ.covariantDeriv cov x v := by
  simp_rw [← map_smul]; rw [← map_sum, b.sum_repr v, covariantDerivLM_apply]

/-- **Basis-expansion formula for `torsionExtDeriv`**: `(d^∇ φ)_x = ∑ a, e^a ∧ ∇_{b_a} φ_x`. -/
theorem torsionExtDeriv_eq_sum_basis {ι : Type*} [Fintype ι] {x : M}
    (b : Module.Basis ι ℝ (TangentSpace I x)) (φ : RoughForm I M F k)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) :
    let e := VectorBundle.continuousLinearEquivAt ℝ E (TangentSpace I) x
    let _ := VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
    let _ := FiberBundle.t2Space E (TangentSpace I) x
    let _ := e.toContinuousAddEquiv.isTopologicalAddGroup; let _ := e.continuousSMul
    φ.torsionExtDeriv cov x = ∑ a : ι,
      wedgeCovector (b.coord a).toContinuousLinearMap (φ.covariantDeriv cov x (b a)) := by
  intro e _ _ _ _; ext w; rw [torsionExtDeriv_apply, ContinuousAlternatingMap.sum_apply]
  simp_rw [wedgeCovector_apply]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← sum_basis_covariantDeriv b φ cov (w i), ContinuousAlternatingMap.sum_apply,
    Finset.smul_sum]
  exact Finset.sum_congr rfl fun a _ ↦ by
    rw [ContinuousAlternatingMap.smul_apply, covariantDerivLM_apply]; rfl

/-- A rough `k`-form `φ` is **torsionful Killing–Yano** if `(k + 1) • ∇_X φ = i_X d^∇ φ`. -/
def IsTorsionfulKillingYano (φ : RoughForm I M F k)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) : Prop :=
  ∀ (x : M) (X : TangentSpace I x),
    ((k : ℝ) + 1) • φ.covariantDeriv cov x X = (φ.torsionExtDeriv cov x).curryLeftTopological X

/-- Definitional characterization of `TauCeti.RoughForm.IsTorsionfulKillingYano`. -/
theorem isTorsionfulKillingYano_def (φ : RoughForm I M F k)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) :
    φ.IsTorsionfulKillingYano cov ↔ ∀ (x : M) (X : TangentSpace I x),
      ((k : ℝ) + 1) • φ.covariantDeriv cov x X =
        (φ.torsionExtDeriv cov x).curryLeftTopological X := Iff.rfl

/-- Equivalence unfolding `TauCeti.RoughForm.IsTorsionfulKillingYano`. -/
@[simp, grind =] theorem isTorsionfulKillingYano_iff (φ : RoughForm I M F k)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) :
    φ.IsTorsionfulKillingYano cov ↔ ∀ (x : M) (X : TangentSpace I x),
      ((k : ℝ) + 1) • φ.covariantDeriv cov x X =
        (φ.torsionExtDeriv cov x).curryLeftTopological X := Iff.rfl

omit [FiniteDimensional ℝ E] in
private lemma removeNth_succ_vecCons {α : Type*} (u : α) (v : Fin (k + 1) → α) (j : Fin (k + 1)) :
    j.succ.removeNth (Matrix.vecCons u v) = Matrix.vecCons u (j.removeNth v) := by
  ext i; cases i using Fin.cases <;> simp [Fin.removeNth]

omit [FiniteDimensional ℝ E] in
private lemma sum_sign_vecCons_removeNth {x : M}
    (f : TangentSpace I x [⋀^Fin (k + 1)]→L[ℝ] F) (v : Fin (k + 1) → TangentSpace I x) :
    ∑ j : Fin (k + 1), (-1 : ℝ) ^ (j : ℕ) • f (Matrix.vecCons (v j) (j.removeNth v)) =
      ((k + 1 : ℕ) : ℝ) • f v := by
  let e := VectorBundle.continuousLinearEquivAt ℝ E (TangentSpace I) x
  let fE : E [⋀^Fin (k + 1)]→L[ℝ] F := f.compContinuousLinearMap (e.symm : E →L[ℝ] _)
  have hE := congrArg (fun η ↦ η fun i ↦ e (v i)) fE.alternatizeUncurryFin_curryLeft
  rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply, ContinuousAlternatingMap.smul_apply,
    ← Nat.cast_smul_eq_nsmul ℝ (k + 1)] at hE
  convert hE using 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [← Int.cast_smul_eq_zsmul ℝ]; push_cast
    simp only [fE, ContinuousAlternatingMap.curryLeft_apply_apply,
      ContinuousAlternatingMap.compContinuousLinearMap_apply]
    congr 2; ext i; cases i using Fin.cases with | zero => simp | succ i => simp [Fin.removeNth]
  · simp [fE, ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_def]

/-- **Symmetric-gradient characterization of torsionful Killing–Yano `(k + 1)`-forms**. -/
theorem isTorsionfulKillingYano_succ_iff_symm (φ : RoughForm I M F (k + 1))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) :
    φ.IsTorsionfulKillingYano cov ↔
      ∀ (x : M) (u v : TangentSpace I x) (w : Fin k → TangentSpace I x),
        φ.covariantDeriv cov x u (Matrix.vecCons v w) +
          φ.covariantDeriv cov x v (Matrix.vecCons u w) = 0 := by
  constructor
  · intro h x u v w
    have hu := congrArg (· (Matrix.vecCons v w)) (h x u)
    have hv := congrArg (· (Matrix.vecCons u w)) (h x v)
    simp only [ContinuousAlternatingMap.smul_apply,
      ContinuousAlternatingMap.curryLeftTopological_apply_apply] at hu hv
    have hsw : Matrix.vecCons u (Matrix.vecCons v w) =
        Matrix.vecCons v (Matrix.vecCons u w) ∘ Equiv.swap (0 : Fin (k + 2)) 1 := by
      ext i; cases i using Fin.cases with | zero => simp | succ i =>
      cases i using Fin.cases with | zero => simp | succ i =>
      rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
        (by simp [Fin.ext_iff])]; rfl
    have halt : (φ.torsionExtDeriv cov x) (Matrix.vecCons v (Matrix.vecCons u w)) +
        (φ.torsionExtDeriv cov x) (Matrix.vecCons u (Matrix.vecCons v w)) = 0 := by
      rw [hsw]; exact (φ.torsionExtDeriv cov x).toAlternatingMap.map_add_swap _ Fin.zero_ne_one
    exact (smul_eq_zero.mp (by rw [smul_add, hu, hv, add_comm, halt] :
      (((k + 1 : ℕ) : ℝ) + 1) • (φ.covariantDeriv cov x u (Matrix.vecCons v w) +
        φ.covariantDeriv cov x v (Matrix.vecCons u w)) = 0)).resolve_left (by positivity)
  · intro h x u; ext v
    rw [ContinuousAlternatingMap.smul_apply,
      ContinuousAlternatingMap.curryLeftTopological_apply_apply, torsionExtDeriv_apply,
      Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_smul, Matrix.cons_val_zero,
      show Fin.removeNth (0 : Fin (k + 2)) (Matrix.vecCons u v) = v from rfl]
    simp_rw [show ∀ j : Fin (k + 1), (-1 : ℝ) ^ (j.succ : ℕ) • φ.covariantDeriv cov x
        (Matrix.vecCons u v j.succ) (j.succ.removeNth (Matrix.vecCons u v)) = (-1 : ℝ) ^ (j : ℕ) •
          φ.covariantDeriv cov x u (Matrix.vecCons (v j) (j.removeNth v)) from fun j ↦ by
      rw [Matrix.cons_val_succ, removeNth_succ_vecCons, eq_neg_of_add_eq_zero_right
        (h x u (v j) (j.removeNth v)), Fin.val_succ, pow_succ, mul_neg_one, neg_smul, smul_neg,
        neg_neg]]
    rw [sum_sign_vecCons_removeNth]; push_cast; rw [add_smul, one_smul, add_comm]

/-- **Polarized symmetric-gradient characterization**: `(∇_u φ)_x(u, w) = 0`. -/
theorem isTorsionfulKillingYano_succ_iff_apply_self (φ : RoughForm I M F (k + 1))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) :
    φ.IsTorsionfulKillingYano cov ↔
      ∀ (x : M) (u : TangentSpace I x) (w : Fin k → TangentSpace I x),
        φ.covariantDeriv cov x u (Matrix.vecCons u w) = 0 := by
  rw [isTorsionfulKillingYano_succ_iff_symm]; constructor
  · exact fun h x u w ↦ (smul_eq_zero.mp
      (by simpa only [← two_smul ℝ] using h x u u w)).resolve_left (two_ne_zero (α := ℝ))
  · intro h x u v w; have huv := h x (u + v) w
    rw [← covariantDerivLM_apply, map_add, ContinuousAlternatingMap.add_apply,
      covariantDerivLM_apply, covariantDerivLM_apply, ContinuousAlternatingMap.vecCons_add,
      ContinuousAlternatingMap.vecCons_add, h x u w, h x v w] at huv; rw [← huv]; abel

/-- **Pointwise Cartan-type wedge identity in a basis** `b` of `T_x M`. -/
theorem torsionExtDeriv_curryLeft_add_sum_wedgeCovector {ι : Type*} [Fintype ι] {x : M}
    (b : Module.Basis ι ℝ (TangentSpace I x)) (φ : RoughForm I M F (k + 1))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) (u : TangentSpace I x) :
    let e := VectorBundle.continuousLinearEquivAt ℝ E (TangentSpace I) x
    let _ := VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
    let _ := FiberBundle.t2Space E (TangentSpace I) x
    let _ := e.toContinuousAddEquiv.isTopologicalAddGroup; let _ := e.continuousSMul
    (φ.torsionExtDeriv cov x).curryLeftTopological u +
      ∑ c : ι, wedgeCovector (b.coord c).toContinuousLinearMap
        ((φ.covariantDeriv cov x (b c)).curryLeftTopological u) =
      φ.covariantDeriv cov x u := by
  intro e _ _ _ _; ext v
  rw [ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.curryLeftTopological_apply_apply, torsionExtDeriv_apply,
    Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_smul, Matrix.cons_val_zero,
    show Fin.removeNth (0 : Fin (k + 2)) (Matrix.vecCons u v) = v from rfl,
    ContinuousAlternatingMap.sum_apply]; simp_rw [wedgeCovector_apply]; rw [Finset.sum_comm]
  rw [show (∑ i : Fin (k + 1), ∑ c : ι, (-1 : ℝ) ^ (i : ℕ) • ((b.coord c).toContinuousLinearMap
        (v i) • ((φ.covariantDeriv cov x (b c)).curryLeftTopological u) (i.removeNth v))) =
      -∑ j : Fin (k + 1), (-1 : ℝ) ^ (j.succ : ℕ) • φ.covariantDeriv cov x
        (Matrix.vecCons u v j.succ) (j.succ.removeNth (Matrix.vecCons u v)) from by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.cons_val_succ, removeNth_succ_vecCons, Fin.val_succ, pow_succ, mul_neg_one,
      neg_smul, neg_neg, ← sum_basis_covariantDeriv b φ cov (v i),
      ContinuousAlternatingMap.sum_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun c _ ↦ by simp [covariantDerivLM_apply]]
  abel

/-- **Basis-wedge characterization of torsionful Killing–Yano `(k + 1)`-forms**. -/
theorem isTorsionfulKillingYano_succ_iff_basis_wedge {ι : Type*} [Fintype ι]
    (b : ∀ x : M, Module.Basis ι ℝ (TangentSpace I x)) (φ : RoughForm I M F (k + 1))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) :
    φ.IsTorsionfulKillingYano cov ↔
      ∀ (x : M) (a : ι),
        let e := VectorBundle.continuousLinearEquivAt ℝ E (TangentSpace I) x
        let _ := VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
        let _ := FiberBundle.t2Space E (TangentSpace I) x
        let _ := e.toContinuousAddEquiv.isTopologicalAddGroup; let _ := e.continuousSMul
        ((k : ℝ) + 1) • φ.covariantDeriv cov x (b x a) =
          -∑ c : ι, wedgeCovector ((b x).coord c).toContinuousLinearMap
            ((φ.covariantDeriv cov x (b x c)).curryLeftTopological (b x a)) := by
  constructor
  · intro h x a e _ _ _ _
    have hc := torsionExtDeriv_curryLeft_add_sum_wedgeCovector (b x) φ cov (b x a)
    dsimp only at hc; rw [← (isTorsionfulKillingYano_iff φ cov).mp h x (b x a)] at hc
    rw [show ((k : ℝ) + 1) • φ.covariantDeriv cov x (b x a) = (((k + 1 : ℕ) : ℝ) + 1) •
        φ.covariantDeriv cov x (b x a) - φ.covariantDeriv cov x (b x a) from by
      push_cast; rw [add_smul ((k : ℝ) + 1) 1, one_smul, add_sub_cancel_right],
      eq_sub_of_add_eq hc]; abel
  · intro h x X
    have hbasis (a : ι) : (((k + 1 : ℕ) : ℝ) + 1) • φ.covariantDeriv cov x (b x a) =
        (φ.torsionExtDeriv cov x).curryLeftTopological (b x a) := by
      have hc := torsionExtDeriv_curryLeft_add_sum_wedgeCovector (b x) φ cov (b x a)
      have ha := h x a; dsimp only at hc ha; rw [← neg_eq_iff_eq_neg] at ha; rw [← ha] at hc
      rw [show (((k + 1 : ℕ) : ℝ) + 1) • φ.covariantDeriv cov x (b x a) =
          φ.covariantDeriv cov x (b x a) + ((k : ℝ) + 1) • φ.covariantDeriv cov x (b x a) from by
        push_cast; rw [add_smul ((k : ℝ) + 1) 1, one_smul]; abel, eq_sub_of_add_eq hc]; abel
    rw [← (b x).sum_repr X]
    simp_rw [← covariantDerivLM_apply, map_sum, map_smul, covariantDerivLM_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [smul_comm, hbasis a]
end TorsionfulKillingYano
end TauCeti.RoughForm

namespace TauCeti.SmoothForm
section SmoothWrappers
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}

/-- The covariant derivative of a smooth `k`-form `φ` at `x` along `cov`. -/
def covariantDerivLM (φ : SmoothForm I M F k)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) (x : M) :
    TangentSpace I x →L[ℝ] (TangentSpace I x [⋀^Fin k]→L[ℝ] F) :=
  RoughForm.covariantDerivLM φ.1 cov x

/-- The covariant derivative `(∇_X φ)_x` of a smooth `k`-form `φ`. -/
def covariantDeriv (φ : SmoothForm I M F k)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) (x : M) (X : TangentSpace I x) :
    TangentSpace I x [⋀^Fin k]→L[ℝ] F := RoughForm.covariantDeriv φ.1 cov x X

/-- Definitional unfolding of `TauCeti.SmoothForm.covariantDeriv`. -/
theorem covariantDeriv_def (φ : SmoothForm I M F k)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) (x : M) (X : TangentSpace I x) :
    φ.covariantDeriv cov x X = RoughForm.covariantDeriv φ.1 cov x X :=
  covariantDeriv.eq_def φ cov x X

/-- Pointwise simplification of `SmoothForm.covariantDeriv` to `RoughForm.covariantDeriv`. -/
@[simp] theorem covariantDeriv_apply (φ : SmoothForm I M F k)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) (x : M) (X : TangentSpace I x) :
    φ.covariantDeriv cov x X = RoughForm.covariantDeriv φ.1 cov x X :=
  covariantDeriv_def φ cov x X

/-- Pointwise evaluation of `SmoothForm.covariantDerivLM`. -/
@[simp] theorem covariantDerivLM_apply (φ : SmoothForm I M F k)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) (x : M) (X : TangentSpace I x) :
    φ.covariantDerivLM cov x X = RoughForm.covariantDeriv φ.1 cov x X := by
  rw [covariantDerivLM.eq_def, RoughForm.covariantDerivLM_apply]

/-- Evaluation of `SmoothForm.covariantDeriv` on differentiable vector fields. -/
theorem covariantDeriv_apply_vectorField (φ : SmoothForm I M F k)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) {x : M}
    (X : TangentSpace I x) {Y : Fin k → Π y : M, TangentSpace I y}
    (hY : ∀ j, MDiffAt (T% (Y j)) x) : φ.covariantDeriv cov x X (fun j ↦ Y j x) =
      mvfderiv I (fun y ↦ φ.1 y (fun j ↦ Y j y)) x X -
        ∑ i : Fin k, φ.1 x (Function.update (fun j ↦ Y j x) i (cov (Y i) x X)) :=
  RoughForm.covariantDeriv_apply_vectorField φ.1 cov
    (fun _ hY' ↦ φ.mdifferentiableAt_apply_vectorField hY') X hY

/-- The torsion-modified exterior derivative `d^∇ φ` of a smooth `k`-form `φ`. -/
def torsionExtDeriv (φ : SmoothForm I M F k)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) (x : M) :
    TangentSpace I x [⋀^Fin (k + 1)]→L[ℝ] F := RoughForm.torsionExtDeriv φ.1 cov x

/-- Definitional unfolding of `TauCeti.SmoothForm.torsionExtDeriv`. -/
theorem torsionExtDeriv_def (φ : SmoothForm I M F k)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) (x : M) :
    φ.torsionExtDeriv cov x = RoughForm.torsionExtDeriv φ.1 cov x :=
  torsionExtDeriv.eq_def φ cov x

/-- Pointwise simplification of `SmoothForm.torsionExtDeriv` to `RoughForm.torsionExtDeriv`. -/
@[simp] theorem torsionExtDeriv_apply (φ : SmoothForm I M F k)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) (x : M) :
    φ.torsionExtDeriv cov x = RoughForm.torsionExtDeriv φ.1 cov x := torsionExtDeriv_def φ cov x

/-- A smooth `k`-form `φ` is **torsionful Killing–Yano** for `cov` if `φ.1` is. -/
def IsTorsionfulKillingYano (φ : SmoothForm I M F k)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) : Prop :=
  RoughForm.IsTorsionfulKillingYano φ.1 cov

/-- Definitional characterization of `TauCeti.SmoothForm.IsTorsionfulKillingYano`. -/
theorem isTorsionfulKillingYano_def (φ : SmoothForm I M F k)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) :
    φ.IsTorsionfulKillingYano cov ↔ RoughForm.IsTorsionfulKillingYano φ.1 cov := Iff.rfl

/-- Equivalence unfolding `TauCeti.SmoothForm.IsTorsionfulKillingYano`. -/
@[grind =] theorem isTorsionfulKillingYano_iff (φ : SmoothForm I M F k)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) :
    φ.IsTorsionfulKillingYano cov ↔ RoughForm.IsTorsionfulKillingYano φ.1 cov := Iff.rfl

/-- Symmetric-gradient characterization of torsionful Killing–Yano smooth `(k + 1)`-forms. -/
theorem isTorsionfulKillingYano_succ_iff_symm (φ : SmoothForm I M F (k + 1))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) :
    φ.IsTorsionfulKillingYano cov ↔
      ∀ (x : M) (u v : TangentSpace I x) (w : Fin k → TangentSpace I x),
        φ.covariantDeriv cov x u (Matrix.vecCons v w) +
          φ.covariantDeriv cov x v (Matrix.vecCons u w) = 0 :=
  RoughForm.isTorsionfulKillingYano_succ_iff_symm φ.1 cov

/-- Polarized symmetric-gradient characterization for smooth `(k + 1)`-forms. -/
theorem isTorsionfulKillingYano_succ_iff_apply_self (φ : SmoothForm I M F (k + 1))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) :
    φ.IsTorsionfulKillingYano cov ↔
      ∀ (x : M) (u : TangentSpace I x) (w : Fin k → TangentSpace I x),
        φ.covariantDeriv cov x u (Matrix.vecCons u w) = 0 :=
  RoughForm.isTorsionfulKillingYano_succ_iff_apply_self φ.1 cov
end SmoothWrappers
end TauCeti.SmoothForm

/-! ### Section 4: Degree-one skew-torsion invariance, Killing bridge, and witnesses -/

namespace TauCeti.RoughForm
section DegreeOneInvariance
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private lemma vecCons_fin0 {α : Type*} (v : α) (w : Fin 0 → α) : Matrix.vecCons v w = ![v] := by
  ext i; fin_cases i; rfl

private lemma update_fin1 {α : Type*} (a b : α) :
    Function.update (![a] : Fin 1 → α) 0 b = ![b] := by ext i; fin_cases i; rfl

private lemma contorsionForm_torsion_antisymm_of_isSkewTorsion
    {g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    (hskew : cov.IsSkewTorsion g) (x : M) (u v : TangentSpace I x) :
    g.contorsionForm cov.torsion x u v = -g.contorsionForm cov.torsion x v u := by
  refine eq_neg_of_add_eq_zero_left ((g.nondegenerate x).1 _ fun w ↦ ?_); change g x (_ + _) w = 0
  have h1 := g.two_apply_contorsionForm (fun a b ↦ cov.torsion_antisymm a b) u v w
  have h2 := g.two_apply_contorsionForm (fun a b ↦ cov.torsion_antisymm a b) v u w
  have hsk := hskew x w v u; rw [g.apply_comm x v (cov.torsion x w u)] at hsk
  rw [cov.torsion_antisymm u w] at h1
  rw [cov.torsion_antisymm v w, cov.torsion_antisymm u v] at h2
  simp only [map_neg, neg_apply] at h1 h2; rw [map_add, add_apply]; linarith

private lemma isTorsionfulKillingYano_one_addOneForm_iff
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M))
    (K : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x)
    (hK : ∀ (x : M) (u v : TangentSpace I x), K x u v = -K x v u) (φ : RoughForm I M ℝ 1)
    (hφ : ∀ (x : M) (Y : Fin 1 → Π y : M, TangentSpace I y), (∀ j, MDiffAt (T% (Y j)) x) →
      MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y ↦ φ y (fun j ↦ Y j y)) x) :
    φ.IsTorsionfulKillingYano (g.leviCivitaConnection.addOneForm K) ↔
      φ.IsTorsionfulKillingYano g.leviCivitaConnection := by
  rw [isTorsionfulKillingYano_succ_iff_symm, isTorsionfulKillingYano_succ_iff_symm]
  refine forall₃_congr fun x u v ↦ forall_congr' fun w ↦ ?_
  rw [vecCons_fin0 v w, vecCons_fin0 u w, φ.covariantDeriv_addOneForm_one g.leviCivitaConnection K
      (hφ x) u v, φ.covariantDeriv_addOneForm_one g.leviCivitaConnection K (hφ x) v u, hK x v u,
    show (φ x ![-K x u v] : ℝ) = -(φ x ![K x u v] : ℝ) from by
      simpa [update_fin1] using (φ x).map_update_smul ![K x u v] 0 (-1 : ℝ) (K x u v)]
  exact iff_of_eq (congrArg (· = 0) (by ring))

/-- **Degree-one skew-torsion invariance for `3`-form torsion**. -/
theorem isTorsionfulKillingYano_one_iff_leviCivita
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M))
    (T : RoughForm I M ℝ 3) (φ : RoughForm I M ℝ 1)
    (hφ : ∀ (x : M) (Y : Fin 1 → Π y : M, TangentSpace I y), (∀ j, MDiffAt (T% (Y j)) x) →
      MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y ↦ φ y (fun j ↦ Y j y)) x) :
    φ.IsTorsionfulKillingYano (g.connectionWithTorsion (g.skewTorsionOfThreeForm T)) ↔
      φ.IsTorsionfulKillingYano g.leviCivitaConnection := by
  rw [TauCeti.Manifold.ContMDiffNondegenerateMetric.connectionWithTorsion_def]
  exact isTorsionfulKillingYano_one_addOneForm_iff g _
    (g.contorsionForm_skewTorsionOfThreeForm_antisymm T) φ hφ

/-- **Degree-one invariance for arbitrary metric-compatible skew-torsion connections**. -/
theorem covariantDeriv_one_isTorsionfulKillingYano_iff
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hcompat : g.IsMetricCompatible cov) (hskew : cov.IsSkewTorsion g) (φ : RoughForm I M ℝ 1)
    (hφ : ∀ (x : M) (Y : Fin 1 → Π y : M, TangentSpace I y), (∀ j, MDiffAt (T% (Y j)) x) →
      MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y ↦ φ y (fun j ↦ Y j y)) x) :
    φ.IsTorsionfulKillingYano cov ↔ φ.IsTorsionfulKillingYano g.leviCivitaConnection := by
  have heq : φ.IsTorsionfulKillingYano cov ↔
      φ.IsTorsionfulKillingYano (g.connectionWithTorsion cov.torsion) := by
    rw [isTorsionfulKillingYano_succ_iff_symm, isTorsionfulKillingYano_succ_iff_symm]
    refine forall₃_congr fun x u v ↦ forall_congr' fun w ↦ ?_
    have h (c) (a b : TangentSpace I x) : φ.covariantDeriv c x a ![b] =
        mvfderiv I (fun y ↦ φ y ![extend E b y]) x a - φ x ![c (extend E b) x a] := by
      simpa [extend_apply_self] using
        φ.covariantDeriv_apply_one c (hφ x) a (mdifferentiableAt_extend I E b)
    have h2 (a b : TangentSpace I x) := g.eq_connectionWithTorsion_of_isMetricCompatible hcompat
      (fun _ _ _ ↦ rfl) (mdifferentiableAt_extend I E b) a
    rw [vecCons_fin0 v w, vecCons_fin0 u w, h _ u v, h _ u v, h _ v u, h _ v u, h2 u v, h2 v u]
  rw [TauCeti.Manifold.ContMDiffNondegenerateMetric.connectionWithTorsion_def] at heq
  exact heq.trans (isTorsionfulKillingYano_one_addOneForm_iff g (g.contorsionForm cov.torsion)
    (contorsionForm_torsion_antisymm_of_isSkewTorsion hskew) φ hφ)

/-- **Degree-one invariance in symmetric-gradient form**. -/
theorem isTorsionfulKillingYano_one_iff_leviCivita_symm
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hcompat : g.IsMetricCompatible cov) (hskew : cov.IsSkewTorsion g) (φ : RoughForm I M ℝ 1)
    (hφ : ∀ (x : M) (Y : Fin 1 → Π y : M, TangentSpace I y), (∀ j, MDiffAt (T% (Y j)) x) →
      MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y ↦ φ y (fun j ↦ Y j y)) x) :
    φ.IsTorsionfulKillingYano cov ↔ ∀ (x : M) (u v : TangentSpace I x),
      φ.covariantDeriv g.leviCivitaConnection x u ![v] +
        φ.covariantDeriv g.leviCivitaConnection x v ![u] = 0 := by
  rw [covariantDeriv_one_isTorsionfulKillingYano_iff g cov hcompat hskew φ hφ,
    isTorsionfulKillingYano_succ_iff_symm]
  exact ⟨fun h x u v ↦ h x u v (fun i ↦ Fin.elim0 i),
    fun h x u v w ↦ by rw [vecCons_fin0 v w, vecCons_fin0 u w]; exact h x u v⟩
end DegreeOneInvariance
end TauCeti.RoughForm

namespace TauCeti.SmoothForm
section KillingBridge
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private lemma vecCons_fin0 {α : Type*} (v : α) (w : Fin 0 → α) : Matrix.vecCons v w = ![v] := by
  ext i; fin_cases i; rfl

/-- Metric compatibility intertwines `covariantDeriv` of `α : SmoothForm I M ℝ 1` with `α♯`. -/
theorem covariantDeriv_one_sharp_eq
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hcompat : g.IsMetricCompatible cov) (α : SmoothForm I M ℝ 1) (x : M)
    (u v : TangentSpace I x) :
    α.covariantDeriv cov x u ![v] =
      g x (cov (fun y ↦ g.sharp y (SmoothForm.degreeOneEquiv α y)) x u) v := by
  let V : Π y : M, TangentSpace I y := fun y ↦ g.sharp y (SmoothForm.degreeOneEquiv α y)
  have hV : MDiffAt (T% V) x := (g.contMDiff_sharp le_rfl
    (SmoothForm.degreeOneEquiv α).contMDiff).mdifferentiableAt (x := x) (by simp)
  have hpair (y : M) (w : TangentSpace I y) : α.1 y ![w] = g y (V y) w := by
    rw [g.apply_sharp_apply, SmoothForm.degreeOneEquiv_coe_apply]
  have hcov := RoughForm.covariantDeriv_apply_one α.1 cov
    (fun _ hY' ↦ α.mdifferentiableAt_apply_vectorField hY') u (mdifferentiableAt_extend I E v)
  rw [FiberBundle.extend_apply_self] at hcov
  rw [covariantDeriv_apply, hcov, show (fun y ↦ α.1 y ![FiberBundle.extend E v y]) =
      fun y ↦ g y (V y) (FiberBundle.extend E v y) from funext fun y ↦ hpair y _,
    hcompat.mvfderiv_eq hV (mdifferentiableAt_extend I E v) u, FiberBundle.extend_apply_self,
    hpair x (cov (FiberBundle.extend E v) x u)]; ring

/-- **Degree-one skew-torsion invariance for smooth `1`-forms** under `3`-form torsion. -/
theorem isTorsionfulKillingYano_one_iff_leviCivita
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M))
    (T : RoughForm I M ℝ 3) (α : SmoothForm I M ℝ 1) :
    α.IsTorsionfulKillingYano (g.connectionWithTorsion (g.skewTorsionOfThreeForm T)) ↔
      α.IsTorsionfulKillingYano g.leviCivitaConnection :=
  RoughForm.isTorsionfulKillingYano_one_iff_leviCivita g T α.1
    (fun _ _ hY ↦ α.mdifferentiableAt_apply_vectorField hY)

/-- **Degree-one skew-torsion invariance for smooth `1`-forms** under arbitrary connections. -/
theorem covariantDeriv_one_isTorsionfulKillingYano_iff
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hcompat : g.IsMetricCompatible cov) (hskew : cov.IsSkewTorsion g) (α : SmoothForm I M ℝ 1) :
    α.IsTorsionfulKillingYano cov ↔ α.IsTorsionfulKillingYano g.leviCivitaConnection :=
  RoughForm.covariantDeriv_one_isTorsionfulKillingYano_iff g cov hcompat hskew α.1
    (fun _ _ hY ↦ α.mdifferentiableAt_apply_vectorField hY)

/-- **Killing–Yano `1`-forms are dual to Killing vector fields**. -/
theorem isTorsionfulKillingYano_one_iff_isKillingField
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M))
    (α : SmoothForm I M ℝ 1) :
    α.IsTorsionfulKillingYano g.leviCivitaConnection ↔
      g.IsKillingField g.leviCivitaConnection
        (fun x ↦ g.sharp x (SmoothForm.degreeOneEquiv α x)) := by
  rw [isTorsionfulKillingYano_succ_iff_symm,
    TauCeti.Manifold.ContMDiffNondegenerateMetric.isKillingField_iff_apply]
  have hs (x a b) := covariantDeriv_one_sharp_eq g g.leviCivitaConnection
    g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible α x a b
  exact ⟨fun h x u v ↦ by
      have h0 := h x u v (fun i ↦ Fin.elim0 i)
      rwa [vecCons_fin0 v _, vecCons_fin0 u _, hs x u v, hs x v u, g.apply_comm x _ u] at h0,
    fun h x u v w ↦ by
      rw [vecCons_fin0 v w, vecCons_fin0 u w, hs x u v, hs x v u, g.apply_comm x _ u]
      exact h x u v⟩
end KillingBridge
end TauCeti.SmoothForm

/-! ### Section 4b: Euclidean separation witness in `ℝ³` -/

namespace PseudoRiemannian
section Witness
open TauCeti TauCeti.Manifold
private lemma leviCivita_ofRiemannianBundle_const_model_space
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (v x : F) :
    (ContMDiffNondegenerateMetric.ofRiemannianBundle 𝓘(ℝ, F) F).leviCivitaConnection
      (fun _ : F ↦ v) x = 0 := by
  let g := ContMDiffNondegenerateMetric.ofRiemannianBundle 𝓘(ℝ, F) F
  let V : Π y : F, TangentSpace 𝓘(ℝ, F) y := fun _ ↦ v
  have hV : MDiffAt (T% V) x := ((contMDiff_vectorSpace_iff_contDiff (n := ∞)
    (V := V)).2 contDiff_const).mdifferentiableAt (by simp)
  ext u; change g.leviCivitaConnection V x u = 0
  rw [g.leviCivitaConnection_apply_eq_of_apply_eq_inner
    (ContMDiffNondegenerateMetric.ofRiemannianBundle_apply 𝓘(ℝ, F) F) hV u]; simp [V]

private lemma covariantDeriv_const_ofRiemannianBundle_eq_zero
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {k : ℕ} (A : F [⋀^Fin k]→L[ℝ] ℝ) (x : F) (X : TangentSpace 𝓘(ℝ, F) x) :
    (SmoothForm.const A).covariantDeriv
      (ContMDiffNondegenerateMetric.ofRiemannianBundle 𝓘(ℝ, F) F).leviCivitaConnection
      x X = 0 := by
  let g := ContMDiffNondegenerateMetric.ofRiemannianBundle 𝓘(ℝ, F) F
  let φ := SmoothForm.const A; ext v
  change RoughForm.covariantDeriv φ.1 g.leviCivitaConnection x X v = 0
  let Y : Fin k → Π y : F, TangentSpace 𝓘(ℝ, F) y := fun j _ ↦ v j
  have hY (j) : MDiffAt (T% (Y j)) x := ((contMDiff_vectorSpace_iff_contDiff (n := ∞)
    (V := Y j)).2 contDiff_const).mdifferentiableAt (by simp)
  have hsum : (∑ i : Fin k, φ.1 x (Function.update (fun j ↦ Y j x) i
      (g.leviCivitaConnection (Y i) x X))) = 0 := Finset.sum_eq_zero fun i _ ↦ by
    rw [congrArg (· X) (leviCivita_ofRiemannianBundle_const_model_space (F := F) (v i) x)]
    exact (φ.1 x).map_update_zero _ i
  rw [show v = fun j ↦ Y j x from rfl, ← SmoothForm.covariantDeriv_apply φ,
    φ.covariantDeriv_apply_vectorField g.leviCivitaConnection X hY,
    show (fun y ↦ φ.1 y (fun j ↦ Y j y)) = fun _ ↦ A v from
      funext fun y ↦ by rw [SmoothForm.const_apply]; rfl, mvfderiv_const, hsum]; simp

/-- **Euclidean separation witness in `ℝ³`**: for the standard Euclidean metric on `ℝ³` and
`T = dx⁰ ∧ dx¹ ∧ dx²`, `α = dx⁰` satisfies both Levi–Civita and torsionful Killing–Yano equations,
while `β = dx⁰ ∧ dx¹` satisfies the Levi–Civita equation yet fails the torsionful equation. -/
theorem exists_nonzero_torsionfulKY_and_not_ky :
    let I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
    let g := ContMDiffNondegenerateMetric.ofRiemannianBundle I (EuclideanSpace ℝ (Fin 3))
    ∃ (T : SmoothForm I (EuclideanSpace ℝ (Fin 3)) ℝ 3)
      (α : SmoothForm I (EuclideanSpace ℝ (Fin 3)) ℝ 1)
      (β : SmoothForm I (EuclideanSpace ℝ (Fin 3)) ℝ 2),
      T ≠ 0 ∧ α ≠ 0 ∧ β ≠ 0 ∧
      α.IsTorsionfulKillingYano g.leviCivitaConnection ∧
      α.IsTorsionfulKillingYano (g.connectionWithTorsion (g.skewTorsionOfThreeForm T.1)) ∧
      β.IsTorsionfulKillingYano g.leviCivitaConnection ∧
      ¬ β.IsTorsionfulKillingYano (g.connectionWithTorsion (g.skewTorsionOfThreeForm T.1)) := by
  intro I g
  let dx (i : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj i
  let c1 (i : Fin 3) :=
    ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin 3)) ℝ (0 : Fin 1) (dx i)
  let A1 := c1 0; let A2 := ContinuousAlternatingMap.wedgeCovector (dx 0) (c1 1)
  let A3 := ContinuousAlternatingMap.wedgeCovector (dx 0)
    (ContinuousAlternatingMap.wedgeCovector (dx 1) (c1 2))
  let T := SmoothForm.const A3; let α := SmoothForm.const A1; let β := SmoothForm.const A2
  let e : Fin 3 → EuclideanSpace ℝ (Fin 3) := EuclideanSpace.basisFun (Fin 3) ℝ
  have hdx (i j : Fin 3) : dx i (e j) = if i = j then 1 else 0 := by
    simp [dx, e, EuclideanSpace.basisFun_apply, PiLp.single_apply]
  have hc {n : ℕ} (A : EuclideanSpace ℝ (Fin 3) [⋀^Fin n]→L[ℝ] ℝ) (x)
      (v : Fin n → TangentSpace I x) : (SmoothForm.const A).1 x v = A v := by
    rw [SmoothForm.const_apply]; simp only [NormedSpace.fromTangentSpace_apply]
  have hne {n : ℕ} (A : EuclideanSpace ℝ (Fin 3) [⋀^Fin n]→L[ℝ] ℝ)
      (v : Fin n → EuclideanSpace ℝ (Fin 3)) (hv : A v = 1) : SmoothForm.const A ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun φ : SmoothForm I (EuclideanSpace ℝ (Fin 3)) ℝ n ↦ φ.1 0 v) h
    rw [hc A 0 v] at h0; change A v = 0 at h0; linarith
  have hlc {n : ℕ} (A : EuclideanSpace ℝ (Fin 3) [⋀^Fin (n + 1)]→L[ℝ] ℝ) :
      (SmoothForm.const A).IsTorsionfulKillingYano g.leviCivitaConnection := by
    rw [SmoothForm.isTorsionfulKillingYano_succ_iff_apply_self]
    intro x u w; rw [covariantDeriv_const_ofRiemannianBundle_eq_zero A x u]; rfl
  refine ⟨T, α, β, hne A3 ![e 0, e 1, e 2] (by
      simp [A3, c1, hdx, Fin.sum_univ_three, Fin.sum_univ_two, Fin.removeNth]),
    hne A1 ![e 0] (by simp [A1, c1, hdx]),
    hne A2 ![e 0, e 1] (by simp [A2, c1, hdx, Fin.sum_univ_two, Fin.removeNth]),
    hlc A1, (SmoothForm.isTorsionfulKillingYano_one_iff_leviCivita g T.1 α).2 (hlc A1),
    hlc A2, fun hky ↦ ?_⟩
  rw [SmoothForm.isTorsionfulKillingYano_succ_iff_apply_self] at hky
  let x0 : EuclideanSpace ℝ (Fin 3) := 0
  let u0 : TangentSpace I x0 := e 0; let u2 : TangentSpace I x0 := e 2
  have h0 := hky x0 u0 ![u2]
  let K := g.contorsionForm (g.skewTorsionOfThreeForm T.1) x0
  change (RoughForm.covariantDeriv β.1
      (g.connectionWithTorsion (g.skewTorsionOfThreeForm T.1)) x0 u0) ![u0, u2] = 0 at h0
  rw [ContMDiffNondegenerateMetric.connectionWithTorsion_def,
    RoughForm.covariantDeriv_addOneForm β.1 g.leviCivitaConnection _
      (fun _ hY ↦ β.mdifferentiableAt_apply_vectorField hY) u0 ![u0, u2], Fin.sum_univ_two,
    show (![u0, u2] : Fin 2 → TangentSpace I x0) 0 = u0 from rfl,
    show (![u0, u2] : Fin 2 → TangentSpace I x0) 1 = u2 from rfl,
    show RoughForm.covariantDeriv β.1 g.leviCivitaConnection x0 u0 ![u0, u2] = 0 from
      congrArg (· ![u0, u2]) (covariantDeriv_const_ofRiemannianBundle_eq_zero A2 x0 u0),
    show β.1 x0 (Function.update (![u0, u2] : Fin 2 → TangentSpace I x0) 0 (K u0 u0)) = 0 from by
      dsimp only [K]; rw [g.contorsionForm_skewTorsionOfThreeForm_self]
      exact (β.1 x0).map_coord_zero 0 rfl,
    zero_add, show Function.update (![u0, u2] : Fin 2 → TangentSpace I x0) 1 (K u2 u0) =
      ![u0, K u2 u0] from by ext i; fin_cases i <;> rfl] at h0
  have hpair_e1 (z : TangentSpace I x0) : β.1 x0 ![u0, z] = g x0 z (e 1) := by
    let zE : EuclideanSpace ℝ (Fin 3) := z
    have hA2 : A2 ![e 0, zE] = zE 1 := by
      simp [A2, c1, hdx, Fin.sum_univ_two, Fin.removeNth]; rfl
    rw [hc A2]; change A2 ![e 0, zE] = g x0 z (e 1)
    rw [ContMDiffNondegenerateMetric.ofRiemannianBundle_apply _ _ x0 z (e 1)]
    change A2 ![e 0, zE] = inner ℝ zE (e 1)
    rw [real_inner_comm, EuclideanSpace.basisFun_inner]; exact hA2
  have hK_e1 := g.two_apply_connectionWithTorsion_threeForm T.1 (x := x0) u2 u0 (e 1)
  have hT201 : T.1 x0 ![u2, u0, e 1] = 1 := by
    rw [hc A3]
    exact (by simp [A3, c1, hdx, Fin.sum_univ_three, Fin.sum_univ_two, Fin.removeNth] :
      A3 ![e 2, e 0, e 1] = 1)
  rw [hpair_e1 (K u2 u0)] at h0; rw [hT201] at hK_e1; linarith
end Witness
end PseudoRiemannian
end
end
