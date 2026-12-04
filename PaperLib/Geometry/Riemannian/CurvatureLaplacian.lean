/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.GeometricFlowsMinMax.CovFormLaplacian
public import PaperLib.Geometry.Riemannian.CubicWeylInvariants
public import PaperLib.Geometry.Riemannian.CurvatureDecomposition
public import PaperLib.Geometry.Riemannian.HarmonicCurvature
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic

import PaperLib.Geometry.Riemannian.HeatCurvatureRigidity
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Curvature
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Total
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Bianchi
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Derivative.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.DifferentiatedSymmetries
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Einstein
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.SecondCovariantDerivative
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Lichnerowicz Curvature Laplacian Formula on Smooth Riemannian Manifolds

Connection Laplacian of the Riemann curvature tensor (`namespace CovariantDerivative`), including
harmonic curvature on Einstein manifolds of dimension `≠ 2`, the differential second Bianchi
identity for `covFormDeriv`, the pointwise Lichnerowicz formula on harmonic-curvature manifolds,
the Einstein curvature-Laplacian Weyl pairing identity, closed-manifold integral Bochner
vanishing, and a concrete evaluation on the round unit 4-sphere under standard Lean axioms.

## Main declarations

* `CovariantDerivative.hasHarmonicCurvature_of_isEinstein`,
  `CovariantDerivative.covFormDeriv_riemannTensorCLM_apply`,
  `CovariantDerivative.covFormDeriv_riemannTensorCLM_cyclic_eq_zero`,
  `CovariantDerivative.covFormLaplacian_riemannTensorCLM_of_hasHarmonicCurvature`.
* `CovariantDerivative.covFormInner_covFormLaplacian_riemannTensorCLM_of_isEinstein`,
  `CovariantDerivative.covFormInner_covFormLaplacian_riemannTensorCLM_sphere_four`.
* `CovariantDerivative.hasParallelCurvature_iff_covFormDeriv_riemannTensorCLM_eq_zero`,
  `CovariantDerivative.hasParallelCurvature_of_covFormDeriv_riemannTensorCLM_eq_zero`,
  `CovariantDerivative.hasParallelCurvature_and_inner_laplacian_eq_zero_of_nonneg`,
  `CovariantDerivative.hasParallelCurvature_of_inner_laplacian_nonneg`.
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Function LinearMap.BilinForm Manifold
  MeasureTheory Metric Module Set TauCeti.Manifold Topology
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace TauCeti Topology

noncomputable section

private theorem update_cons_zero {α : Type*} {n : ℕ} (a b : α) (v : Fin n → α) :
    Function.update (Fin.cons (α := fun _ ↦ α) a v) 0 b = Fin.cons (α := fun _ ↦ α) b v := by
  ext i; exact Fin.cases (by simp) (fun j ↦ by simp) i

private theorem update_cons_succ {α : Type*} {n : ℕ} (a b : α) (v : Fin n → α) (j : Fin n) :
    Function.update (Fin.cons (α := fun _ ↦ α) a v) j.succ b =
      Fin.cons (α := fun _ ↦ α) a (Function.update v j b) := by
  ext i; refine Fin.cases ?_ (fun k ↦ ?_) i
  · rw [Function.update_of_ne (Fin.succ_ne_zero j).symm, Fin.cons_zero, Fin.cons_zero]
  · by_cases h : k = j
    · subst h; simp
    · simp [h, Fin.succ_inj]

private theorem sum_update_cons3 {α : Type*} {q : ℕ} (f : (Fin (q + 3) → α) → ℝ)
    (x₀ x₁ x₂ : α) (v : Fin q → α) (d : Fin (q + 3) → α) :
    ∑ s : Fin (q + 3),
        f (Function.update (Fin.cons x₀ (Fin.cons x₁ (Fin.cons x₂ v))) s (d s)) =
      f (Fin.cons (d 0) (Fin.cons x₁ (Fin.cons x₂ v))) +
        (f (Fin.cons x₀ (Fin.cons (d (Fin.succ 0)) (Fin.cons x₂ v))) +
          (f (Fin.cons x₀ (Fin.cons x₁ (Fin.cons (d (Fin.succ (Fin.succ 0))) v))) +
            ∑ j : Fin q, f (Fin.cons x₀ (Fin.cons x₁ (Fin.cons x₂
              (Function.update v j (d j.succ.succ.succ))))))) := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [update_cons_zero, update_cons_succ]

private lemma cyclic_three_diff_eq_zero
    {l₁ l₂ l₃ m₁ m₂ m₃ u₁ u₂ u₃ a₁ a₂ a₃ c₁ c₂ c₃ t₁ t₂ t₃ : ℝ}
    (d1 : l₁ = m₁ - (u₁ + (a₃ + (c₂ + t₁))))
    (d2 : l₂ = m₂ - (a₁ + (c₃ + (u₂ + t₂))))
    (d3 : l₃ = m₃ - (c₁ + (u₃ + (a₂ + t₃))))
    (hm : m₁ + m₂ + m₃ = 0) (hu : u₁ + u₂ + u₃ = 0)
    (ha : a₁ + a₂ + a₃ = 0) (hc : c₁ + c₂ + c₃ = 0)
    (ht : t₁ + t₂ + t₃ = 0) : l₁ + l₂ + l₃ = 0 := by linarith

private lemma eq_add_of_eq_sub_four {d m c₁ c₂ a t : ℝ}
    (h : d = m - (c₁ + (c₂ + (a + t)))) :
    m = d + (c₁ + c₂) + a + t := by linarith

private lemma neg_of_eq_sub_four {x y m u₁ u₂ u₃ t : ℝ}
    (h1 : x = -m - (-u₁ + (-u₃ + (-u₂ + -t))))
    (h2 : y = m - (u₁ + (u₂ + (u₃ + t)))) : x = -y := by linarith

private lemma eq_neg_sub_of_add_add_eq_zero {x y z : ℝ} (h : x + y + z = 0) :
    x = -y - z := by linarith

private lemma eq_add_of_sub {l s b c r₁ r₂ : ℝ} (h1 : l = s) (h2 : s = -b - c)
    (h3 : -b = r₁) (h4 : -c = r₂) : l = r₁ + r₂ := by linarith

/-! ### 2. Lichnerowicz Curvature Laplacian on Smooth Riemannian Manifolds -/

namespace CovariantDerivative

section LichnerowiczCurvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

local notation "∇" => leviCivitaConnection I M
local notation "Rm" => riemannTensorCLM I M

/-- Every Einstein manifold of dimension `n ≠ 2` has harmonic curvature (`δ Rm = 0`). -/
theorem hasHarmonicCurvature_of_isEinstein
    (hdim : Module.finrank ℝ E ≠ 2) (heinst : (leviCivitaConnection I M).IsEinstein) :
    HasHarmonicCurvature I M := by
  rw [hasHarmonicCurvature_iff_hasCodazziRicci, hasCodazziRicci_def]
  intro x u v w
  have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have ht := torsion_leviCivitaConnection_eq_zero (I := I) (M := M)
  let a : M → ℝ := fun y ↦ ∇.scalarCurvature y / (Module.finrank ℝ E : ℝ)
  have ha : ∀ y : M, ∇.ricciTensor y = a y • innerₗ (TangentSpace I y) := fun y ↦ by
    have hy := (∇.isEinsteinAt_iff_ricciTensor_eq_scalarCurvature_div_smul y).mp
      (heinst.isEinsteinAt y)
    simpa only [a, TauCeti.finrank_tangentSpace (I := I) y] using hy
  have hmd : MDifferentiableAt I 𝓘(ℝ) a x :=
    (∇.contMDiff_scalarCurvature.div_const _).mdifferentiableAt (by simp)
  have hda : ∀ z : TangentSpace I x, mvfderiv I a x z = 0 := fun z ↦ by
    have h0 :=
      (hasMFDerivAt_zero_of_ricciTensor_eq_smul_inner hmc ht hdim (.of_forall ha) (x := x)).mfderiv
    rw [mvfderiv]
    exact congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L z) h0
  have hd_zero (p q r : TangentSpace I x) : ∇.derivRicciTensor x p q r = 0 := by
    obtain ⟨B, hB, rfl⟩ := exists_contMDiff_section_eq I E ∞ p
    obtain ⟨C, hC, rfl⟩ := exists_contMDiff_section_eq I E ∞ q
    have hBC : CMDiff ∞ fun y ↦ ⟪B y, C y⟫_ℝ :=
      ContMDiff.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y) (b := id) hB hC
    have hfun : (fun y ↦ ∇.ricciTensor y (B y) (C y)) = a * fun y ↦ ⟪B y, C y⟫_ℝ :=
      funext fun y ↦ by simp [ha y]
    have hmet := hmc.mvfderiv_inner_eq (x := x) (extend (F := E) r)
      (hB.mdifferentiableAt (by simp)) (hC.mdifferentiableAt (by simp))
    simp only [extend_apply_self] at hmet
    rw [∇.derivRicciTensor_apply (hB.mdifferentiableAt (by simp))
      (hC.mdifferentiableAt (by simp)) r, hfun,
      mvfderiv_mul hmd (hBC.mdifferentiableAt (by simp)), _root_.add_apply, smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul, hda r, mul_zero, hmet, ha x]
    simp only [LinearMap.smul_apply, innerₗ_apply_apply, smul_eq_mul]; ring
  rw [hd_zero, hd_zero]

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem evalCov_vecCons (p : ℕ) {x : M} (T : CovForm I M (p + 1) x)
    (u : TangentSpace I x) (v : Fin (p + 1) → TangentSpace I x) :
    evalCov I M (p + 1) T (Matrix.vecCons u v) = evalCov I M p (T u) v := by
  have ht : Fin.tail (Matrix.vecCons u v) = v := funext fun _ ↦ rfl
  rw [evalCov_succ, Matrix.cons_val_zero, ht]

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem evalCov_three_vecCons {x : M} (T : CovForm I M 3 x)
    (v₀ v₁ v₂ v₃ : TangentSpace I x) :
    evalCov I M 3 T ![v₀, v₁, v₂, v₃] = T v₀ v₁ v₂ v₃ := by
  rw [evalCov_vecCons, evalCov_vecCons, evalCov_vecCons, evalCov_zero, Matrix.cons_val_zero]

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem evalCov_update_finset_sum_smul {κ : Type*} (s : Finset κ) (p : ℕ) {x : M}
    (T : CovForm I M p x) (k : Fin (p + 1)) (w : Fin (p + 1) → TangentSpace I x)
    (f : κ → ℝ) (v : κ → TangentSpace I x) :
    evalCov I M p T (Function.update w k (∑ u ∈ s, f u • v u)) =
      ∑ u ∈ s, f u * evalCov I M p T (Function.update w k (v u)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      have h0 := evalCov_update_smul I M p T k w 0 (0 : TangentSpace I x)
      simpa only [zero_smul, zero_mul] using h0
  | insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, evalCov_update_add, evalCov_update_smul, ih]

omit [T2Space M] in
/-- Helper: `evalCov` evaluation of `covFormDeriv I M p` via `evalCov_covFormConnOfCov`
without unfolding `CovForm I M p`. -/
private theorem evalCov_covFormDeriv_apply_eq (p : ℕ) {T : Π y : M, CovForm I M p y}
    (hT : ContMDiff I (I.prod 𝓘(ℝ, CovFormModel E p)) ∞ (covFormSection I M p T))
    (W : Fin (p + 1) → Π y : M, TangentSpace I y) (hW : ∀ i, CMDiff ∞ (T% (W i)))
    (x : M) (u : TangentSpace I x) :
    evalCov I M p (covFormDeriv I M p T x u) (fun i ↦ W i x) =
      mvfderiv I (fun y ↦ evalCov I M p (T y) (fun i ↦ W i y)) x u -
        ∑ s : Fin (p + 1),
          evalCov I M p (T x) (Function.update (fun i ↦ W i x) s (∇ (W s) x u)) := by
  rw [covFormDeriv_apply, covFormConn_def]
  exact evalCov_covFormConnOfCov I M ∇ p ((hT x).mdifferentiableAt (by simp))
    (fun i ↦ (hW i).mdifferentiableAt (by simp)) u

omit [T2Space M] in
private theorem evalCov_covFormDeriv_cons_apply_eq (p : ℕ) {T : Π y : M, CovForm I M p y}
    (hT : ContMDiff I (I.prod 𝓘(ℝ, CovFormModel E p)) ∞ (covFormSection I M p T))
    (W : Fin (p + 1) → Π y : M, TangentSpace I y) (hW : ∀ i, CMDiff ∞ (T% (W i)))
    (x : M) (u : TangentSpace I x) :
    evalCov I M (p + 1) (covFormDeriv I M p T x) (Fin.cons u (fun i ↦ W i x)) =
      mvfderiv I (fun y ↦ evalCov I M p (T y) (fun i ↦ W i y)) x u -
        ∑ s : Fin (p + 1),
          evalCov I M p (T x) (Function.update (fun i ↦ W i x) s (∇ (W s) x u)) := by
  rw [evalCov_cons]
  exact evalCov_covFormDeriv_apply_eq I M p hT W hW x u

private theorem evalCov_three_covFormDeriv_riemannTensorCLM (x : M)
    (u a c d e : TangentSpace I x) :
    evalCov I M 3 (covFormDeriv I M 3 Rm x u) ![a, c, d, e] =
      ⟪∇.derivCurvatureTensor ∇ x u a c d, e⟫_ℝ := by
  have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  obtain ⟨A, hA, rfl⟩ := exists_contMDiff_section_eq I E ∞ a
  obtain ⟨C, hC, rfl⟩ := exists_contMDiff_section_eq I E ∞ c
  obtain ⟨D, hD, rfl⟩ := exists_contMDiff_section_eq I E ∞ d
  obtain ⟨F, hF, rfl⟩ := exists_contMDiff_section_eq I E ∞ e
  let W : Fin 4 → Π y : M, TangentSpace I y := ![A, C, D, F]
  have hW : ∀ i : Fin 4, CMDiff ∞ (T% (W i)) := fun i ↦ by
    fin_cases i <;> [exact hA; exact hC; exact hD; exact hF]
  have h1 := evalCov_covFormDeriv_apply_eq I M 3 (contMDiff_riemannTensorCLM I M) W hW x u
  have h2 := hmc.inner_derivCurvatureTensor ∇ x u hA hC hD hF
  have hfun : (fun y ↦ evalCov I M 3 (Rm y) (fun i ↦ W i y)) =
      fun y ↦ ⟪∇.curvatureTensor y (A y) (C y) (D y), F y⟫_ℝ := funext fun y ↦ by
    rw [evalCov_riemannTensorCLM]; rfl
  have hWx : (fun i ↦ W i x) = ![A x, C x, D x, F x] := funext fun i ↦ by fin_cases i <;> rfl
  rw [hfun] at h1
  rw [← hWx, h1, h2, Fin.sum_univ_four]
  have hu0 : Function.update (fun i : Fin 4 ↦ W i x) 0 (∇ (W 0) x u) =
      ![∇ A x u, C x, D x, F x] := funext fun i ↦ by fin_cases i <;> rfl
  have hu1 : Function.update (fun i : Fin 4 ↦ W i x) 1 (∇ (W 1) x u) =
      ![A x, ∇ C x u, D x, F x] := funext fun i ↦ by fin_cases i <;> rfl
  have hu2 : Function.update (fun i : Fin 4 ↦ W i x) 2 (∇ (W 2) x u) =
      ![A x, C x, ∇ D x u, F x] := funext fun i ↦ by fin_cases i <;> rfl
  have hu3 : Function.update (fun i : Fin 4 ↦ W i x) 3 (∇ (W 3) x u) =
      ![A x, C x, D x, ∇ F x u] := funext fun i ↦ by fin_cases i <;> rfl
  rw [hu0, hu1, hu2, hu3, evalCov_riemannTensorCLM, evalCov_riemannTensorCLM,
    evalCov_riemannTensorCLM, evalCov_riemannTensorCLM]
  dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
  ring

private theorem evalCov_covFormDeriv_riemannTensorCLM (x : M)
    (v : Fin 5 → TangentSpace I x) :
    evalCov I M 4 (covFormDeriv I M 3 Rm x) v =
      ⟪∇.derivCurvatureTensor ∇ x (v 0) (v 1) (v 2) (v 3), v 4⟫_ℝ := by
  have ht : Fin.tail v = ![v 1, v 2, v 3, v 4] :=
    funext fun i ↦ by fin_cases i <;> rfl
  rw [evalCov_succ, ht, evalCov_three_covFormDeriv_riemannTensorCLM]

/-- Pointwise evaluation of `covFormDeriv I M 3 (riemannTensorCLM I M)`: metric compatibility
identifies `(∇_u Rm)(a, c, d, e)` with `⟪(∇_u R)(a, c) d, e⟫_ℝ`. -/
theorem covFormDeriv_riemannTensorCLM_apply (x : M)
    (u a c d e : TangentSpace I x) :
    covFormDeriv I M 3 (riemannTensorCLM I M) x u a c d e =
      ⟪(leviCivitaConnection I M).derivCurvatureTensor (leviCivitaConnection I M) x u a c d,
        e⟫_ℝ := by
  rw [← evalCov_three_vecCons I M (covFormDeriv I M 3 Rm x u) a c d e]
  exact evalCov_three_covFormDeriv_riemannTensorCLM I M x u a c d e

/-- **Second Bianchi identity for `covFormDeriv I M 3 (riemannTensorCLM I M)`**:
`(∇_u Rm)(a, c, d, e) + (∇_a Rm)(c, u, d, e) + (∇_c Rm)(u, a, d, e) = 0`. -/
theorem covFormDeriv_riemannTensorCLM_cyclic_eq_zero (x : M) (u a c d e : TangentSpace I x) :
    evalCov I M 4 (covFormDeriv I M 3 (riemannTensorCLM I M) x) ![u, a, c, d, e] +
      evalCov I M 4 (covFormDeriv I M 3 (riemannTensorCLM I M) x) ![a, c, u, d, e] +
      evalCov I M 4 (covFormDeriv I M 3 (riemannTensorCLM I M) x) ![c, u, a, d, e] = 0 := by
  rw [evalCov_covFormDeriv_riemannTensorCLM, evalCov_covFormDeriv_riemannTensorCLM,
    evalCov_covFormDeriv_riemannTensorCLM]
  dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
  rw [← inner_add_left, ← inner_add_left]
  have hb := ∇.derivCurvatureTensor_cyclic_eq_zero ∇ (torsion_leviCivitaConnection_eq_zero I)
    x u a c
  have hbd : ∇.derivCurvatureTensor ∇ x u a c d + ∇.derivCurvatureTensor ∇ x a c u d +
      ∇.derivCurvatureTensor ∇ x c u a d = 0 := by
    simpa only [LinearMap.add_apply, LinearMap.zero_apply] using congrArg (fun L ↦ L d) hb
  rw [hbd, inner_zero_left]

/-- Generic-rank differentiated cyclic identity for any opaque tensor field `S` of rank `q + 3`. -/
private theorem covFormDeriv_cyclic_of_cyclic (q : ℕ) {S : Π y : M, CovForm I M (q + 2) y}
    (hS : ContMDiff I (I.prod 𝓘(ℝ, CovFormModel E (q + 2))) ∞ (covFormSection I M (q + 2) S))
    (hcyc : ∀ (y : M) (u a c : TangentSpace I y) (t : Fin q → TangentSpace I y),
      evalCov I M (q + 2) (S y) (Fin.cons u (Fin.cons a (Fin.cons c t))) +
      evalCov I M (q + 2) (S y) (Fin.cons a (Fin.cons c (Fin.cons u t))) +
      evalCov I M (q + 2) (S y) (Fin.cons c (Fin.cons u (Fin.cons a t))) = 0)
    (x : M) (w u a c : TangentSpace I x) (t : Fin q → TangentSpace I x) :
    evalCov I M (q + 3) (covFormDeriv I M (q + 2) S x)
        (Fin.cons w (Fin.cons u (Fin.cons a (Fin.cons c t)))) +
      evalCov I M (q + 3) (covFormDeriv I M (q + 2) S x)
        (Fin.cons w (Fin.cons a (Fin.cons c (Fin.cons u t)))) +
      evalCov I M (q + 3) (covFormDeriv I M (q + 2) S x)
        (Fin.cons w (Fin.cons c (Fin.cons u (Fin.cons a t)))) = 0 := by
  obtain ⟨U, hU, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
  obtain ⟨A, hA, rfl⟩ := exists_contMDiff_section_eq I E ∞ a
  obtain ⟨C, hC, rfl⟩ := exists_contMDiff_section_eq I E ∞ c
  choose V hV hVx using fun j : Fin q ↦ exists_contMDiff_section_eq I E ∞ (t j)
  have ht_eq : (fun j ↦ V j x) = t := funext hVx
  rw [← ht_eq]
  let mk (X Y Z : Π y : M, TangentSpace I y) : Fin (q + 3) → Π y : M, TangentSpace I y :=
    Fin.cons (α := fun _ ↦ Π y : M, TangentSpace I y) X
      (Fin.cons (α := fun _ ↦ Π y : M, TangentSpace I y) Y
        (Fin.cons (α := fun _ ↦ Π y : M, TangentSpace I y) Z (fun j y ↦ V j y)))
  have hmk_sm {X Y Z : Π y : M, TangentSpace I y} (hX : CMDiff ∞ (T% X))
      (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) : ∀ i, CMDiff ∞ (T% (mk X Y Z i)) :=
    fun i ↦ Fin.cases hX (fun i₁ ↦ Fin.cases hY (fun i₂ ↦ Fin.cases hZ
      (fun j ↦ hV j) i₂) i₁) i
  have hmk_at (X Y Z : Π y : M, TangentSpace I y) (y : M) :
      (fun i ↦ mk X Y Z i y) =
        Fin.cons (X y) (Fin.cons (Y y) (Fin.cons (Z y) (fun j ↦ V j y))) := by
    ext i; refine Fin.cases rfl (fun i₁ ↦ Fin.cases rfl (fun i₂ ↦ Fin.cases rfl
      (fun _ ↦ rfl) i₂) i₁) i
  have hmd (X Y Z : Π y : M, TangentSpace I y) (hX : CMDiff ∞ (T% X))
      (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) :
      evalCov I M (q + 3) (covFormDeriv I M (q + 2) S x)
          (Fin.cons w (Fin.cons (X x) (Fin.cons (Y x) (Fin.cons (Z x) (fun j ↦ V j x))))) =
        mvfderiv I (fun y ↦ evalCov I M (q + 2) (S y) (fun i ↦ mk X Y Z i y)) x w -
          (evalCov I M (q + 2) (S x)
              (Fin.cons (∇ X x w) (Fin.cons (Y x) (Fin.cons (Z x) (fun j ↦ V j x)))) +
            (evalCov I M (q + 2) (S x)
                (Fin.cons (X x) (Fin.cons (∇ Y x w) (Fin.cons (Z x) (fun j ↦ V j x)))) +
              (evalCov I M (q + 2) (S x)
                  (Fin.cons (X x) (Fin.cons (Y x) (Fin.cons (∇ Z x w) (fun j ↦ V j x)))) +
                ∑ j : Fin q, evalCov I M (q + 2) (S x)
                  (Fin.cons (X x) (Fin.cons (Y x) (Fin.cons (Z x)
                    (Function.update (fun k ↦ V k x) j (∇ (V j) x w)))))))) := by
    have h1 := evalCov_covFormDeriv_cons_apply_eq I M (q + 2) hS (mk X Y Z) (hmk_sm hX hY hZ) x w
    rw [hmk_at X Y Z x, sum_update_cons3 (evalCov I M (q + 2) (S x)) (X x) (Y x) (Z x)
      (fun j ↦ V j x) (fun s ↦ ∇ (mk X Y Z s) x w)] at h1
    exact h1
  have hev_sm (W : Fin (q + 3) → Π y : M, TangentSpace I y) (hW : ∀ i, CMDiff ∞ (T% (W i))) :
      MDifferentiableAt I 𝓘(ℝ) (fun y ↦ evalCov I M (q + 2) (S y) (fun i ↦ W i y)) x :=
    ((contMDiff_covForm_iff I M (q + 2)).1 hS W hW x).mdifferentiableAt (by simp)
  have hsum0 : (fun y ↦ evalCov I M (q + 2) (S y) (fun i ↦ mk U A C i y)) +
      (fun y ↦ evalCov I M (q + 2) (S y) (fun i ↦ mk A C U i y)) +
      (fun y ↦ evalCov I M (q + 2) (S y) (fun i ↦ mk C U A i y)) = fun _ ↦ (0 : ℝ) :=
    funext fun y ↦ by
      rw [Pi.add_apply, Pi.add_apply, hmk_at, hmk_at, hmk_at]
      exact hcyc y (U y) (A y) (C y) (fun j ↦ V j y)
  have hmv0 : mvfderiv I (fun y ↦ evalCov I M (q + 2) (S y) (fun i ↦ mk U A C i y)) x w +
      mvfderiv I (fun y ↦ evalCov I M (q + 2) (S y) (fun i ↦ mk A C U i y)) x w +
      mvfderiv I (fun y ↦ evalCov I M (q + 2) (S y) (fun i ↦ mk C U A i y)) x w = 0 := by
    have hadd := congrArg (fun f ↦ mvfderiv I f x) hsum0
    rw [mvfderiv_add ((hev_sm _ (hmk_sm hU hA hC)).add (hev_sm _ (hmk_sm hA hC hU)))
        (hev_sm _ (hmk_sm hC hU hA)),
      mvfderiv_add (hev_sm _ (hmk_sm hU hA hC)) (hev_sm _ (hmk_sm hA hC hU)),
      mvfderiv_const] at hadd
    exact congrArg (fun L ↦ L w) hadd
  have hU0 := hcyc x (∇ U x w) (A x) (C x) (fun j ↦ V j x)
  have hA0 := hcyc x (∇ A x w) (C x) (U x) (fun j ↦ V j x)
  have hC0 := hcyc x (∇ C x w) (U x) (A x) (fun j ↦ V j x)
  have htail : ∑ j : Fin q,
      (evalCov I M (q + 2) (S x) (Fin.cons (U x) (Fin.cons (A x) (Fin.cons (C x)
          (Function.update (fun k ↦ V k x) j (∇ (V j) x w))))) +
       evalCov I M (q + 2) (S x) (Fin.cons (A x) (Fin.cons (C x) (Fin.cons (U x)
          (Function.update (fun k ↦ V k x) j (∇ (V j) x w))))) +
       evalCov I M (q + 2) (S x) (Fin.cons (C x) (Fin.cons (U x) (Fin.cons (A x)
          (Function.update (fun k ↦ V k x) j (∇ (V j) x w)))))) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ hcyc x (U x) (A x) (C x) _
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at htail
  exact cyclic_three_diff_eq_zero (hmd U A C hU hA hC) (hmd A C U hA hC hU) (hmd C U A hC hU hA)
    hmv0 hU0 hA0 hC0 htail

/-- Generic-rank vanishing of the covariant derivative of a trace-free, first-pair-antisymmetric
opaque tensor field `S` of rank `q + 3`. -/
private theorem sum_covFormDeriv_eq_zero_of_div_eq_zero (q : ℕ)
    {S : Π y : M, CovForm I M (q + 2) y}
    (hS : ContMDiff I (I.prod 𝓘(ℝ, CovFormModel E (q + 2))) ∞ (covFormSection I M (q + 2) S))
    (hdiv : ∀ (y : M) (c : OrthonormalBasis (Fin (finrank ℝ E)) ℝ (TangentSpace I y))
      (t : Fin (q + 1) → TangentSpace I y),
      ∑ m, evalCov I M (q + 2) (S y) (Fin.cons (c m) (Fin.cons (c m) t)) = 0)
    (hanti : ∀ (y : M) (u a c : TangentSpace I y) (t : Fin q → TangentSpace I y),
      evalCov I M (q + 2) (S y) (Fin.cons u (Fin.cons a (Fin.cons c t))) =
        -evalCov I M (q + 2) (S y) (Fin.cons u (Fin.cons c (Fin.cons a t))))
    {ι : Type*} [Fintype ι] (x : M) (b : OrthonormalBasis ι ℝ (TangentSpace I x))
    (w a : TangentSpace I x) (t : Fin q → TangentSpace I x) :
    (∑ m, evalCov I M (q + 3) (covFormDeriv I M (q + 2) S x)
        (Fin.cons w (Fin.cons (b m) (Fin.cons (b m) (Fin.cons a t)))) = 0) ∧
    (∑ m, evalCov I M (q + 3) (covFormDeriv I M (q + 2) S x)
        (Fin.cons w (Fin.cons (b m) (Fin.cons a (Fin.cons (b m) t)))) = 0) := by
  have hmain : ∀ (a' : TangentSpace I x) (t' : Fin q → TangentSpace I x),
      ∑ m, evalCov I M (q + 3) (covFormDeriv I M (q + 2) S x)
        (Fin.cons w (Fin.cons (b m) (Fin.cons (b m) (Fin.cons a' t')))) = 0 := by
    intro a' t'
    obtain ⟨U, hU, hU_orth, hskew⟩ := exists_contMDiff_orthonormal_frame_near I M x
    obtain ⟨A, hA, rfl⟩ := exists_contMDiff_section_eq I E ∞ a'
    choose V hV hVx using fun j : Fin q ↦ exists_contMDiff_section_eq I E ∞ (t' j)
    have ht_eq : (fun j ↦ V j x) = t' := funext hVx
    rw [← ht_eq]
    let mk (X Y : Π y : M, TangentSpace I y) : Fin (q + 3) → Π y : M, TangentSpace I y :=
      Fin.cons (α := fun _ ↦ Π y : M, TangentSpace I y) X
        (Fin.cons (α := fun _ ↦ Π y : M, TangentSpace I y) Y
          (Fin.cons (α := fun _ ↦ Π y : M, TangentSpace I y) A (fun j y ↦ V j y)))
    have hmk_sm {X Y : Π y : M, TangentSpace I y} (hX : CMDiff ∞ (T% X))
        (hY : CMDiff ∞ (T% Y)) : ∀ i, CMDiff ∞ (T% (mk X Y i)) :=
      fun i ↦ Fin.cases hX (fun i₁ ↦ Fin.cases hY (fun i₂ ↦ Fin.cases hA
        (fun j ↦ hV j) i₂) i₁) i
    have hmk_at (X Y : Π y : M, TangentSpace I y) (y : M) :
        (fun i ↦ mk X Y i y) =
          Fin.cons (X y) (Fin.cons (Y y) (Fin.cons (A y) (fun j ↦ V j y))) := by
      ext i; refine Fin.cases rfl (fun i₁ ↦ Fin.cases rfl (fun i₂ ↦ Fin.cases rfl
        (fun _ ↦ rfl) i₂) i₁) i
    have h0_ev : (fun y ↦ ∑ m : Fin (finrank ℝ E),
        evalCov I M (q + 2) (S y) (fun i ↦ mk (U m) (U m) i y)) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hU_orth] with y hy
      have h := hdiv y (covFormOrthonormalBasis I M hy) (Fin.cons (A y) (fun j ↦ V j y))
      rw [← h]
      exact Finset.sum_congr rfl fun m _ ↦ by
        rw [hmk_at, covFormOrthonormalBasis_apply]
    have hmd_term (m : Fin (finrank ℝ E)) :
        MDifferentiableAt I 𝓘(ℝ)
          (fun y ↦ evalCov I M (q + 2) (S y) (fun i ↦ mk (U m) (U m) i y)) x :=
      ((contMDiff_covForm_iff I M (q + 2)).1 hS (mk (U m) (U m))
        (hmk_sm (hU m) (hU m)) x).mdifferentiableAt (by simp)
    have hmv : ∑ m : Fin (finrank ℝ E), mvfderiv I
        (fun y ↦ evalCov I M (q + 2) (S y) (fun i ↦ mk (U m) (U m) i y)) x w = 0 := by
      rw [← mvfderiv_finset_sum_apply I M Finset.univ (fun m _ ↦ hmd_term m) w,
        h0_ev.mvfderiv_eq, mvfderiv_const]; rfl
    have hexp (m : Fin (finrank ℝ E)) :
        mvfderiv I (fun y ↦ evalCov I M (q + 2) (S y) (fun i ↦ mk (U m) (U m) i y)) x w =
          evalCov I M (q + 3) (covFormDeriv I M (q + 2) S x)
            (Fin.cons w (Fin.cons (U m x) (Fin.cons (U m x) (Fin.cons (A x) (fun j ↦ V j x))))) +
          (evalCov I M (q + 2) (S x)
              (Fin.cons (∇ (U m) x w) (Fin.cons (U m x) (Fin.cons (A x) (fun j ↦ V j x)))) +
           evalCov I M (q + 2) (S x)
              (Fin.cons (U m x) (Fin.cons (∇ (U m) x w) (Fin.cons (A x) (fun j ↦ V j x))))) +
          evalCov I M (q + 2) (S x)
            (Fin.cons (U m x) (Fin.cons (U m x) (Fin.cons (∇ A x w) (fun j ↦ V j x)))) +
          ∑ j : Fin q, evalCov I M (q + 2) (S x)
            (Fin.cons (U m x) (Fin.cons (U m x)
              (Fin.cons (A x) (Function.update (fun k ↦ V k x) j (∇ (V j) x w))))) := by
      have h1 := evalCov_covFormDeriv_cons_apply_eq I M (q + 2) hS (mk (U m) (U m))
        (hmk_sm (hU m) (hU m)) x w
      rw [hmk_at (U m) (U m) x, sum_update_cons3 (evalCov I M (q + 2) (S x)) (U m x) (U m x)
        (A x) (fun j ↦ V j x) (fun s ↦ ∇ (mk (U m) (U m) s) x w)] at h1
      exact eq_add_of_eq_sub_four h1
    have hmv_sum : (∑ m : Fin (finrank ℝ E),
        mvfderiv I (fun y ↦ evalCov I M (q + 2) (S y) (fun i ↦ mk (U m) (U m) i y)) x w) = _ :=
      Finset.sum_congr rfl fun m _ ↦ hexp m
    rw [hmv_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib] at hmv
    let eU := covFormOrthonormalBasis I M hU_orth.self_of_nhds
    have hU0 (t'' : Fin (q + 1) → TangentSpace I x) :
        ∑ m : Fin (finrank ℝ E), evalCov I M (q + 2) (S x)
          (Fin.cons (U m x) (Fin.cons (U m x) t'')) = 0 := by
      have h := hdiv x eU t''
      rw [← h]
      exact Finset.sum_congr rfl fun m _ ↦ by rw [covFormOrthonormalBasis_apply]
    have hsum_j : ∑ m : Fin (finrank ℝ E), ∑ j : Fin q, evalCov I M (q + 2) (S x)
          (Fin.cons (U m x) (Fin.cons (U m x)
            (Fin.cons (A x) (Function.update (fun k ↦ V k x) j (∇ (V j) x w))))) = 0 := by
      rw [Finset.sum_comm]; exact Finset.sum_eq_zero fun j _ ↦ hU0 _
    let mkBilinS : LinearMap.BilinForm ℝ (TangentSpace I x) :=
      LinearMap.mk₂ ℝ (fun p' q' ↦ evalCov I M (q + 2) (S x)
          (Fin.cons p' (Fin.cons q' (Fin.cons (A x) (fun j ↦ V j x)))))
        (fun p₁ p₂ q' ↦ by
          have h := evalCov_update_add I M (q + 2) (S x) 0
            (Fin.cons p₁ (Fin.cons q' (Fin.cons (A x) (fun j ↦ V j x)))) p₁ p₂
          rw [update_cons_zero, update_cons_zero, update_cons_zero] at h; exact h)
        (fun r p' q' ↦ by
          have h := evalCov_update_smul I M (q + 2) (S x) 0
            (Fin.cons p' (Fin.cons q' (Fin.cons (A x) (fun j ↦ V j x)))) r p'
          rw [update_cons_zero, update_cons_zero] at h; exact h)
        (fun p' q₁ q₂ ↦ by
          have h := evalCov_update_add I M (q + 2) (S x) (Fin.succ 0)
            (Fin.cons p' (Fin.cons q₁ (Fin.cons (A x) (fun j ↦ V j x)))) q₁ q₂
          rw [update_cons_succ, update_cons_zero, update_cons_succ, update_cons_zero,
            update_cons_succ, update_cons_zero] at h; exact h)
        (fun r p' q' ↦ by
          have h := evalCov_update_smul I M (q + 2) (S x) (Fin.succ 0)
            (Fin.cons p' (Fin.cons q' (Fin.cons (A x) (fun j ↦ V j x)))) r q'
          rw [update_cons_succ, update_cons_zero, update_cons_succ, update_cons_zero] at h
          exact h)
    have hcancel :=
      sum_bilin_orthonormal_conn_eq_zero I M U hU_orth.self_of_nhds hskew mkBilinS w
    dsimp only [mkBilinS, LinearMap.mk₂_apply] at hcancel
    rw [hcancel, hU0 (Fin.cons (∇ A x w) (fun j ↦ V j x)), hsum_j,
      add_zero, add_zero, add_zero] at hmv
    let B : LinearMap.BilinForm ℝ (TangentSpace I x) :=
      LinearMap.mk₂ ℝ (fun p' q' ↦ evalCov I M (q + 3) (covFormDeriv I M (q + 2) S x)
          (Fin.cons w (Fin.cons p' (Fin.cons q' (Fin.cons (A x) (fun j ↦ V j x))))))
        (fun p₁ p₂ q' ↦ by
          have h := evalCov_update_add I M (q + 3) (covFormDeriv I M (q + 2) S x) (Fin.succ 0)
            (Fin.cons w (Fin.cons p₁ (Fin.cons q' (Fin.cons (A x) (fun j ↦ V j x))))) p₁ p₂
          rw [update_cons_succ, update_cons_zero, update_cons_succ, update_cons_zero,
            update_cons_succ, update_cons_zero] at h; exact h)
        (fun r p' q' ↦ by
          have h := evalCov_update_smul I M (q + 3) (covFormDeriv I M (q + 2) S x) (Fin.succ 0)
            (Fin.cons w (Fin.cons p' (Fin.cons q' (Fin.cons (A x) (fun j ↦ V j x))))) r p'
          rw [update_cons_succ, update_cons_zero, update_cons_succ, update_cons_zero] at h
          exact h)
        (fun p' q₁ q₂ ↦ by
          have h := evalCov_update_add I M (q + 3) (covFormDeriv I M (q + 2) S x)
            (Fin.succ (Fin.succ 0))
            (Fin.cons w (Fin.cons p' (Fin.cons q₁ (Fin.cons (A x) (fun j ↦ V j x))))) q₁ q₂
          rw [update_cons_succ, update_cons_succ, update_cons_zero,
            update_cons_succ, update_cons_succ, update_cons_zero,
            update_cons_succ, update_cons_succ, update_cons_zero] at h; exact h)
        (fun r p' q' ↦ by
          have h := evalCov_update_smul I M (q + 3) (covFormDeriv I M (q + 2) S x)
            (Fin.succ (Fin.succ 0))
            (Fin.cons w (Fin.cons p' (Fin.cons q' (Fin.cons (A x) (fun j ↦ V j x))))) r q'
          rw [update_cons_succ, update_cons_succ, update_cons_zero,
            update_cons_succ, update_cons_succ, update_cons_zero] at h; exact h)
    have htr : TauCeti.bilinFormTrace B = 0 := by
      rw [TauCeti.bilinFormTrace_eq_sum B eU, ← hmv]
      exact Finset.sum_congr rfl fun m _ ↦ by
        dsimp only [B, LinearMap.mk₂_apply, eU]
        rw [covFormOrthonormalBasis_apply]
    rw [TauCeti.bilinFormTrace_eq_sum B b] at htr; exact htr
  refine ⟨hmain a t, ?_⟩
  have hanti2 (v₁ v₂ : TangentSpace I x) :
      evalCov I M (q + 3) (covFormDeriv I M (q + 2) S x)
          (Fin.cons w (Fin.cons v₁ (Fin.cons a (Fin.cons v₂ t)))) =
        -evalCov I M (q + 3) (covFormDeriv I M (q + 2) S x)
          (Fin.cons w (Fin.cons v₁ (Fin.cons v₂ (Fin.cons a t)))) := by
    obtain ⟨V₁, hV₁, rfl⟩ := exists_contMDiff_section_eq I E ∞ v₁
    obtain ⟨A, hA, rfl⟩ := exists_contMDiff_section_eq I E ∞ a
    obtain ⟨V₂, hV₂, rfl⟩ := exists_contMDiff_section_eq I E ∞ v₂
    choose V hV hVx using fun j : Fin q ↦ exists_contMDiff_section_eq I E ∞ (t j)
    have ht_eq : (fun j ↦ V j x) = t := funext hVx
    rw [← ht_eq]
    let mk (X Y Z : Π y : M, TangentSpace I y) : Fin (q + 3) → Π y : M, TangentSpace I y :=
      Fin.cons (α := fun _ ↦ Π y : M, TangentSpace I y) X
        (Fin.cons (α := fun _ ↦ Π y : M, TangentSpace I y) Y
          (Fin.cons (α := fun _ ↦ Π y : M, TangentSpace I y) Z (fun j y ↦ V j y)))
    have hmk_sm {X Y Z : Π y : M, TangentSpace I y} (hX : CMDiff ∞ (T% X))
        (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) : ∀ i, CMDiff ∞ (T% (mk X Y Z i)) :=
      fun i ↦ Fin.cases hX (fun i₁ ↦ Fin.cases hY (fun i₂ ↦ Fin.cases hZ
        (fun j ↦ hV j) i₂) i₁) i
    have hmk_at (X Y Z : Π y : M, TangentSpace I y) (y : M) :
        (fun i ↦ mk X Y Z i y) =
          Fin.cons (X y) (Fin.cons (Y y) (Fin.cons (Z y) (fun j ↦ V j y))) := by
      ext i; refine Fin.cases rfl (fun i₁ ↦ Fin.cases rfl (fun i₂ ↦ Fin.cases rfl
        (fun _ ↦ rfl) i₂) i₁) i
    have hmd (X Y Z : Π y : M, TangentSpace I y) (hX : CMDiff ∞ (T% X))
        (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) :
        evalCov I M (q + 3) (covFormDeriv I M (q + 2) S x)
            (Fin.cons w (Fin.cons (X x) (Fin.cons (Y x) (Fin.cons (Z x) (fun j ↦ V j x))))) =
          mvfderiv I (fun y ↦ evalCov I M (q + 2) (S y) (fun i ↦ mk X Y Z i y)) x w -
            (evalCov I M (q + 2) (S x)
                (Fin.cons (∇ X x w) (Fin.cons (Y x) (Fin.cons (Z x) (fun j ↦ V j x)))) +
              (evalCov I M (q + 2) (S x)
                  (Fin.cons (X x) (Fin.cons (∇ Y x w) (Fin.cons (Z x) (fun j ↦ V j x)))) +
                (evalCov I M (q + 2) (S x)
                    (Fin.cons (X x) (Fin.cons (Y x) (Fin.cons (∇ Z x w) (fun j ↦ V j x)))) +
                  ∑ j : Fin q, evalCov I M (q + 2) (S x)
                    (Fin.cons (X x) (Fin.cons (Y x) (Fin.cons (Z x)
                      (Function.update (fun k ↦ V k x) j (∇ (V j) x w)))))))) := by
      have h1 := evalCov_covFormDeriv_cons_apply_eq I M (q + 2) hS (mk X Y Z) (hmk_sm hX hY hZ) x w
      rw [hmk_at X Y Z x, sum_update_cons3 (evalCov I M (q + 2) (S x)) (X x) (Y x) (Z x)
        (fun j ↦ V j x) (fun s ↦ ∇ (mk X Y Z s) x w)] at h1
      exact h1
    have h1 := hmd V₁ A V₂ hV₁ hA hV₂
    have h2 := hmd V₁ V₂ A hV₁ hV₂ hA
    have hfn : (fun y ↦ evalCov I M (q + 2) (S y) (fun i ↦ mk V₁ A V₂ i y)) =
        fun y ↦ -evalCov I M (q + 2) (S y) (fun i ↦ mk V₁ V₂ A i y) := funext fun y ↦ by
      rw [hmk_at, hmk_at]; exact hanti y (V₁ y) (A y) (V₂ y) (fun j ↦ V j y)
    have ha0 := hanti x (∇ V₁ x w) (A x) (V₂ x) (fun j ↦ V j x)
    have ha1 := hanti x (V₁ x) (∇ A x w) (V₂ x) (fun j ↦ V j x)
    have ha2 := hanti x (V₁ x) (A x) (∇ V₂ x w) (fun j ↦ V j x)
    have hatail : (∑ j : Fin q, evalCov I M (q + 2) (S x)
          (Fin.cons (V₁ x) (Fin.cons (A x) (Fin.cons (V₂ x)
            (Function.update (fun k ↦ V k x) j (∇ (V j) x w)))))) =
        -∑ j : Fin q, evalCov I M (q + 2) (S x)
          (Fin.cons (V₁ x) (Fin.cons (V₂ x) (Fin.cons (A x)
            (Function.update (fun k ↦ V k x) j (∇ (V j) x w))))) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ hanti x (V₁ x) (A x) (V₂ x) _
    rw [hfn, mvfderiv_fun_neg, _root_.neg_apply, ha0, ha1, ha2, hatail] at h1
    exact neg_of_eq_sub_four h1 h2
  have hneg : ∑ m, evalCov I M (q + 3) (covFormDeriv I M (q + 2) S x)
        (Fin.cons w (Fin.cons (b m) (Fin.cons a (Fin.cons (b m) t)))) =
      -∑ m, evalCov I M (q + 3) (covFormDeriv I M (q + 2) S x)
        (Fin.cons w (Fin.cons (b m) (Fin.cons (b m) (Fin.cons a t)))) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ hanti2 (b m) (b m)
  rw [hneg, hmain a t, neg_zero]

private theorem evalCov_secondCovariantDerivative_sub_swap (p : ℕ)
    {T : Π y : M, CovForm I M p y}
    (hT : ContMDiff I (I.prod 𝓘(ℝ, CovFormModel E p)) ∞ (covFormSection I M p T))
    (x : M) (u v : TangentSpace I x) (w : Fin (p + 1) → TangentSpace I x) :
    evalCov I M (p + 2) (covFormDeriv I M (p + 1) (covFormDeriv I M p T) x)
        (Fin.cons u (Fin.cons v w)) -
      evalCov I M (p + 2) (covFormDeriv I M (p + 1) (covFormDeriv I M p T) x)
        (Fin.cons v (Fin.cons u w)) =
    -∑ s : Fin (p + 1), evalCov I M p (T x)
      (Function.update w s (∇.curvatureTensor x u v (w s))) := by
  have hcurv : ∀ (c₁ c₂ : CovariantDerivative I (CovFormModel E p) (CovForm I M p))
      [ContMDiffCovariantDerivative c₁ ∞] [ContMDiffCovariantDerivative c₂ ∞],
      c₁ = c₂ → c₁.curvatureTensor x u v (T x) = c₂.curvatureTensor x u v (T x) := by
    intro c₁ c₂ _ _ heq; subst heq; rfl
  have hcomm := (covFormConn I M p).secondCovariantDerivative_sub_swap_of_isTorsionFree ∇
    ((isTorsionFree_iff_torsion_eq_zero ∇).2 (torsion_leviCivitaConnection_eq_zero I)) hT x u v
  have hev := congrArg (fun S : CovForm I M p x ↦ evalCov I M p S w) hcomm
  rw [evalCov_sub, ← covFormDeriv_covFormDeriv_eq_secondCovariantDerivative I M p hT x u v,
    ← covFormDeriv_covFormDeriv_eq_secondCovariantDerivative I M p hT x v u,
    ← evalCov_cons, ← evalCov_cons, ← evalCov_cons, ← evalCov_cons,
    hcurv _ _ (covFormConn_def I M p), evalCov_curvatureTensor_covFormConnOfCov] at hev
  exact hev

private theorem evalCov_covFormLaplacian_eq_sum {ι : Type*} [Fintype ι] (p : ℕ)
    {T : Π y : M, CovForm I M p y}
    (hT : ContMDiff I (I.prod 𝓘(ℝ, CovFormModel E p)) ∞ (covFormSection I M p T))
    (x : M) (b : OrthonormalBasis ι ℝ (TangentSpace I x))
    (w : Fin (p + 1) → TangentSpace I x) :
    evalCov I M p (covFormLaplacian I M p T x) w =
      ∑ m, evalCov I M (p + 2) (covFormDeriv I M (p + 1) (covFormDeriv I M p T) x)
        (Fin.cons (b m) (Fin.cons (b m) w)) := by
  have h := congrArg (fun S : CovForm I M p x ↦ evalCov I M p S w)
    (covFormLaplacian_eq_sum_covFormDeriv I M p hT x b)
  rw [evalCov_sum] at h
  exact h.trans (Finset.sum_congr rfl fun m _ ↦ by rw [evalCov_cons, evalCov_cons])

private theorem covFormDeriv_two_riemannTensorCLM_sub_swap (x : M)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x))
    (p q x0 x1 x2 x3 : TangentSpace I x) :
    evalCov I M 5 (covFormDeriv I M 4 (covFormDeriv I M 3 Rm) x) ![p, q, x0, x1, x2, x3] -
      evalCov I M 5 (covFormDeriv I M 4 (covFormDeriv I M 3 Rm) x) ![q, p, x0, x1, x2, x3] =
    -∑ u, (Rm x p q x0 (b u) * Rm x (b u) x1 x2 x3 +
           Rm x p q x1 (b u) * Rm x x0 (b u) x2 x3 +
           Rm x p q x2 (b u) * Rm x x0 x1 (b u) x3 +
           Rm x p q x3 (b u) * Rm x x0 x1 x2 (b u)) := by
  have hev := evalCov_secondCovariantDerivative_sub_swap I M 3
    (contMDiff_riemannTensorCLM I M) x p q ![x0, x1, x2, x3]
  have hexp (v : TangentSpace I x) :
      ∇.curvatureTensor x p q v = ∑ u, Rm x p q v (b u) • b u := by
    conv_lhs => rw [← b.sum_repr' (∇.curvatureTensor x p q v)]
    exact Finset.sum_congr rfl fun u _ ↦ by rw [riemannTensorCLM_apply, real_inner_comm]
  have hupd_sum (s : Fin 4) (v : TangentSpace I x) :
      evalCov I M 3 (Rm x) (Function.update ![x0, x1, x2, x3] s (∇.curvatureTensor x p q v)) =
        ∑ u, Rm x p q v (b u) *
          evalCov I M 3 (Rm x) (Function.update ![x0, x1, x2, x3] s (b u)) := by
    rw [hexp v]
    exact evalCov_update_finset_sum_smul I M Finset.univ 3 (Rm x) s ![x0, x1, x2, x3]
      (fun u ↦ Rm x p q v (b u)) b
  have hw0 : (![x0, x1, x2, x3] : Fin 4 → TangentSpace I x) 0 = x0 := rfl
  have hw1 : (![x0, x1, x2, x3] : Fin 4 → TangentSpace I x) 1 = x1 := rfl
  have hw2 : (![x0, x1, x2, x3] : Fin 4 → TangentSpace I x) 2 = x2 := rfl
  have hw3 : (![x0, x1, x2, x3] : Fin 4 → TangentSpace I x) 3 = x3 := rfl
  rw [Fin.sum_univ_four, hw0, hw1, hw2, hw3,
    hupd_sum 0 x0, hupd_sum 1 x1, hupd_sum 2 x2, hupd_sum 3 x3] at hev
  have hu0 (u : ι) : evalCov I M 3 (Rm x) (Function.update ![x0, x1, x2, x3] 0 (b u)) =
      Rm x (b u) x1 x2 x3 := by
    rw [show Function.update ![x0, x1, x2, x3] 0 (b u) = ![b u, x1, x2, x3] from
      funext fun i ↦ by fin_cases i <;> rfl, evalCov_three_vecCons]
  have hu1 (u : ι) : evalCov I M 3 (Rm x) (Function.update ![x0, x1, x2, x3] 1 (b u)) =
      Rm x x0 (b u) x2 x3 := by
    rw [show Function.update ![x0, x1, x2, x3] 1 (b u) = ![x0, b u, x2, x3] from
      funext fun i ↦ by fin_cases i <;> rfl, evalCov_three_vecCons]
  have hu2 (u : ι) : evalCov I M 3 (Rm x) (Function.update ![x0, x1, x2, x3] 2 (b u)) =
      Rm x x0 x1 (b u) x3 := by
    rw [show Function.update ![x0, x1, x2, x3] 2 (b u) = ![x0, x1, b u, x3] from
      funext fun i ↦ by fin_cases i <;> rfl, evalCov_three_vecCons]
  have hu3 (u : ι) : evalCov I M 3 (Rm x) (Function.update ![x0, x1, x2, x3] 3 (b u)) =
      Rm x x0 x1 x2 (b u) := by
    rw [show Function.update ![x0, x1, x2, x3] 3 (b u) = ![x0, x1, x2, b u] from
      funext fun i ↦ by fin_cases i <;> rfl, evalCov_three_vecCons]
  have hs0 : (∑ u, Rm x p q x0 (b u) *
      evalCov I M 3 (Rm x) (Function.update ![x0, x1, x2, x3] 0 (b u))) =
      ∑ u, Rm x p q x0 (b u) * Rm x (b u) x1 x2 x3 :=
    Finset.sum_congr rfl fun u _ ↦ by rw [hu0]
  have hs1 : (∑ u, Rm x p q x1 (b u) *
      evalCov I M 3 (Rm x) (Function.update ![x0, x1, x2, x3] 1 (b u))) =
      ∑ u, Rm x p q x1 (b u) * Rm x x0 (b u) x2 x3 :=
    Finset.sum_congr rfl fun u _ ↦ by rw [hu1]
  have hs2 : (∑ u, Rm x p q x2 (b u) *
      evalCov I M 3 (Rm x) (Function.update ![x0, x1, x2, x3] 2 (b u))) =
      ∑ u, Rm x p q x2 (b u) * Rm x x0 x1 (b u) x3 :=
    Finset.sum_congr rfl fun u _ ↦ by rw [hu2]
  have hs3 : (∑ u, Rm x p q x3 (b u) *
      evalCov I M 3 (Rm x) (Function.update ![x0, x1, x2, x3] 3 (b u))) =
      ∑ u, Rm x p q x3 (b u) * Rm x x0 x1 x2 (b u) :=
    Finset.sum_congr rfl fun u _ ↦ by rw [hu3]
  have hc (r s : TangentSpace I x) :
      Fin.cons r (Fin.cons s ![x0, x1, x2, x3]) = ![r, s, x0, x1, x2, x3] :=
    funext fun i ↦ by fin_cases i <;> rfl
  rw [hc p q, hc q p, hs0, hs1, hs2, hs3,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib] at hev
  exact hev

private theorem covFormDeriv_two_riemannTensorCLM_cyclic_eq_zero (x : M)
    (w u₀ u₁ u₂ v₀ v₁ : TangentSpace I x) :
    evalCov I M 5 (covFormDeriv I M 4 (covFormDeriv I M 3 Rm) x) ![w, u₀, u₁, u₂, v₀, v₁] +
      evalCov I M 5 (covFormDeriv I M 4 (covFormDeriv I M 3 Rm) x) ![w, u₁, u₂, u₀, v₀, v₁] +
      evalCov I M 5 (covFormDeriv I M 4 (covFormDeriv I M 3 Rm) x)
        ![w, u₂, u₀, u₁, v₀, v₁] = 0 := by
  have hc := covFormDeriv_cyclic_of_cyclic I M 2
    (contMDiff_covFormDeriv I M 3 (contMDiff_riemannTensorCLM I M))
    (fun y p₀ p₁ p₂ t ↦ by
      have h := covFormDeriv_riemannTensorCLM_cyclic_eq_zero I M y p₀ p₁ p₂ (t 0) (t 1)
      have hc0 : Fin.cons p₀ (Fin.cons p₁ (Fin.cons p₂ t)) = ![p₀, p₁, p₂, t 0, t 1] :=
        funext fun i ↦ by fin_cases i <;> rfl
      have hc1 : Fin.cons p₁ (Fin.cons p₂ (Fin.cons p₀ t)) = ![p₁, p₂, p₀, t 0, t 1] :=
        funext fun i ↦ by fin_cases i <;> rfl
      have hc2 : Fin.cons p₂ (Fin.cons p₀ (Fin.cons p₁ t)) = ![p₂, p₀, p₁, t 0, t 1] :=
        funext fun i ↦ by fin_cases i <;> rfl
      rw [hc0, hc1, hc2]
      exact h) x w u₀ u₁ u₂ ![v₀, v₁]
  have hv (p₀ p₁ p₂ : TangentSpace I x) :
      Fin.cons w (Fin.cons p₀ (Fin.cons p₁ (Fin.cons p₂ ![v₀, v₁]))) =
        ![w, p₀, p₁, p₂, v₀, v₁] :=
    funext fun i ↦ by fin_cases i <;> rfl
  rw [hv u₀ u₁ u₂, hv u₁ u₂ u₀, hv u₂ u₀ u₁] at hc
  exact hc

private theorem sum_covFormDeriv_two_riemannTensorCLM_eq_zero
    (hharm : HasHarmonicCurvature I M) (x : M)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x))
    (w a' d e : TangentSpace I x) :
    (∑ m, evalCov I M 5 (covFormDeriv I M 4 (covFormDeriv I M 3 Rm) x)
        ![w, b m, b m, a', d, e] = 0) ∧
    (∑ m, evalCov I M 5 (covFormDeriv I M 4 (covFormDeriv I M 3 Rm) x)
        ![w, b m, a', b m, d, e] = 0) := by
  have hd := sum_covFormDeriv_eq_zero_of_div_eq_zero I M 2
    (contMDiff_covFormDeriv I M 3 (contMDiff_riemannTensorCLM I M))
    (fun y c t ↦ by
      rw [← (hasHarmonicCurvature_iff_forall_basis (I := I) (M := M)).mp hharm y c
        (t 0) (t 1) (t 2)]
      exact Finset.sum_congr rfl fun m _ ↦ by
        rw [evalCov_covFormDeriv_riemannTensorCLM]
        rfl)
    (fun y u p₀ p₁ t ↦ by
      have hc1 : Fin.cons u (Fin.cons p₀ (Fin.cons p₁ t)) = ![u, p₀, p₁, t 0, t 1] :=
        funext fun i ↦ by fin_cases i <;> rfl
      have hc2 : Fin.cons u (Fin.cons p₁ (Fin.cons p₀ t)) = ![u, p₁, p₀, t 0, t 1] :=
        funext fun i ↦ by fin_cases i <;> rfl
      rw [hc1, hc2, evalCov_covFormDeriv_riemannTensorCLM, evalCov_covFormDeriv_riemannTensorCLM]
      dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
      rw [∇.derivCurvatureTensor_antisymm ∇ y u p₀ p₁, LinearMap.neg_apply, inner_neg_left])
    x b w a' ![d, e]
  have hv (p₀ p₁ p₂ : TangentSpace I x) :
      Fin.cons w (Fin.cons p₀ (Fin.cons p₁ (Fin.cons p₂ ![d, e]))) =
        ![w, p₀, p₁, p₂, d, e] :=
    funext fun i ↦ by fin_cases i <;> rfl
  refine ⟨?_, ?_⟩
  · rw [← hd.1]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [hv]
  · rw [← hd.2]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [hv]

/-- **Pointwise Lichnerowicz curvature Laplacian formula on harmonic-curvature manifolds**:
on any smooth Hausdorff Riemannian manifold with `HasHarmonicCurvature I M`, the analyst's
connection Laplacian `Δ Rm = covFormLaplacian I M 3 (riemannTensorCLM I M)` satisfies the
eight-term quadratic curvature identity. -/
theorem covFormLaplacian_riemannTensorCLM_of_hasHarmonicCurvature
    (hharm : HasHarmonicCurvature I M) (x : M)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x))
    (a c d e : TangentSpace I x) :
    covFormLaplacian I M 3 (riemannTensorCLM I M) x a c d e =
      ∑ m, ∑ u,
        (riemannTensorCLM I M x (b m) a c (b u) * riemannTensorCLM I M x (b u) (b m) d e +
         riemannTensorCLM I M x (b m) a (b m) (b u) * riemannTensorCLM I M x c (b u) d e +
         riemannTensorCLM I M x (b m) a d (b u) * riemannTensorCLM I M x c (b m) (b u) e +
         riemannTensorCLM I M x (b m) a e (b u) * riemannTensorCLM I M x c (b m) d (b u) +
         riemannTensorCLM I M x (b m) c (b m) (b u) * riemannTensorCLM I M x (b u) a d e +
         riemannTensorCLM I M x (b m) c a (b u) * riemannTensorCLM I M x (b m) (b u) d e +
         riemannTensorCLM I M x (b m) c d (b u) * riemannTensorCLM I M x (b m) a (b u) e +
         riemannTensorCLM I M x (b m) c e (b u) * riemannTensorCLM I M x (b m) a d (b u)) := by
  have hlap : covFormLaplacian I M 3 Rm x a c d e =
      ∑ m, evalCov I M 5 (covFormDeriv I M 4 (covFormDeriv I M 3 Rm) x)
        ![b m, b m, a, c, d, e] := by
    have hev := evalCov_covFormLaplacian_eq_sum I M 3
      (contMDiff_riemannTensorCLM I M) x b ![a, c, d, e]
    rw [evalCov_three_vecCons] at hev
    exact hev.trans (Finset.sum_congr rfl fun m _ ↦ by
      rw [show Fin.cons (b m) (Fin.cons (b m) ![a, c, d, e]) = ![b m, b m, a, c, d, e] from
        funext fun i ↦ by fin_cases i <;> rfl])
  have hd1 := (sum_covFormDeriv_two_riemannTensorCLM_eq_zero I M hharm x b c a d e).1
  have hd4 := (sum_covFormDeriv_two_riemannTensorCLM_eq_zero I M hharm x b a c d e).2
  have hbi : ∑ m, evalCov I M 5 (covFormDeriv I M 4 (covFormDeriv I M 3 Rm) x)
        ![b m, b m, a, c, d, e] =
      -(∑ m, evalCov I M 5 (covFormDeriv I M 4 (covFormDeriv I M 3 Rm) x)
          ![b m, a, c, b m, d, e]) -
        ∑ m, evalCov I M 5 (covFormDeriv I M 4 (covFormDeriv I M 3 Rm) x)
          ![b m, c, b m, a, d, e] := by
    have h0 : ∑ m, (evalCov I M 5 (covFormDeriv I M 4 (covFormDeriv I M 3 Rm) x)
          ![b m, b m, a, c, d, e] +
        evalCov I M 5 (covFormDeriv I M 4 (covFormDeriv I M 3 Rm) x)
          ![b m, a, c, b m, d, e] +
        evalCov I M 5 (covFormDeriv I M 4 (covFormDeriv I M 3 Rm) x)
          ![b m, c, b m, a, d, e]) = 0 :=
      Finset.sum_eq_zero fun m _ ↦
        covFormDeriv_two_riemannTensorCLM_cyclic_eq_zero I M x (b m) (b m) a c d e
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h0
    exact eq_neg_sub_of_add_add_eq_zero h0
  have hsub1 : -(∑ m, evalCov I M 5 (covFormDeriv I M 4 (covFormDeriv I M 3 Rm) x)
        ![b m, a, c, b m, d, e]) =
      ∑ m, ∑ u, (Rm x (b m) a c (b u) * Rm x (b u) (b m) d e +
        Rm x (b m) a (b m) (b u) * Rm x c (b u) d e +
        Rm x (b m) a d (b u) * Rm x c (b m) (b u) e +
        Rm x (b m) a e (b u) * Rm x c (b m) d (b u)) := by
    have h : ∑ m, (evalCov I M 5 (covFormDeriv I M 4 (covFormDeriv I M 3 Rm) x)
          ![b m, a, c, b m, d, e] -
        evalCov I M 5 (covFormDeriv I M 4 (covFormDeriv I M 3 Rm) x)
          ![a, b m, c, b m, d, e]) = _ :=
      Finset.sum_congr rfl fun m _ ↦
        covFormDeriv_two_riemannTensorCLM_sub_swap I M x b (b m) a c (b m) d e
    rw [Finset.sum_sub_distrib, hd4, sub_zero, Finset.sum_neg_distrib] at h
    rw [h, neg_neg]
  have hsub2 : -(∑ m, evalCov I M 5 (covFormDeriv I M 4 (covFormDeriv I M 3 Rm) x)
        ![b m, c, b m, a, d, e]) =
      ∑ m, ∑ u, (Rm x (b m) c (b m) (b u) * Rm x (b u) a d e +
        Rm x (b m) c a (b u) * Rm x (b m) (b u) d e +
        Rm x (b m) c d (b u) * Rm x (b m) a (b u) e +
        Rm x (b m) c e (b u) * Rm x (b m) a d (b u)) := by
    have h : ∑ m, (evalCov I M 5 (covFormDeriv I M 4 (covFormDeriv I M 3 Rm) x)
          ![b m, c, b m, a, d, e] -
        evalCov I M 5 (covFormDeriv I M 4 (covFormDeriv I M 3 Rm) x)
          ![c, b m, b m, a, d, e]) = _ :=
      Finset.sum_congr rfl fun m _ ↦
        covFormDeriv_two_riemannTensorCLM_sub_swap I M x b (b m) c (b m) a d e
    rw [Finset.sum_sub_distrib, hd1, sub_zero, Finset.sum_neg_distrib] at h
    rw [h, neg_neg]
  refine (eq_add_of_sub hlap hbi hsub1 hsub2).trans ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun m _ ↦ by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ ↦ by ring

private theorem sum6_eight_add {κ : Type*} [Fintype κ]
    (f₁ f₂ f₃ f₄ f₅ f₆ f₇ f₈ : κ → κ → κ → κ → κ → κ → ℝ) :
    (∑ i, ∑ j, ∑ k, ∑ l, ∑ m, ∑ u,
      (f₁ i j k l m u + f₂ i j k l m u + f₃ i j k l m u + f₄ i j k l m u +
       f₅ i j k l m u + f₆ i j k l m u + f₇ i j k l m u + f₈ i j k l m u)) =
    (∑ i, ∑ j, ∑ k, ∑ l, ∑ m, ∑ u, f₁ i j k l m u) +
    (∑ i, ∑ j, ∑ k, ∑ l, ∑ m, ∑ u, f₂ i j k l m u) +
    (∑ i, ∑ j, ∑ k, ∑ l, ∑ m, ∑ u, f₃ i j k l m u) +
    (∑ i, ∑ j, ∑ k, ∑ l, ∑ m, ∑ u, f₄ i j k l m u) +
    (∑ i, ∑ j, ∑ k, ∑ l, ∑ m, ∑ u, f₅ i j k l m u) +
    (∑ i, ∑ j, ∑ k, ∑ l, ∑ m, ∑ u, f₆ i j k l m u) +
    (∑ i, ∑ j, ∑ k, ∑ l, ∑ m, ∑ u, f₇ i j k l m u) +
    (∑ i, ∑ j, ∑ k, ∑ l, ∑ m, ∑ u, f₈ i j k l m u) := by
  simp only [Finset.sum_add_distrib]

private theorem einstein_sum_eight_terms_eq {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (R : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ)
    (hR1 : ∀ u v w z, R u v w z = -R v u w z) (hR2 : ∀ u v w z, R u v w z = -R u v z w)
    (hRswap : ∀ u v w z, R u v w z = R w z u v)
    (hRcyc : ∀ u v w z, R u v w z + R v w u z + R w u v z = 0)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ W)) ℝ W) (n c : ℝ)
    (hric_val : ∀ a u : Fin (Module.finrank ℝ W),
      ∑ m, R (b m) (b a) (b m) (b u) = -(n - 1) * c * (if a = u then 1 else 0)) :
    ∑ i, ∑ j, ∑ k, ∑ l, ∑ m, ∑ u,
      (R (b m) (b i) (b j) (b u) * R (b u) (b m) (b k) (b l) +
       R (b m) (b i) (b m) (b u) * R (b j) (b u) (b k) (b l) +
       R (b m) (b i) (b k) (b u) * R (b j) (b m) (b u) (b l) +
       R (b m) (b i) (b l) (b u) * R (b j) (b m) (b k) (b u) +
       R (b m) (b j) (b m) (b u) * R (b u) (b i) (b k) (b l) +
       R (b m) (b j) (b i) (b u) * R (b m) (b u) (b k) (b l) +
       R (b m) (b j) (b k) (b u) * R (b m) (b i) (b u) (b l) +
       R (b m) (b j) (b l) (b u) * R (b m) (b i) (b k) (b u)) *
        R (b i) (b j) (b k) (b l) =
    LinearMap.BilinForm.quadCubicA R + 4 * LinearMap.BilinForm.quadCubicB R +
      2 * (n - 1) * c * LinearMap.BilinForm.quadHilbertSchmidtNormSq R := by
  classical
  have h1_6 : (∑ i, ∑ j, ∑ k, ∑ l, ∑ m, ∑ u,
        R (b m) (b i) (b j) (b u) * R (b u) (b m) (b k) (b l) * R (b i) (b j) (b k) (b l)) +
      (∑ i, ∑ j, ∑ k, ∑ l, ∑ m, ∑ u,
        R (b m) (b j) (b i) (b u) * R (b m) (b u) (b k) (b l) * R (b i) (b j) (b k) (b l)) =
      LinearMap.BilinForm.quadCubicA R := by
    have h6eq1 : ∑ i, ∑ j, ∑ k, ∑ l, ∑ m, ∑ u,
          R (b m) (b j) (b i) (b u) * R (b m) (b u) (b k) (b l) * R (b i) (b j) (b k) (b l) =
        ∑ i, ∑ j, ∑ k, ∑ l, ∑ m, ∑ u,
          R (b m) (b i) (b j) (b u) * R (b u) (b m) (b k) (b l) * R (b i) (b j) (b k) (b l) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦
        Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦
        Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun u _ ↦ by
          rw [hR1 (b i) (b j), hR1 (b m) (b u)]; ring
    have hp := LinearMap.BilinForm.sum_lichnerowicz_pair2 R hR1 hRswap hRcyc b
    have hord : ∑ i, ∑ j, ∑ k, ∑ l, ∑ m, ∑ u,
          R (b m) (b i) (b j) (b u) * R (b u) (b m) (b k) (b l) * R (b i) (b j) (b k) (b l) =
        ∑ i, ∑ j, ∑ k, ∑ l, ∑ m, ∑ u,
          R (b i) (b j) (b k) (b l) * R (b m) (b i) (b j) (b u) * R (b u) (b m) (b k) (b l) :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith
  have h2_5 : (∑ i, ∑ j, ∑ k, ∑ l, ∑ m, ∑ u,
        R (b m) (b i) (b m) (b u) * R (b j) (b u) (b k) (b l) * R (b i) (b j) (b k) (b l)) +
      (∑ i, ∑ j, ∑ k, ∑ l, ∑ m, ∑ u,
        R (b m) (b j) (b m) (b u) * R (b u) (b i) (b k) (b l) * R (b i) (b j) (b k) (b l)) =
      2 * (n - 1) * c * LinearMap.BilinForm.quadHilbertSchmidtNormSq R := by
    have h2' : ∑ i, ∑ j, ∑ k, ∑ l, ∑ m, ∑ u,
          R (b m) (b i) (b m) (b u) * R (b j) (b u) (b k) (b l) * R (b i) (b j) (b k) (b l) =
        (n - 1) * c * LinearMap.BilinForm.quadHilbertSchmidtNormSq R := by
      rw [LinearMap.BilinForm.quadHilbertSchmidtNormSq_eq_sum R b, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finset.sum_comm]
      have hpull : ∑ u, ∑ m, R (b m) (b i) (b m) (b u) * R (b j) (b u) (b k) (b l) *
            R (b i) (b j) (b k) (b l) =
          ∑ u, (∑ m, R (b m) (b i) (b m) (b u)) *
            (R (b j) (b u) (b k) (b l) * R (b i) (b j) (b k) (b l)) :=
        Finset.sum_congr rfl fun u _ ↦ by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun m _ ↦ by ring
      rw [hpull]; simp_rw [hric_val, mul_assoc, ← Finset.mul_sum]
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      rw [hR1 (b j) (b i)]; ring
    have h5' : ∑ i, ∑ j, ∑ k, ∑ l, ∑ m, ∑ u,
          R (b m) (b j) (b m) (b u) * R (b u) (b i) (b k) (b l) * R (b i) (b j) (b k) (b l) =
        (n - 1) * c * LinearMap.BilinForm.quadHilbertSchmidtNormSq R := by
      rw [← h2', Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦
        Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦
        Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun u _ ↦ by
          rw [hR1 (b u) (b i), hR1 (b i) (b j)]; ring
    linarith
  have h3_eq : ∑ i, ∑ j, ∑ k, ∑ l, ∑ m, ∑ u,
        R (b m) (b i) (b k) (b u) * R (b j) (b m) (b u) (b l) * R (b i) (b j) (b k) (b l) =
      LinearMap.BilinForm.quadCubicB R := by
    rw [← LinearMap.BilinForm.sum_lichnerowicz_pair3 R hR1 hR2 b]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have h4_eq : ∑ i, ∑ j, ∑ k, ∑ l, ∑ m, ∑ u,
        R (b m) (b i) (b l) (b u) * R (b j) (b m) (b k) (b u) * R (b i) (b j) (b k) (b l) =
      LinearMap.BilinForm.quadCubicB R := by
    rw [← h3_eq]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦
      Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun u _ ↦ by
        rw [hR2 (b i) (b j) (b k) (b l), hR2 (b j) (b m) (b k) (b u)]; ring
  have h7_eq : ∑ i, ∑ j, ∑ k, ∑ l, ∑ m, ∑ u,
        R (b m) (b j) (b k) (b u) * R (b m) (b i) (b u) (b l) * R (b i) (b j) (b k) (b l) =
      LinearMap.BilinForm.quadCubicB R := by
    rw [← h3_eq, Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦
      Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun u _ ↦ by
        rw [hR1 (b i) (b j), hR1 (b m) (b i)]; ring
  have h8_eq : ∑ i, ∑ j, ∑ k, ∑ l, ∑ m, ∑ u,
        R (b m) (b j) (b l) (b u) * R (b m) (b i) (b k) (b u) * R (b i) (b j) (b k) (b l) =
      LinearMap.BilinForm.quadCubicB R := by
    rw [← h4_eq, Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦
      Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun u _ ↦ by
        rw [hR1 (b i) (b j), hR1 (b m) (b i)]; ring
  have hdist :
      (∑ i, ∑ j, ∑ k, ∑ l, ∑ m, ∑ u,
        (R (b m) (b i) (b j) (b u) * R (b u) (b m) (b k) (b l) +
         R (b m) (b i) (b m) (b u) * R (b j) (b u) (b k) (b l) +
         R (b m) (b i) (b k) (b u) * R (b j) (b m) (b u) (b l) +
         R (b m) (b i) (b l) (b u) * R (b j) (b m) (b k) (b u) +
         R (b m) (b j) (b m) (b u) * R (b u) (b i) (b k) (b l) +
         R (b m) (b j) (b i) (b u) * R (b m) (b u) (b k) (b l) +
         R (b m) (b j) (b k) (b u) * R (b m) (b i) (b u) (b l) +
         R (b m) (b j) (b l) (b u) * R (b m) (b i) (b k) (b u)) *
          R (b i) (b j) (b k) (b l)) =
      ∑ i, ∑ j, ∑ k, ∑ l, ∑ m, ∑ u,
        (R (b m) (b i) (b j) (b u) * R (b u) (b m) (b k) (b l) * R (b i) (b j) (b k) (b l) +
         R (b m) (b i) (b m) (b u) * R (b j) (b u) (b k) (b l) * R (b i) (b j) (b k) (b l) +
         R (b m) (b i) (b k) (b u) * R (b j) (b m) (b u) (b l) * R (b i) (b j) (b k) (b l) +
         R (b m) (b i) (b l) (b u) * R (b j) (b m) (b k) (b u) * R (b i) (b j) (b k) (b l) +
         R (b m) (b j) (b m) (b u) * R (b u) (b i) (b k) (b l) * R (b i) (b j) (b k) (b l) +
         R (b m) (b j) (b i) (b u) * R (b m) (b u) (b k) (b l) * R (b i) (b j) (b k) (b l) +
         R (b m) (b j) (b k) (b u) * R (b m) (b i) (b u) (b l) * R (b i) (b j) (b k) (b l) +
         R (b m) (b j) (b l) (b u) * R (b m) (b i) (b k) (b u) * R (b i) (b j) (b k) (b l)) :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hdist, sum6_eight_add]
  linarith

/-- **Einstein curvature-Laplacian pairing identity in terms of the Weyl tensor**:
on any smooth Hausdorff Einstein Riemannian manifold of dimension `n ≥ 3`,
`⟪Δ Rm_x, Rm_x⟫ = A(W_x) + 4 B(W_x) + 2(n - 1) c ‖W_x‖_HS²` with `c = Scal(x) / (n (n - 1))`. -/
theorem covFormInner_covFormLaplacian_riemannTensorCLM_of_isEinstein
    (hdim : 3 ≤ Module.finrank ℝ E) (heinst : (leviCivitaConnection I M).IsEinstein) (x : M) :
    let n : ℝ := (Module.finrank ℝ E : ℝ)
    let c : ℝ := (leviCivitaConnection I M).scalarCurvature x / (n * (n - 1))
    covFormInner I M 3 (covFormLaplacian I M 3 (riemannTensorCLM I M) x)
        (riemannTensorCLM I M x) =
      LinearMap.BilinForm.quadCubicA ((leviCivitaConnection I M).weylTensor x) +
        4 * LinearMap.BilinForm.quadCubicB ((leviCivitaConnection I M).weylTensor x) +
        2 * (n - 1) * c *
          LinearMap.BilinForm.quadHilbertSchmidtNormSq
            ((leviCivitaConnection I M).weylTensor x) := by
  intro n c
  classical
  have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have ht := torsion_leviCivitaConnection_eq_zero (I := I) (M := M)
  have hharm := hasHarmonicCurvature_of_isEinstein I M (by omega) heinst
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  let R := ∇.riemannCurvatureTensor x
  have hR_eq (u v w z : TangentSpace I x) : Rm x u v w z = R u v w z := by
    rw [riemannTensorCLM_apply, riemannCurvatureTensor_apply]
  have hR1 : ∀ u v w z, R u v w z = -R v u w z := ∇.riemannCurvatureTensor_antisymm_first x
  have hR2 : ∀ u v w z, R u v w z = -R u v z w :=
    IsMetricCompatible.riemannCurvatureTensor_antisymm_last ∇ hmc x
  have hRswap : ∀ u v w z, R u v w z = R w z u v :=
    IsMetricCompatible.riemannCurvatureTensor_swap_pairs ∇ hmc ht x
  have hRcyc : ∀ u v w z, R u v w z + R v w u z + R w u v z = 0 :=
    ∇.riemannCurvatureTensor_cyclic_eq_zero ht x
  have hdim_tx : Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ E :=
    TauCeti.finrank_tangentSpace (I := I) x
  have hn_r : (3 : ℝ) ≤ n := by dsimp only [n]; exact_mod_cast hdim
  have hric_val (a u : Fin (Module.finrank ℝ (TangentSpace I x))) :
      ∑ m, R (b m) (b a) (b m) (b u) = -(n - 1) * c * (if a = u then 1 else 0) := by
    have hric : ∇.ricciTensor x (b a) (b u) = (n - 1) * c * (if a = u then 1 else 0) := by
      have he := (∇.isEinsteinAt_iff_ricciTensor_eq_scalarCurvature_div_smul x).mp
        (heinst.isEinsteinAt x)
      have hval := congrArg (fun B : LinearMap.BilinForm ℝ (TangentSpace I x) ↦ B (b a) (b u)) he
      simp only [LinearMap.smul_apply, innerₗ_apply_apply, smul_eq_mul,
        orthonormal_iff_ite.mp b.orthonormal, hdim_tx] at hval
      have hn1 : n - 1 ≠ 0 := by linarith
      have hsc : ∇.scalarCurvature x / (Module.finrank ℝ E : ℝ) = (n - 1) * c := by
        dsimp only [c]
        change ∇.scalarCurvature x / n = (n - 1) * (∇.scalarCurvature x / (n * (n - 1)))
        calc ∇.scalarCurvature x / n
            = (∇.scalarCurvature x * (n - 1)) / (n * (n - 1)) :=
              (mul_div_mul_right _ _ hn1).symm
          _ = (n - 1) * (∇.scalarCurvature x / (n * (n - 1))) := by ring
      rw [hval, hsc]
    have hsum : ∑ m, R (b m) (b a) (b m) (b u) = -∇.ricciTensor x (b a) (b u) := by
      rw [∇.ricciTensor_eq_sum_riemannCurvatureTensor x b, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun m _ ↦ hR2 (b m) (b a) (b m) (b u)
    rw [hsum, hric]; ring
  have hinner_eq : covFormInner I M 3 (covFormLaplacian I M 3 Rm x) (Rm x) =
      ∑ i, ∑ j, ∑ k, ∑ l, covFormLaplacian I M 3 Rm x (b i) (b j) (b k) (b l) *
        R (b i) (b j) (b k) (b l) := by
    rw [covFormInner_succ_eq_sum I M 2 b]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [covFormInner_succ_eq_sum I M 1 b]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [covFormInner_succ_eq_sum I M 0 b]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [covFormInner_zero_eq_sum I M b]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [hR_eq]
  rw [hinner_eq]
  have hlap_eq (i j k l) : covFormLaplacian I M 3 Rm x (b i) (b j) (b k) (b l) = _ :=
    covFormLaplacian_riemannTensorCLM_of_hasHarmonicCurvature I M hharm x b (b i) (b j) (b k) (b l)
  simp_rw [hlap_eq, hR_eq, Finset.sum_mul]
  rw [einstein_sum_eight_terms_eq R hR1 hR2 hRswap hRcyc b n c hric_val]
  have hdecomp : R = ∇.weylTensor x +
      (c / 2) • kulkarniNomizu (innerₗ (TangentSpace I x)) (innerₗ (TangentSpace I x)) := by
    have hdec := ∇.riemannCurvatureTensor_eq_weyl_add_tracelessRicci_add_scalar x
      (by rw [hdim_tx]; exact hdim)
    have htr0 : ∇.tracelessRicciTensor x = 0 := (∇.isEinsteinAt_iff x).mp (heinst.isEinsteinAt x)
    have hcoef : ∇.scalarCurvature x /
        (2 * (Module.finrank ℝ (TangentSpace I x) : ℝ) *
          ((Module.finrank ℝ (TangentSpace I x) : ℝ) - 1)) = c / 2 := by
      rw [hdim_tx]
      dsimp only [c, n]
      rw [div_div]
      congr 1
      ring
    simpa only [R, htr0, map_zero, LinearMap.zero_apply, smul_zero, add_zero, hcoef] using hdec
  rw [hdecomp]
  have hshift := quadCubicA_add_four_mul_quadCubicB_add_normSq_of_trace_free (∇.weylTensor x)
    (∇.weylTensor_antisymm_first x) (IsMetricCompatible.weylTensor_antisymm_last ∇ hmc x)
    (IsMetricCompatible.weylTensor_swap_pairs ∇ hmc ht x)
    (IsMetricCompatible.weylTensor_cyclic_eq_zero ∇ hmc ht x)
    (∇.sum_weylTensor_eq_zero x (by rw [hdim_tx]; omega) b) c
  simpa only [hdim_tx] using hshift

/-- The Levi-Civita connection has parallel curvature (`∇ R = 0`) if and only if the covariant
derivative `covFormDeriv I M 3 (riemannTensorCLM I M)` of the `(0, 4)`-Riemann tensor vanishes
at every point. -/
theorem hasParallelCurvature_iff_covFormDeriv_riemannTensorCLM_eq_zero :
    (leviCivitaConnection I M).HasParallelCurvature ↔
      ∀ x : M, covFormDeriv I M 3 (riemannTensorCLM I M) x = 0 := by
  rw [∇.hasParallelCurvature_iff]
  refine ⟨fun h x ↦ covForm_ext I M 4 fun v ↦ ?_, fun h x ↦ ?_⟩
  · rw [evalCov_zero_tensor, evalCov_covFormDeriv_riemannTensorCLM, h x]
    simp only [LinearMap.zero_apply, inner_zero_left]
  · ext u a c d
    refine (inner_self_eq_zero (𝕜 := ℝ)).mp ?_
    have hv := evalCov_covFormDeriv_riemannTensorCLM I M x
      ![u, a, c, d, ∇.derivCurvatureTensor ∇ x u a c d]
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue] at hv
    rw [← hv, h x, evalCov_zero_tensor]

/-- If `covFormDeriv I M 3 (riemannTensorCLM I M)` vanishes everywhere on `M`, then the
Levi-Civita connection has parallel curvature. -/
theorem hasParallelCurvature_of_covFormDeriv_riemannTensorCLM_eq_zero
    (h : ∀ x : M, covFormDeriv I M 3 (riemannTensorCLM I M) x = 0) :
    (leviCivitaConnection I M).HasParallelCurvature :=
  (hasParallelCurvature_iff_covFormDeriv_riemannTensorCLM_eq_zero I M).mpr h

private theorem continuous_covFormNormSq_covFormDeriv (p : ℕ) {T : Π x : M, CovForm I M p x}
    (hT : ContMDiff I (I.prod 𝓘(ℝ, CovFormModel E p)) ∞ (covFormSection I M p T)) :
    Continuous (fun y ↦ covFormNormSq I M (p + 1) (covFormDeriv I M p T y)) := by
  let _ : IsContinuousRiemannianBundle E (fun y : M ↦ TangentSpace I y) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
      (F := E) (V := fun y : M ↦ TangentSpace I y)
  exact (contMDiff_covFormNormSq I M (p + 1) (contMDiff_covFormDeriv I M p hT)).continuous

/-- **Closed-manifold integral Bochner vanishing theorem for `Rm`**: on any compact, boundaryless,
Hausdorff smooth Riemannian manifold, if `⟪Δ Rm_x, Rm_x⟫ ≥ 0` everywhere, then the Levi-Civita
connection has parallel curvature (`∇ R = 0`), `∇ Rm_x = 0`, and `⟪Δ Rm_x, Rm_x⟫ = 0` at every
point `x : M`. -/
theorem hasParallelCurvature_and_inner_laplacian_eq_zero_of_nonneg
    [CompactSpace M] [I.Boundaryless]
    (hnonneg : ∀ x : M,
      0 ≤ covFormInner I M 3 (covFormLaplacian I M 3 (riemannTensorCLM I M) x)
        (riemannTensorCLM I M x)) :
    (leviCivitaConnection I M).HasParallelCurvature ∧
      ∀ x : M,
        covFormDeriv I M 3 (riemannTensorCLM I M) x = 0 ∧
          covFormInner I M 3 (covFormLaplacian I M 3 (riemannTensorCLM I M) x)
            (riemannTensorCLM I M x) = 0 := by
  let _ : MeasurableSpace M := borel M
  have _ : BorelSpace M := ⟨rfl⟩
  let _ : IsContinuousRiemannianBundle E (fun y : M ↦ TangentSpace I y) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
      (F := E) (V := fun y : M ↦ TangentSpace I y)
  have hRm := contMDiff_riemannTensorCLM I M
  let f : M → ℝ := fun y ↦
    2 * covFormInner I M 3 (covFormLaplacian I M 3 Rm y) (Rm y) +
      2 * covFormNormSq I M 4 (covFormDeriv I M 3 Rm y)
  have hf_eq : (fun y ↦ laplaceBeltrami I (fun z ↦ covFormNormSq I M 3 (Rm z)) y) = f :=
    funext fun y ↦ laplaceBeltrami_covFormNormSq I M 3 hRm y
  have hf_cont : Continuous f := by
    have h1 := contMDiff_covFormInner I M 3 (contMDiff_covFormLaplacian I M 3 hRm) hRm
    have h2 := continuous_covFormNormSq_covFormDeriv I M 3 hRm
    exact (continuous_const.mul h1.continuous).add (continuous_const.mul h2)
  have hf_nn : ∀ y : M, 0 ≤ f y := fun y ↦ by
    dsimp only [f]
    linarith [hnonneg y, covFormNormSq_nonneg I M 4 (covFormDeriv I M 3 Rm y)]
  have hint0 : ∫ y, f y ∂TauCeti.riemannianVolume I M = 0 := by
    rw [← hf_eq]
    exact integral_laplaceBeltrami_eq_zero
      ((contMDiff_covFormNormSq I M 3 hRm).of_le (by simp))
      (HasCompactSupport.of_compactSpace _)
  have hpt : ∀ x : M,
      covFormDeriv I M 3 Rm x = 0 ∧ covFormInner I M 3 (covFormLaplacian I M 3 Rm x) (Rm x) = 0 :=
    fun x ↦ by
      have hfx0 : f x = 0 :=
        (MeasureTheory.integral_eq_zero_iff_forall_eq_zero_of_continuous_nonneg
          (μ := TauCeti.riemannianVolume I M) hf_cont hf_nn).mp hint0 x
      have hnorm0 : covFormNormSq I M 4 (covFormDeriv I M 3 Rm x) = 0 := by
        dsimp only [f] at hfx0
        linarith [hnonneg x, covFormNormSq_nonneg I M 4 (covFormDeriv I M 3 Rm x)]
      have hpair0 : covFormInner I M 3 (covFormLaplacian I M 3 Rm x) (Rm x) = 0 := by
        dsimp only [f] at hfx0; linarith
      refine ⟨covForm_ext I M 4 fun v ↦ ?_, hpair0⟩
      rw [evalCov_zero_tensor]
      have habs := abs_evalCov_le_covFormNorm_mul_prod I M 4 (covFormDeriv I M 3 Rm x) v
      rw [covFormNorm_def, hnorm0, Real.sqrt_zero, zero_mul] at habs
      exact abs_nonpos_iff.mp habs
  exact ⟨hasParallelCurvature_of_covFormDeriv_riemannTensorCLM_eq_zero I M fun x ↦ (hpt x).1, hpt⟩

/-- On any compact, boundaryless, Hausdorff smooth Riemannian manifold, pointwise nonnegativity
`0 ≤ ⟪Δ Rm_x, Rm_x⟫` everywhere implies `(leviCivitaConnection I M).HasParallelCurvature`. -/
theorem hasParallelCurvature_of_inner_laplacian_nonneg
    [CompactSpace M] [I.Boundaryless]
    (hnonneg : ∀ x : M,
      0 ≤ covFormInner I M 3 (covFormLaplacian I M 3 (riemannTensorCLM I M) x)
        (riemannTensorCLM I M x)) :
    (leviCivitaConnection I M).HasParallelCurvature :=
  (hasParallelCurvature_and_inner_laplacian_eq_zero_of_nonneg I M hnonneg).1

end LichnerowiczCurvature

section Witness

/-- **Concrete witness (round unit 4-sphere)**: on `𝕊⁴ ⊆ ℝ⁵`, the curvature-Laplacian pairing
`⟪Δ Rm_p, Rm_p⟫` vanishes identically at every point `p ∈ 𝕊⁴`. -/
theorem covFormInner_covFormLaplacian_riemannTensorCLM_sphere_four :
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 5)) = 4 + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    ∀ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1,
      covFormInner (𝓡 4) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) 3
        (covFormLaplacian (𝓡 4) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) 3
          (riemannTensorCLM (𝓡 4) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)) p)
        (riemannTensorCLM (𝓡 4) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) p) = 0 := by
  intro _ p
  have hdim : 3 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) := by
    rw [finrank_euclideanSpace_fin]; omega
  rw [covFormInner_covFormLaplacian_riemannTensorCLM_of_isEinstein (𝓡 4)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) hdim TauCeti.isEinstein_sphere p,
    TauCeti.weylTensor_sphere (by omega) p, quadCubicA_zero, quadCubicB_zero,
    quadHilbertSchmidtNormSq_zero]
  ring

end Witness

end CovariantDerivative

end

