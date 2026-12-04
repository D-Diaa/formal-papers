module

public import PaperLib.Dynamics.HyperbolicMarkovCoding.FlowSplitting

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Continuous Lyapunov Adapted Metric and Forward Topological Transitivity

This module constructs finite-interval Lyapunov adapted norms `adaptedNormS`, `adaptedNormU`,
and `adaptedNormH` on a uniformly hyperbolic compact invariant set `Λ`, proving:
1. Norm axioms (nonnegativity, positive homogeneity, subadditivity) and joint continuity on `TM`.
2. Strict contraction with constant `1` for ALL `t ≥ 0` on `Es` (forward) and `Eu` (backward).
3. Uniform equivalence with `riemannianNorm` on `Es ⊔ Eu`.
4. Arbitrarily large positive-time topological transitivity on any `IsHyperbolicFlowBasicSet` `Λ`.
-/

open Bundle Filter Manifold MeasureTheory Set Topology
open scoped Bundle ContDiff ENNReal Manifold NNReal Topology

namespace Dynamics

/-! ### 1. Continuous Lyapunov Adapted Norm -/

section AdaptedNorm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {r : ℕ∞ω}

/-- Finite-interval Lyapunov adapted norm on `Es x`:
`‖v‖'_s := ∫ s in 0..T, exp (μ * s) * ‖d(φ s)_x v‖_g`. -/
@[expose] public noncomputable def adaptedNormS
    (φ : ℝ → (M ≃ₘ^r⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M))
    (gRiem : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y))
    (μ T : ℝ) (x : M) (v : TangentSpace 𝓘(ℝ, E) x) : ℝ :=
  ∫ s in (0 : ℝ)..T, Real.exp (μ * s) *
    riemannianNorm gRiem (φ s x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ s) x v)

/-- Finite-interval Lyapunov adapted norm on `Eu x`:
`‖w‖'_u := ∫ s in 0..T, exp (μ * s) * ‖d(φ (-s))_x w‖_g`. -/
@[expose] public noncomputable def adaptedNormU
    (φ : ℝ → (M ≃ₘ^r⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M))
    (gRiem : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y))
    (μ T : ℝ) (x : M) (w : TangentSpace 𝓘(ℝ, E) x) : ℝ :=
  ∫ s in (0 : ℝ)..T, Real.exp (μ * s) *
    riemannianNorm gRiem (φ (-s) x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ (-s)) x w)

/-- Combined max adapted norm on the transverse bundle `Es x ⊔ Eu x`. -/
@[expose] public noncomputable def adaptedNormH
    (φ : ℝ → (M ≃ₘ^r⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M))
    (gRiem : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y))
    (Es Eu : ∀ x : M, Submodule ℝ (TangentSpace 𝓘(ℝ, E) x))
    (X : ∀ x : M, TangentSpace 𝓘(ℝ, E) x)
    (μ T : ℝ) (x : M) (v : TangentSpace 𝓘(ℝ, E) x) : ℝ :=
  max (adaptedNormS φ gRiem μ T x (splitProjS Es Eu X x v))
    (adaptedNormU φ gRiem μ T x (splitProjU Es Eu X x v))

@[simp] public lemma adaptedNormS_zero
    (φ : ℝ → (M ≃ₘ^r⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M))
    (gRiem : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y))
    (μ T : ℝ) (x : M) : adaptedNormS φ gRiem μ T x 0 = 0 := by
  simp [adaptedNormS]

@[simp] public lemma adaptedNormU_zero
    (φ : ℝ → (M ≃ₘ^r⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M))
    (gRiem : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y))
    (μ T : ℝ) (x : M) : adaptedNormU φ gRiem μ T x 0 = 0 := by
  simp [adaptedNormU]

@[simp] public lemma adaptedNormH_apply
    (φ : ℝ → (M ≃ₘ^r⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M))
    (gRiem : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y))
    (Es Eu : ∀ x : M, Submodule ℝ (TangentSpace 𝓘(ℝ, E) x))
    (X : ∀ x : M, TangentSpace 𝓘(ℝ, E) x)
    (μ T : ℝ) (x : M) (v : TangentSpace 𝓘(ℝ, E) x) :
    adaptedNormH φ gRiem Es Eu X μ T x v =
      max (adaptedNormS φ gRiem μ T x (splitProjS Es Eu X x v))
        (adaptedNormU φ gRiem μ T x (splitProjU Es Eu X x v)) := rfl

section AdaptedNormProperties

variable {φ : ℝ → (M ≃ₘ^r⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M)}
  {X : ∀ x : M, TangentSpace 𝓘(ℝ, E) x}
  {gRiem : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y)}
  {Λ : Set M} {Es Eu : ∀ x : M, Submodule ℝ (TangentSpace 𝓘(ℝ, E) x)} {C lam : ℝ}

public theorem adaptedNormS_nonneg (μ : ℝ) {T : ℝ} (hT : 0 ≤ T)
    (x : M) (v : TangentSpace 𝓘(ℝ, E) x) :
    0 ≤ adaptedNormS φ gRiem μ T x v := by
  dsimp only [adaptedNormS]
  exact intervalIntegral.integral_nonneg hT fun s _ ↦
    mul_nonneg (Real.exp_pos _).le (riemannianNorm_nonneg _ _ _)

public theorem adaptedNormU_nonneg (μ : ℝ) {T : ℝ} (hT : 0 ≤ T)
    (x : M) (w : TangentSpace 𝓘(ℝ, E) x) :
    0 ≤ adaptedNormU φ gRiem μ T x w := by
  dsimp only [adaptedNormU]
  exact intervalIntegral.integral_nonneg hT fun s _ ↦
    mul_nonneg (Real.exp_pos _).le (riemannianNorm_nonneg _ _ _)

public theorem adaptedNormS_smul (μ T : ℝ) (x : M) (a : ℝ) (v : TangentSpace 𝓘(ℝ, E) x) :
    adaptedNormS φ gRiem μ T x (a • v) = |a| * adaptedNormS φ gRiem μ T x v := by
  dsimp only [adaptedNormS]
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [map_smul, riemannianNorm_smul]; ring

public theorem adaptedNormU_smul (μ T : ℝ) (x : M) (a : ℝ) (w : TangentSpace 𝓘(ℝ, E) x) :
    adaptedNormU φ gRiem μ T x (a • w) = |a| * adaptedNormU φ gRiem μ T x w := by
  dsimp only [adaptedNormU]
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [map_smul, riemannianNorm_smul]; ring

private lemma continuous_adaptedIntegrandS (hcr : IsCrFlow r φ X) (μ : ℝ)
    (x : M) (v : TangentSpace 𝓘(ℝ, E) x) :
    Continuous (fun s : ℝ ↦
      Real.exp (μ * s) * riemannianNorm gRiem (φ s x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ s) x v)) :=
  (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
    ((hcr.continuous_riemannianNorm_mfderiv gRiem).comp
      (continuous_id.prodMk (continuous_const (y := TotalSpace.mk' E x v))))

private lemma continuous_adaptedIntegrandU (hcr : IsCrFlow r φ X) (μ : ℝ)
    (x : M) (w : TangentSpace 𝓘(ℝ, E) x) :
    Continuous (fun s : ℝ ↦
      Real.exp (μ * s) *
        riemannianNorm gRiem (φ (-s) x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ (-s)) x w)) :=
  (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
    ((hcr.continuous_riemannianNorm_mfderiv gRiem).comp
      (continuous_neg.prodMk (continuous_const (y := TotalSpace.mk' E x w))))

public theorem adaptedNormS_add_le (hcr : IsCrFlow r φ X) (μ : ℝ) {T : ℝ} (hT : 0 ≤ T)
    (x : M) (v₁ v₂ : TangentSpace 𝓘(ℝ, E) x) :
    adaptedNormS φ gRiem μ T x (v₁ + v₂) ≤
      adaptedNormS φ gRiem μ T x v₁ + adaptedNormS φ gRiem μ T x v₂ := by
  dsimp only [adaptedNormS]
  have hcont : ∀ v : TangentSpace 𝓘(ℝ, E) x, Continuous (fun s : ℝ ↦
      Real.exp (μ * s) * riemannianNorm gRiem (φ s x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ s) x v)) :=
    fun v ↦ continuous_adaptedIntegrandS hcr μ x v
  rw [← intervalIntegral.integral_add ((hcont v₁).intervalIntegrable 0 T)
    ((hcont v₂).intervalIntegrable 0 T)]
  refine intervalIntegral.integral_mono_on hT ((hcont (v₁ + v₂)).intervalIntegrable 0 T)
    (((hcont v₁).add (hcont v₂)).intervalIntegrable 0 T) fun s _ ↦ ?_
  rw [map_add, ← mul_add]
  exact mul_le_mul_of_nonneg_left (riemannianNorm_add_le gRiem (φ s x) _ _) (Real.exp_pos _).le

public theorem adaptedNormU_add_le (hcr : IsCrFlow r φ X) (μ : ℝ) {T : ℝ} (hT : 0 ≤ T)
    (x : M) (w₁ w₂ : TangentSpace 𝓘(ℝ, E) x) :
    adaptedNormU φ gRiem μ T x (w₁ + w₂) ≤
      adaptedNormU φ gRiem μ T x w₁ + adaptedNormU φ gRiem μ T x w₂ := by
  dsimp only [adaptedNormU]
  have hcont : ∀ w : TangentSpace 𝓘(ℝ, E) x, Continuous (fun s : ℝ ↦
      Real.exp (μ * s) *
        riemannianNorm gRiem (φ (-s) x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ (-s)) x w)) :=
    fun w ↦ continuous_adaptedIntegrandU hcr μ x w
  rw [← intervalIntegral.integral_add ((hcont w₁).intervalIntegrable 0 T)
    ((hcont w₂).intervalIntegrable 0 T)]
  refine intervalIntegral.integral_mono_on hT ((hcont (w₁ + w₂)).intervalIntegrable 0 T)
    (((hcont w₁).add (hcont w₂)).intervalIntegrable 0 T) fun s _ ↦ ?_
  rw [map_add, ← mul_add]
  exact mul_le_mul_of_nonneg_left (riemannianNorm_add_le gRiem (φ (-s) x) _ _) (Real.exp_pos _).le

/-- Joint continuity of `adaptedNormS` on the full tangent bundle `TM`. -/
public theorem continuous_adaptedNormS (hcr : IsCrFlow r φ X) (μ T : ℝ) :
    Continuous (fun z : TangentBundle 𝓘(ℝ, E) M ↦ adaptedNormS φ gRiem μ T z.proj z.2) := by
  have hF : Continuous (fun p : TangentBundle 𝓘(ℝ, E) M × ℝ ↦
      Real.exp (μ * p.2) *
        riemannianNorm gRiem (φ p.2 p.1.proj) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ p.2) p.1.proj p.1.2)) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_snd)).mul
      ((hcr.continuous_riemannianNorm_mfderiv gRiem).comp (continuous_snd.prodMk continuous_fst))
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF 0 T

/-- Joint continuity of `adaptedNormU` on the full tangent bundle `TM`. -/
public theorem continuous_adaptedNormU (hcr : IsCrFlow r φ X) (μ T : ℝ) :
    Continuous (fun z : TangentBundle 𝓘(ℝ, E) M ↦ adaptedNormU φ gRiem μ T z.proj z.2) := by
  have hF : Continuous (fun p : TangentBundle 𝓘(ℝ, E) M × ℝ ↦
      Real.exp (μ * p.2) *
        riemannianNorm gRiem (φ (-p.2) p.1.proj)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ (-p.2)) p.1.proj p.1.2)) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_snd)).mul
      ((hcr.continuous_riemannianNorm_mfderiv gRiem).comp
        ((continuous_neg.comp continuous_snd).prodMk continuous_fst))
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF 0 T

/-- Helper: shifted window integral inequality `∫_t^{t+T} f ≤ ∫_0^T f` whenever `f (u + T) ≤ f u`
for all `u ≥ 0`. -/
private lemma intervalIntegral_shift_le_of_step {f : ℝ → ℝ} (hf : Continuous f)
    {t T : ℝ} (ht : 0 ≤ t) (hstep : ∀ u : ℝ, 0 ≤ u → f (u + T) ≤ f u) :
    ∫ u in t..(t + T), f u ≤ ∫ u in (0 : ℝ)..T, f u := by
  have hadj1 := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (μ := volume) 0 t) (hf.intervalIntegrable (μ := volume) t (t + T))
  have hadj2 := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (μ := volume) 0 T) (hf.intervalIntegrable (μ := volume) T (t + T))
  have hshift : ∫ u in T..(t + T), f u = ∫ u in (0 : ℝ)..t, f (u + T) := by
    have h0 := intervalIntegral.integral_comp_add_right f T (a := 0) (b := t)
    rw [zero_add] at h0
    exact h0.symm
  have hdiff_le : ∫ u in (0 : ℝ)..t, f (u + T) ≤ ∫ u in (0 : ℝ)..t, f u :=
    intervalIntegral.integral_mono_on ht
      ((hf.comp (continuous_id.add continuous_const)).intervalIntegrable 0 t)
      (hf.intervalIntegrable 0 t) fun u hu ↦ hstep u hu.1
  linarith

/-- Helper: algebraic decay factor inequality for the adapted-norm shift step. -/
private lemma mul_exp_step_le {C lam μ T u a b : ℝ}
    (hb : 0 ≤ b) (hcond : C * Real.exp (-(lam - μ) * T) ≤ 1)
    (hdec : a ≤ C * Real.exp (-lam * T) * b) :
    Real.exp (μ * (u + T)) * a ≤ Real.exp (μ * u) * b := by
  have hexp : Real.exp (μ * (u + T)) * Real.exp (-lam * T) =
      Real.exp (-(lam - μ) * T) * Real.exp (μ * u) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  calc Real.exp (μ * (u + T)) * a
      ≤ Real.exp (μ * (u + T)) * (C * Real.exp (-lam * T) * b) :=
        mul_le_mul_of_nonneg_left hdec (Real.exp_pos _).le
    _ = (C * Real.exp (-(lam - μ) * T)) * (Real.exp (μ * u) * b) := by
        calc Real.exp (μ * (u + T)) * (C * Real.exp (-lam * T) * b)
            = C * (Real.exp (μ * (u + T)) * Real.exp (-lam * T)) * b := by ring
          _ = C * (Real.exp (-(lam - μ) * T) * Real.exp (μ * u)) * b := by rw [hexp]
          _ = (C * Real.exp (-(lam - μ) * T)) * (Real.exp (μ * u) * b) := by ring
    _ ≤ 1 * (Real.exp (μ * u) * b) :=
        mul_le_mul_of_nonneg_right hcond (mul_nonneg (Real.exp_pos _).le hb)
    _ = Real.exp (μ * u) * b := one_mul _

/-- Strict forward contraction with constant `1` on `Es` for ALL `t ≥ 0` whenever
`C * exp (-(lam - μ) * T) ≤ 1` and `T ≥ 0`. -/
public theorem IsUniformlyHyperbolicFlowSetWith.adaptedNormS_contract
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam)
    {μ T : ℝ} (hT : 0 ≤ T) (hcond : C * Real.exp (-(lam - μ) * T) ≤ 1)
    {x : M} (hx : x ∈ Λ) {t : ℝ} (ht : 0 ≤ t) {v : TangentSpace 𝓘(ℝ, E) x} (hv : v ∈ Es x) :
    adaptedNormS φ gRiem μ T (φ t x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ t) x v) ≤
      Real.exp (-μ * t) * adaptedNormS φ gRiem μ T x v := by
  let f : ℝ → ℝ := fun u ↦
    Real.exp (μ * u) * riemannianNorm gRiem (φ u x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ u) x v)
  have hf_cont : Continuous f := continuous_adaptedIntegrandS h.1 μ x v
  have hstep : ∀ u : ℝ, 0 ≤ u → f (u + T) ≤ f u := fun u _ ↦ by
    dsimp only [f]
    have hφu : φ u x ∈ Λ := by rw [← h.2.2.2.1 u]; exact ⟨x, hx, rfl⟩
    have hvu : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ u) x v ∈ Es (φ u x) := by
      rw [← h.2.2.2.2.2.2.2.2.2.2.1 u x hx]; exact ⟨v, hv, rfl⟩
    have hdec := h.2.2.2.2.2.2.2.2.2.2.2.2.1 (φ u x) hφu T hT _ hvu
    have hnorm_eq : riemannianNorm gRiem (φ (u + T) x)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ (u + T)) x v) =
        riemannianNorm gRiem (φ T (φ u x))
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ T) (φ u x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ u) x v)) := by
      have h1 : φ (u + T) x = φ T (φ u x) := by rw [add_comm, h.1.add_apply]
      have h2 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ (u + T)) x v =
          mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ T) (φ u x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ u) x v) := by
        rw [add_comm u T, h.1.mfderiv_add_apply T u x v]
      revert h2
      generalize hq : φ (u + T) x = q at h1 ⊢
      subst h1
      intro hv'; rw [hv']
    rw [hnorm_eq]
    exact mul_exp_step_le (riemannianNorm_nonneg _ _ _) hcond hdec
  have hlhs : adaptedNormS φ gRiem μ T (φ t x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ t) x v) =
      Real.exp (-μ * t) * ∫ u in t..(t + T), f u := by
    dsimp only [adaptedNormS]
    have hsh := intervalIntegral.integral_comp_add_right f t (a := 0) (b := T)
    rw [zero_add] at hsh
    rw [show t + T = T + t by ring, ← hsh, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    dsimp only [f]
    have h1 : φ s (φ t x) = φ (s + t) x := (h.1.add_apply s t x).symm
    have h2 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ s) (φ t x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ t) x v) =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ (s + t)) x v := (h.1.mfderiv_add_apply s t x v).symm
    have hnorm_eq : riemannianNorm gRiem (φ s (φ t x))
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ s) (φ t x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ t) x v)) =
        riemannianNorm gRiem (φ (s + t) x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ (s + t)) x v) := by
      revert h2
      generalize hq : φ s (φ t x) = q at h1 ⊢
      subst h1
      intro hv'; rw [hv']
    rw [hnorm_eq, ← mul_assoc, ← Real.exp_add]
    congr 2; ring
  rw [hlhs]
  exact mul_le_mul_of_nonneg_left (intervalIntegral_shift_le_of_step hf_cont ht hstep)
    (Real.exp_pos _).le

/-- Strict backward contraction with constant `1` on `Eu` for ALL `t ≥ 0` whenever
`C * exp (-(lam - μ) * T) ≤ 1` and `T ≥ 0`. -/
public theorem IsUniformlyHyperbolicFlowSetWith.adaptedNormU_contract
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam)
    {μ T : ℝ} (hT : 0 ≤ T) (hcond : C * Real.exp (-(lam - μ) * T) ≤ 1)
    {x : M} (hx : x ∈ Λ) {t : ℝ} (ht : 0 ≤ t) {w : TangentSpace 𝓘(ℝ, E) x} (hw : w ∈ Eu x) :
    adaptedNormU φ gRiem μ T (φ (-t) x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ (-t)) x w) ≤
      Real.exp (-μ * t) * adaptedNormU φ gRiem μ T x w := by
  let f : ℝ → ℝ := fun u ↦
    Real.exp (μ * u) * riemannianNorm gRiem (φ (-u) x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ (-u)) x w)
  have hf_cont : Continuous f := continuous_adaptedIntegrandU h.1 μ x w
  have hstep : ∀ u : ℝ, 0 ≤ u → f (u + T) ≤ f u := fun u _ ↦ by
    dsimp only [f]
    have hφu : φ (-u) x ∈ Λ := by rw [← h.2.2.2.1 (-u)]; exact ⟨x, hx, rfl⟩
    have hwu : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ (-u)) x w ∈ Eu (φ (-u) x) := by
      rw [← h.2.2.2.2.2.2.2.2.2.2.2.1 (-u) x hx]; exact ⟨w, hw, rfl⟩
    have hdec := h.norm_mfderiv_neg_le_of_mem_Eu hφu hT hwu
    have hnorm_eq : riemannianNorm gRiem (φ (-(u + T)) x)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ (-(u + T))) x w) =
        riemannianNorm gRiem (φ (-T) (φ (-u) x))
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ (-T)) (φ (-u) x)
            (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ (-u)) x w)) := by
      have h1 : φ (-(u + T)) x = φ (-T) (φ (-u) x) := by
        rw [show -(u + T) = -T + -u by ring, h.1.add_apply]
      have h2 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ (-(u + T))) x w =
          mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ (-T)) (φ (-u) x)
            (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ (-u)) x w) := by
        rw [show -(u + T) = -T + -u by ring, h.1.mfderiv_add_apply (-T) (-u) x w]
      revert h2
      generalize hq : φ (-(u + T)) x = q at h1 ⊢
      subst h1
      intro hw'; rw [hw']
    rw [hnorm_eq]
    exact mul_exp_step_le (riemannianNorm_nonneg _ _ _) hcond hdec
  have hlhs : adaptedNormU φ gRiem μ T (φ (-t) x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ (-t)) x w) =
      Real.exp (-μ * t) * ∫ u in t..(t + T), f u := by
    dsimp only [adaptedNormU]
    have hsh := intervalIntegral.integral_comp_add_right f t (a := 0) (b := T)
    rw [zero_add] at hsh
    rw [show t + T = T + t by ring, ← hsh, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    dsimp only [f]
    have h1 : φ (-s) (φ (-t) x) = φ (-(s + t)) x := by
      rw [← h.1.add_apply, show -s + -t = -(s + t) by ring]
    have h2 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ (-s)) (φ (-t) x)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ (-t)) x w) =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ (-(s + t))) x w := by
      rw [← h.1.mfderiv_add_apply (-s) (-t) x w, show -s + -t = -(s + t) by ring]
    have hnorm_eq : riemannianNorm gRiem (φ (-s) (φ (-t) x))
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ (-s)) (φ (-t) x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ (-t)) x w)) =
        riemannianNorm gRiem (φ (-(s + t)) x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ (-(s + t))) x w) := by
      revert h2
      generalize hq : φ (-s) (φ (-t) x) = q at h1 ⊢
      subst h1
      intro hw'; rw [hw']
    rw [hnorm_eq, ← mul_assoc, ← Real.exp_add]
    congr 2; ring
  rw [hlhs]
  exact mul_le_mul_of_nonneg_left (intervalIntegral_shift_le_of_step hf_cont ht hstep)
    (Real.exp_pos _).le

end AdaptedNormProperties

end AdaptedNorm

section AdaptedNormMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {r : ℕ∞ω} {φ : ℝ → (M ≃ₘ^r⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M)}
  {X : ∀ x : M, TangentSpace 𝓘(ℝ, E) x}
  {gRiem : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y)}
  {Λ : Set M} {Es Eu : ∀ x : M, Submodule ℝ (TangentSpace 𝓘(ℝ, E) x)} {C lam : ℝ}

/-- Joint continuity of `adaptedNormH` on `{z : TangentBundle 𝓘(ℝ, E) M | z.proj ∈ Λ}`. -/
public theorem IsUniformlyHyperbolicFlowSetWith.continuousOn_adaptedNormH
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam) (μ T : ℝ) :
    ContinuousOn (fun z : TangentBundle 𝓘(ℝ, E) M ↦
      adaptedNormH φ gRiem Es Eu X μ T z.proj z.2)
      {z : TangentBundle 𝓘(ℝ, E) M | z.proj ∈ Λ} := by
  have hsp := h.continuousOn_splitting
  have hS := (continuous_adaptedNormS (gRiem := gRiem) h.1 μ T).comp_continuousOn
    (continuous_fst.comp_continuousOn hsp)
  have hU := (continuous_adaptedNormU (gRiem := gRiem) h.1 μ T).comp_continuousOn
    ((continuous_fst.comp continuous_snd).comp_continuousOn hsp)
  exact (ContinuousOn.sup hS hU).congr fun z _ ↦ rfl

/-- Existence of adapted-norm parameters `(μ, T, cA, CA)` giving uniform equivalence with
`riemannianNorm` on `Es ⊔ Eu` and strict contraction with constant `1` for ALL `t ≥ 0`. -/
public theorem IsUniformlyHyperbolicFlowSetWith.exists_adaptedNorm_params
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam) :
    ∃ μ T cA CA : ℝ, 0 < μ ∧ 0 < T ∧ 0 < cA ∧ cA ≤ CA ∧
      (∀ x ∈ Λ, ∀ v : TangentSpace 𝓘(ℝ, E) x,
        cA * riemannianNorm gRiem x (splitProjS Es Eu X x v) ≤
          adaptedNormS φ gRiem μ T x (splitProjS Es Eu X x v) ∧
        adaptedNormS φ gRiem μ T x (splitProjS Es Eu X x v) ≤
          CA * riemannianNorm gRiem x (splitProjS Es Eu X x v) ∧
        cA * riemannianNorm gRiem x (splitProjU Es Eu X x v) ≤
          adaptedNormU φ gRiem μ T x (splitProjU Es Eu X x v) ∧
        adaptedNormU φ gRiem μ T x (splitProjU Es Eu X x v) ≤
          CA * riemannianNorm gRiem x (splitProjU Es Eu X x v)) ∧
      (∀ x ∈ Λ, ∀ v ∈ Es x ⊔ Eu x,
        (cA / 2) * riemannianNorm gRiem x v ≤ adaptedNormH φ gRiem Es Eu X μ T x v ∧
        adaptedNormH φ gRiem Es Eu X μ T x v ≤ CA * riemannianNorm gRiem x v) ∧
      (∀ x ∈ Λ, ∀ t : ℝ, 0 ≤ t → ∀ v ∈ Es x,
        adaptedNormS φ gRiem μ T (φ t x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ t) x v) ≤
          Real.exp (-μ * t) * adaptedNormS φ gRiem μ T x v) ∧
      (∀ x ∈ Λ, ∀ t : ℝ, 0 ≤ t → ∀ w ∈ Eu x,
        adaptedNormU φ gRiem μ T (φ (-t) x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ (-t)) x w) ≤
          Real.exp (-μ * t) * adaptedNormU φ gRiem μ T x w) := by
  have hC1 : 1 ≤ C := h.2.2.2.2.2.1
  have hlam : 0 < lam := h.2.2.2.2.2.2.1
  let μ : ℝ := lam / 2
  have hμpos : 0 < μ := half_pos hlam
  let T : ℝ := (Real.log C + 1) / μ
  have hlognn : 0 ≤ Real.log C := Real.log_nonneg hC1
  have hTpos : 0 < T := div_pos (by linarith) hμpos
  have hcond : C * Real.exp (-(lam - μ) * T) ≤ 1 := by
    have hmul : -(lam - μ) * T = -(Real.log C + 1) := by
      dsimp only [μ, T]; field_simp [hlam.ne']; ring
    rw [hmul, Real.exp_neg, Real.exp_add, Real.exp_log (by linarith)]
    have h1 : 1 ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ); linarith
    have hCpos : 0 < C := by linarith
    calc C * (C * Real.exp 1)⁻¹ = (Real.exp 1)⁻¹ := by field_simp [hCpos.ne']
      _ ≤ 1 := inv_le_one_of_one_le₀ h1
  obtain ⟨Kd, hKdpos, hKd⟩ := h.1.exists_mfderiv_bound_on_compact gRiem h.2.1 (a := -T) (b := T)
  obtain ⟨B, hBpos, hB⟩ := h.exists_splitting_bounds
  let cA : ℝ := T / Kd
  let CA : ℝ := max (T * Real.exp (μ * T) * Kd * max B 1) cA
  have hcApos : 0 < cA := div_pos hTpos hKdpos
  have hle : cA ≤ CA := le_max_right _ _
  have hlowS : ∀ x ∈ Λ, ∀ v : TangentSpace 𝓘(ℝ, E) x,
      cA * riemannianNorm gRiem x v ≤ adaptedNormS φ gRiem μ T x v := fun x hx v ↦ by
    dsimp only [adaptedNormS, cA]
    have hcont : Continuous (fun s : ℝ ↦ Real.exp (μ * s) *
        riemannianNorm gRiem (φ s x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ s) x v)) :=
      continuous_adaptedIntegrandS h.1 μ x v
    have hge : ∀ s ∈ Set.Icc (0 : ℝ) T,
        riemannianNorm gRiem x v / Kd ≤
          Real.exp (μ * s) * riemannianNorm gRiem (φ s x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ s) x v) :=
      fun s hs ↦ by
        have h1 := hKd (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩ (φ s x)
          (h.mem_of_flow s hx) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ s) x v)
        have hinv : φ (-s) (φ s x) = x := by rw [← h.1.add_apply, neg_add_cancel, h.1.zero_apply]
        have hinvv := h.1.mfderiv_neg_comp s x v
        have hneq : riemannianNorm gRiem (φ (-s) (φ s x))
            (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ (-s)) (φ s x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ s) x v)) =
            riemannianNorm gRiem x v := by
          revert hinvv
          generalize hq : φ (-s) (φ s x) = q at hinv ⊢
          subst hinv
          intro hv'; rw [hv']
        rw [hneq] at h1
        have hdiv : riemannianNorm gRiem x v / Kd ≤
            riemannianNorm gRiem (φ s x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ s) x v) :=
          (div_le_iff₀ hKdpos).mpr (by linarith)
        have hexp : 1 ≤ Real.exp (μ * s) := Real.one_le_exp (mul_nonneg hμpos.le hs.1)
        calc riemannianNorm gRiem x v / Kd
            = 1 * (riemannianNorm gRiem x v / Kd) := (one_mul _).symm
          _ ≤ Real.exp (μ * s) *
                riemannianNorm gRiem (φ s x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ s) x v) :=
            mul_le_mul hexp hdiv (div_nonneg (riemannianNorm_nonneg _ _ _) hKdpos.le)
              (Real.exp_pos _).le
    calc T / Kd * riemannianNorm gRiem x v
        = ∫ _ in (0 : ℝ)..T, (riemannianNorm gRiem x v / Kd) := by
          rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
      _ ≤ ∫ s in (0 : ℝ)..T, Real.exp (μ * s) *
            riemannianNorm gRiem (φ s x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ s) x v) :=
          intervalIntegral.integral_mono_on hTpos.le intervalIntegrable_const
            (hcont.intervalIntegrable 0 T) hge
  have hupS : ∀ x ∈ Λ, ∀ v : TangentSpace 𝓘(ℝ, E) x,
      adaptedNormS φ gRiem μ T x v ≤
        (T * Real.exp (μ * T) * Kd) * riemannianNorm gRiem x v := fun x hx v ↦ by
    dsimp only [adaptedNormS]
    have hcont : Continuous (fun s : ℝ ↦ Real.exp (μ * s) *
        riemannianNorm gRiem (φ s x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ s) x v)) :=
      continuous_adaptedIntegrandS h.1 μ x v
    calc ∫ s in (0 : ℝ)..T, Real.exp (μ * s) *
            riemannianNorm gRiem (φ s x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ s) x v)
        ≤ ∫ _ in (0 : ℝ)..T, Real.exp (μ * T) * (Kd * riemannianNorm gRiem x v) :=
          intervalIntegral.integral_mono_on hTpos.le (hcont.intervalIntegrable 0 T)
            intervalIntegrable_const fun s hs ↦
              mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 hμpos.le))
                (hKd s ⟨by linarith [hs.1], hs.2⟩ x hx v)
                (riemannianNorm_nonneg _ _ _) (Real.exp_pos _).le
      _ = (T * Real.exp (μ * T) * Kd) * riemannianNorm gRiem x v := by
          rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
  have hlowU : ∀ x ∈ Λ, ∀ w : TangentSpace 𝓘(ℝ, E) x,
      cA * riemannianNorm gRiem x w ≤ adaptedNormU φ gRiem μ T x w := fun x hx w ↦ by
    dsimp only [adaptedNormU, cA]
    have hcont : Continuous (fun s : ℝ ↦ Real.exp (μ * s) *
        riemannianNorm gRiem (φ (-s) x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ (-s)) x w)) :=
      continuous_adaptedIntegrandU h.1 μ x w
    have hge : ∀ s ∈ Set.Icc (0 : ℝ) T,
        riemannianNorm gRiem x w / Kd ≤
          Real.exp (μ * s) *
            riemannianNorm gRiem (φ (-s) x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ (-s)) x w) :=
      fun s hs ↦ by
        have h1 := hKd s ⟨by linarith [hs.1], hs.2⟩ (φ (-s) x)
          (h.mem_of_flow (-s) hx) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ (-s)) x w)
        have hinv : φ s (φ (-s) x) = x := by rw [← h.1.add_apply, add_neg_cancel, h.1.zero_apply]
        have hinvw : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ s) (φ (-s) x)
            (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ (-s)) x w) = w := by
          rw [← h.1.mfderiv_add_apply s (-s) x w, add_neg_cancel, h.1.mfderiv_zero x]; rfl
        have hneq : riemannianNorm gRiem (φ s (φ (-s) x))
            (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ s) (φ (-s) x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ (-s)) x w)) =
            riemannianNorm gRiem x w := by
          revert hinvw
          generalize hq : φ s (φ (-s) x) = q at hinv ⊢
          subst hinv
          intro hw'; rw [hw']
        rw [hneq] at h1
        have hdiv : riemannianNorm gRiem x w / Kd ≤
            riemannianNorm gRiem (φ (-s) x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ (-s)) x w) :=
          (div_le_iff₀ hKdpos).mpr (by linarith)
        have hexp : 1 ≤ Real.exp (μ * s) := Real.one_le_exp (mul_nonneg hμpos.le hs.1)
        calc riemannianNorm gRiem x w / Kd
            = 1 * (riemannianNorm gRiem x w / Kd) := (one_mul _).symm
          _ ≤ Real.exp (μ * s) *
                riemannianNorm gRiem (φ (-s) x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ (-s)) x w) :=
            mul_le_mul hexp hdiv (div_nonneg (riemannianNorm_nonneg _ _ _) hKdpos.le)
              (Real.exp_pos _).le
    calc T / Kd * riemannianNorm gRiem x w
        = ∫ _ in (0 : ℝ)..T, (riemannianNorm gRiem x w / Kd) := by
          rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
      _ ≤ ∫ s in (0 : ℝ)..T, Real.exp (μ * s) *
            riemannianNorm gRiem (φ (-s) x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ (-s)) x w) :=
          intervalIntegral.integral_mono_on hTpos.le intervalIntegrable_const
            (hcont.intervalIntegrable 0 T) hge
  have hupU : ∀ x ∈ Λ, ∀ w : TangentSpace 𝓘(ℝ, E) x,
      adaptedNormU φ gRiem μ T x w ≤
        (T * Real.exp (μ * T) * Kd) * riemannianNorm gRiem x w := fun x hx w ↦ by
    dsimp only [adaptedNormU]
    have hcont : Continuous (fun s : ℝ ↦ Real.exp (μ * s) *
        riemannianNorm gRiem (φ (-s) x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ (-s)) x w)) :=
      continuous_adaptedIntegrandU h.1 μ x w
    calc ∫ s in (0 : ℝ)..T, Real.exp (μ * s) *
            riemannianNorm gRiem (φ (-s) x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ (-s)) x w)
        ≤ ∫ _ in (0 : ℝ)..T, Real.exp (μ * T) * (Kd * riemannianNorm gRiem x w) :=
          intervalIntegral.integral_mono_on hTpos.le (hcont.intervalIntegrable 0 T)
            intervalIntegrable_const fun s hs ↦
              mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 hμpos.le))
                (hKd (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩ x hx w)
                (riemannianNorm_nonneg _ _ _) (Real.exp_pos _).le
      _ = (T * Real.exp (μ * T) * Kd) * riemannianNorm gRiem x w := by
          rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
  have hKCA : T * Real.exp (μ * T) * Kd ≤ CA := by
    have h1 : T * Real.exp (μ * T) * Kd * 1 ≤ T * Real.exp (μ * T) * Kd * max B 1 :=
      mul_le_mul_of_nonneg_left (le_max_right B 1) (by positivity)
    linarith [le_max_left (T * Real.exp (μ * T) * Kd * max B 1) cA]
  refine ⟨μ, T, cA, CA, hμpos, hTpos, hcApos, hle, ?_, ?_,
    fun x hx t ht v hv ↦ h.adaptedNormS_contract hTpos.le hcond hx ht hv,
    fun x hx t ht w hw ↦ h.adaptedNormU_contract hTpos.le hcond hx ht hw⟩
  · intro x hx v
    refine ⟨hlowS x hx _, (hupS x hx _).trans (mul_le_mul_of_nonneg_right hKCA
      (riemannianNorm_nonneg _ _ _)), hlowU x hx _,
      (hupU x hx _).trans (mul_le_mul_of_nonneg_right hKCA (riemannianNorm_nonneg _ _ _))⟩
  · intro x hx v hv
    have hvH : splitProjS Es Eu X x v + splitProjU Es Eu X x v = v := h.splitProjH_of_mem_H hx hv
    have hbd := hB x hx v
    refine ⟨?_, ?_⟩
    · have htri : riemannianNorm gRiem x v ≤
          riemannianNorm gRiem x (splitProjS Es Eu X x v) +
            riemannianNorm gRiem x (splitProjU Es Eu X x v) := by
        conv_lhs => rw [← hvH]
        exact riemannianNorm_add_le gRiem x _ _
      have hmax : riemannianNorm gRiem x v / 2 ≤
          max (riemannianNorm gRiem x (splitProjS Es Eu X x v))
            (riemannianNorm gRiem x (splitProjU Es Eu X x v)) := by
        rcases le_total (riemannianNorm gRiem x (splitProjS Es Eu X x v))
          (riemannianNorm gRiem x (splitProjU Es Eu X x v)) with hle' | hle'
        · rw [max_eq_right hle']; linarith
        · rw [max_eq_left hle']; linarith
      calc (cA / 2) * riemannianNorm gRiem x v
          = cA * (riemannianNorm gRiem x v / 2) := by ring
        _ ≤ cA * max (riemannianNorm gRiem x (splitProjS Es Eu X x v))
              (riemannianNorm gRiem x (splitProjU Es Eu X x v)) :=
            mul_le_mul_of_nonneg_left hmax hcApos.le
        _ = max (cA * riemannianNorm gRiem x (splitProjS Es Eu X x v))
              (cA * riemannianNorm gRiem x (splitProjU Es Eu X x v)) :=
            mul_max_of_nonneg _ _ hcApos.le
        _ ≤ max (adaptedNormS φ gRiem μ T x (splitProjS Es Eu X x v))
              (adaptedNormU φ gRiem μ T x (splitProjU Es Eu X x v)) :=
            max_le_max (hlowS x hx _) (hlowU x hx _)
    · refine max_le ?_ ?_
      · calc adaptedNormS φ gRiem μ T x (splitProjS Es Eu X x v)
            ≤ (T * Real.exp (μ * T) * Kd) * riemannianNorm gRiem x (splitProjS Es Eu X x v) :=
              hupS x hx _
          _ ≤ (T * Real.exp (μ * T) * Kd) * (B * riemannianNorm gRiem x v) :=
              mul_le_mul_of_nonneg_left hbd.1 (by positivity)
          _ ≤ (T * Real.exp (μ * T) * Kd * max B 1) * riemannianNorm gRiem x v := by
              have := mul_le_mul_of_nonneg_left (le_max_left B 1)
                (show 0 ≤ T * Real.exp (μ * T) * Kd by positivity)
              nlinarith [riemannianNorm_nonneg gRiem x v]
          _ ≤ CA * riemannianNorm gRiem x v :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (riemannianNorm_nonneg _ _ _)
      · calc adaptedNormU φ gRiem μ T x (splitProjU Es Eu X x v)
            ≤ (T * Real.exp (μ * T) * Kd) * riemannianNorm gRiem x (splitProjU Es Eu X x v) :=
              hupU x hx _
          _ ≤ (T * Real.exp (μ * T) * Kd) * (B * riemannianNorm gRiem x v) :=
              mul_le_mul_of_nonneg_left hbd.2.1 (by positivity)
          _ ≤ (T * Real.exp (μ * T) * Kd * max B 1) * riemannianNorm gRiem x v := by
              have := mul_le_mul_of_nonneg_left (le_max_left B 1)
                (show 0 ≤ T * Real.exp (μ * T) * Kd by positivity)
              nlinarith [riemannianNorm_nonneg gRiem x v]
          _ ≤ CA * riemannianNorm gRiem x v :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (riemannianNorm_nonneg _ _ _)

end AdaptedNormMetric

/-! ### 2. Forward Topological Transitivity on a Hyperbolic Flow Basic Set -/

section ForwardTransitivity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {r : ℕ∞ω} {φ : ℝ → (M ≃ₘ^r⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M)}
  {X : ∀ x : M, TangentSpace 𝓘(ℝ, E) x}
  {gRiem : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y)}
  {Λ : Set M}

/-- On a hyperbolic flow basic set `Λ`, topological transitivity together with periodic-point
density upgrades to arbitrarily large positive-time transitivity. -/
public theorem IsHyperbolicFlowBasicSet.forward_transitive
    (hΛ : IsHyperbolicFlowBasicSet φ X gRiem Λ)
    {U V : Set M} (hU : IsOpen U) (hV : IsOpen V)
    (hUΛ : (U ∩ Λ).Nonempty) (hVΛ : (V ∩ Λ).Nonempty) (T₀ : ℝ) :
    ∃ t : ℝ, T₀ ≤ t ∧ ((fun x ↦ φ t x) '' (U ∩ Λ) ∩ (V ∩ Λ)).Nonempty := by
  obtain ⟨_, _, _, _, hhyp⟩ := hΛ.1
  have hcr : IsCrFlow r φ X := hhyp.1
  obtain ⟨t₁, _, ⟨y, ⟨hyU, hyΛ⟩, rfl⟩, hyV, _⟩ :=
    hΛ.2.2.1.2 U V hU hV hUΛ hVΛ
  let W : Set M := U ∩ (⇑(φ t₁)) ⁻¹' V
  have hWo : IsOpen W := hU.inter (hV.preimage (φ t₁).continuous)
  have hyW : y ∈ W := ⟨hyU, hyV⟩
  have hdens : y ∈ closure (flowPeriodicPts (fun t x ↦ φ t x) ∩ Λ) := hΛ.2.2.2 hyΛ
  obtain ⟨p, hpW, ⟨P, hPpos, hPp⟩, hpΛ⟩ := mem_closure_iff.mp hdens W hWo hyW
  dsimp only at hPp
  have hmul : ∀ n : ℕ, φ ((n : ℝ) * P) p = p := fun n ↦ by
    induction n with
    | zero => simpa using hcr.zero_apply p
    | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, hcr.add_apply, hPp, ih]
  obtain ⟨n, hn⟩ := exists_nat_gt ((T₀ - t₁) / P)
  have htge : T₀ ≤ t₁ + (n : ℝ) * P := by
    have := (div_lt_iff₀ hPpos).mp hn
    linarith
  have hφp : φ (t₁ + (n : ℝ) * P) p = φ t₁ p := by rw [hcr.add_apply, hmul n]
  have hpΛ' : φ (t₁ + (n : ℝ) * P) p ∈ Λ := by
    rw [← hhyp.2.2.2.1 (t₁ + (n : ℝ) * P)]
    exact ⟨p, hpΛ, rfl⟩
  exact ⟨t₁ + (n : ℝ) * P, htge, φ (t₁ + (n : ℝ) * P) p,
    ⟨p, ⟨hpW.1, hpΛ⟩, rfl⟩, ⟨hφp ▸ hpW.2, hpΛ'⟩⟩

end ForwardTransitivity

end Dynamics
