/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.BandoMabuchi.CalabiBochner
public import PaperLib.Geometry.ComplexGeometricAnalysis.BandoMabuchi.ChernLuEstimate
public import PaperLib.Geometry.ComplexGeometricAnalysis.BandoMabuchi.RicciPotential
public import PaperLib.Geometry.ComplexGeometricAnalysis.BandoMabuchi.SchauderEstimate

import TauCeti.Geometry.Manifold.Riemannian.Hessian.Isometry
import TauCeti.Geometry.Manifold.Riemannian.Laplacian
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.ChartGram

/-!
# Calabi `C³` Estimate and Uniform `C^{2,α}` A Priori Bounds on the Continuity Path

This file completes the a priori estimates along the Bando–Mabuchi continuity path
`τ^n / σ^n = exp(-t φ)` (`t ∈ [0, 1]`, `τ = σ + i∂∂̄ φ` Kähler) on a compact Kähler–Einstein
Fano manifold `(M, σ)` with `Ric(σ) = σ`:

1. **Calabi `C³` maximum principle**:
   - `kahlerMetricTrace_le_of_lower_bound`: `tr_{g_τ} g_σ ≤ 2 n / c₁` from `c₁ g_σ ≤ g_τ`.
   - `connDiffTauNormSq_le_of_bochner_and_trace`: applying the maximum principle to
     `H = S + ((C_boch + 1) / (2 c₁)) * tr_{g_τ} g_σ` bounds `S = ‖∇^τ - ∇^σ‖²_{g_τ}` uniformly.
   - `exists_connDiffTauNormSq_bound`: uniform two-sided metric equivalence `c₁ g_σ ≤ g_τ ≤ C₂ g_σ`
     and uniform third-order bound `‖∇^τ - ∇^σ‖²_{g_τ} ≤ C_S` along the continuity path.
2. **Gradient estimate for `Δ_{g_σ} φ`**:
   - `kahlerMetricTrace_perturbedForm_eq`: `tr_{g_σ} g_τ = 2 n + Δ_{g_σ} φ`.
   - `mvfderiv_kahlerLaplacian_eq_two_mul_sum_connDiff`:
     `d(Δ_{g_σ} φ)(w) = 2 ∑_a g_τ(T(w, e_a), e_a)` in any `g_σ`-orthonormal basis `e_a`.
   - `abs_kahlerLaplacian_le_of_metric_upper_bound` & `abs_mvfderiv_kahlerLaplacian_le`:
     uniform `C⁰` and `C¹` bounds on `Δ_{g_σ} φ` from `g_τ ≤ C₂ g_σ` and `S ≤ C_S`.
3. **Uniform `C^{2,α}` a priori estimates**:
   - `exists_norm_laplaceBeltramiCLM_bound_of_c0_c1`: converts global `C⁰` and `C¹` bounds on
     `Δ_{g_σ} φ` into a uniform `C^{0,α}(M)` bound on `laplaceBeltramiCLM`.
   - `exists_c2Alpha_and_metric_bound_of_continuity_mongeAmpere` &
     `exists_c2Alpha_bound_of_continuity_mongeAmpere`: uniform metric equivalence and `C^{2,α}(M)`
     bounds for any `α ∈ (0, 1)` via `SchauderEstimate.exists_c2Alpha_bound_of_laplace_c0_bound`.
-/

@[expose] public section
noncomputable section

open Bundle FiberBundle Metric Set
open scoped BoundedContinuousFunction ContDiff Manifold NNReal RealInnerProductSpace Topology
open scoped TauCeti.ComplexManifold BigOperators

namespace TauCeti
namespace BandoMabuchi

section LocalHelpers

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

@[instance_reducible]
private def c3RB {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E) :
    RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
  ⟨hσ.toContMDiffRiemannianMetric.toRiemannianMetric⟩

private theorem c3CMDRB {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E) :
    let _ := c3RB hσ
    IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
  let _ := c3RB hσ; Bundle.instIsContMDiffRiemannianBundle hσ.toContMDiffRiemannianMetric

private theorem c3RB_inner {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E) (x : M)
    (u v : TangentSpace 𝓘(ℝ, E) x) :
    (let _ := c3RB hσ; ⟪u, v⟫) = hσ.toContMDiffRiemannianMetric.inner x u v := rfl

private theorem c3_inner_self_nonneg {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E) (x : M)
    (v : TangentSpace 𝓘(ℝ, E) x) : 0 ≤ hσ.toContMDiffRiemannianMetric.inner x v v := by
  let _ := c3RB hσ; rw [← c3RB_inner hσ]; exact real_inner_self_nonneg

private theorem c3_inner_sq_le {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E) (x : M)
    (u v : TangentSpace 𝓘(ℝ, E) x) :
    hσ.toContMDiffRiemannianMetric.inner x u v ^ 2 ≤
      hσ.toContMDiffRiemannianMetric.inner x u u *
        hσ.toContMDiffRiemannianMetric.inner x v v := by
  let _ := c3RB hσ
  change ⟪u, v⟫ ^ 2 ≤ ⟪u, u⟫ * ⟪v, v⟫
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ← mul_pow, ← sq_abs]
  have h := abs_real_inner_le_norm u v
  nlinarith [abs_nonneg ⟪u, v⟫, mul_nonneg (norm_nonneg u) (norm_nonneg v)]

private theorem finrank_real_eq_two_mul {n : ℕ} (hn : Module.finrank ℂ E = n) :
    Module.finrank ℝ E = 2 * n := by
  rw [← Module.finrank_mul_finrank ℝ ℂ E, Complex.finrank_real_complex, hn]

private theorem kahlerInner_basis_self {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E) (x : M)
    {ι : Type*} [Fintype ι]
    (b : have : FiniteDimensional ℝ E := .trans ℝ ℂ E
      OrthonormalBasis ι ℝ (TangentSpace 𝓘(ℝ, E)
        (WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric x))) (i : ι) :
    hσ.toContMDiffRiemannianMetric.inner x (b i) (b i) = 1 := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let x' : KahlerSpace hσ := WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric x
  have hw := WithMetric.inner_def (g := hσ.toContMDiffRiemannianMetric) (x := x') (b i) (b i)
  rw [WithMetric.mfderiv_ofWithMetric_apply] at hw
  rw [← hw, real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow]

private theorem continuousOn_finset_sum_aux {ι X F : Type*} [TopologicalSpace X]
    [AddCommMonoid F] [TopologicalSpace F] [ContinuousAdd F] {s : Finset ι} {t : Set X}
    {f : ι → X → F} (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

end LocalHelpers

/-! ### Part 1: Calabi `C³` Maximum Principle -/

section CalabiMaximumPrinciple

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- From a lower metric bound `c₁ g_σ ≤ g_τ`, the metric trace satisfies
`tr_{g_τ} g_σ ≤ 2 n / c₁`. -/
theorem kahlerMetricTrace_le_of_lower_bound {σ τ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsKahler E) (hτ : τ.IsKahler E) {n : ℕ} (hn : Module.finrank ℂ E = n)
    (x : M) {c₁ : ℝ} (hc₁ : 0 < c₁)
    (hlow : ∀ v : TangentSpace 𝓘(ℝ, E) x,
      c₁ * hσ.toContMDiffRiemannianMetric.inner x v v ≤
        hτ.toContMDiffRiemannianMetric.inner x v v) :
    kahlerMetricTrace hσ hτ x ≤ 2 * (n : ℝ) / c₁ := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let x' : KahlerSpace hτ := WithMetric.toWithMetric hτ.toContMDiffRiemannianMetric x
  let b := stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, E) x')
  rw [kahlerMetricTrace_eq_sum hσ hτ x b]
  have hterm (a) : hσ.toContMDiffRiemannianMetric.inner x (b a) (b a) ≤ 1 / c₁ := by
    rw [le_div_iff₀ hc₁, mul_comm]
    exact (hlow (b a)).trans_eq (kahlerInner_basis_self hτ x b a)
  calc ∑ a, hσ.toContMDiffRiemannianMetric.inner x (b a) (b a)
      ≤ ∑ _a : Fin (Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) x')), (1 / c₁) :=
        Finset.sum_le_sum fun a _ ↦ hterm a
    _ = (Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) x') : ℝ) * (1 / c₁) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = 2 * (n : ℝ) / c₁ := by
        have hfr : Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) x') = 2 * n :=
          (TauCeti.finrank_tangentSpace (I := 𝓘(ℝ, E)) x').trans (finrank_real_eq_two_mul hn)
        rw [hfr, Nat.cast_mul, Nat.cast_ofNat]; ring

/-- **Calabi `C³` maximum principle**: combining `-C_boch (S + 1) ≤ Δ_{g_τ} S` and
`2 c₁ S - C₃ ≤ Δ_{g_τ} (tr_{g_τ} g_σ)` with `c₁ g_σ ≤ g_τ` on compact Hausdorff `M` gives a
uniform global bound on `S = connDiffTauNormSq hσ hτ`. -/
theorem connDiffTauNormSq_le_of_bochner_and_trace [CompactSpace M] [T2Space M]
    {σ τ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E) (hτ : τ.IsKahler E)
    {n : ℕ} (hn : Module.finrank ℂ E = n) {c₁ C₃ C_boch : ℝ}
    (hc₁ : 0 < c₁) (hCboch : 0 ≤ C_boch)
    (hlow : ∀ (y : M) (v : TangentSpace 𝓘(ℝ, E) y),
      c₁ * hσ.toContMDiffRiemannianMetric.inner y v v ≤
        hτ.toContMDiffRiemannianMetric.inner y v v)
    (htr : ∀ y : M, 2 * c₁ * connDiffTauNormSq hσ hτ y - C₃ ≤
      kahlerLaplacian hτ (kahlerMetricTrace hσ hτ) y)
    (hboch : ∀ y : M, -C_boch * (connDiffTauNormSq hσ hτ y + 1) ≤
      kahlerLaplacian hτ (connDiffTauNormSq hσ hτ) y) :
    ∀ x : M, connDiffTauNormSq hσ hτ x ≤
      C_boch + ((C_boch + 1) / (2 * c₁)) * (C₃ + 2 * (n : ℝ) / c₁) := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let A : ℝ := (C_boch + 1) / (2 * c₁)
  have hA_pos : 0 < A := by positivity
  have h2c₁A : 2 * c₁ * A = C_boch + 1 := by
    dsimp only [A]; field_simp [hc₁.ne']
  let S : M → ℝ := connDiffTauNormSq hσ hτ
  let tr : M → ℝ := kahlerMetricTrace hσ hτ
  let H : M → ℝ := fun y ↦ S y + A * tr y
  have hS2 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 S := (contMDiff_connDiffTauNormSq hσ hτ).of_le (by simp)
  have htr2 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 tr := (contMDiff_kahlerMetricTrace hσ hτ).of_le (by simp)
  have hH2 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 H := hS2.add (contMDiff_const.mul htr2)
  intro x
  obtain ⟨x₀, -, hx₀_max⟩ := isCompact_univ.exists_isMaxOn ⟨x, mem_univ x⟩
    hH2.continuous.continuousOn
  let _ := c3RB hτ; let _ := c3CMDRB hτ
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hmax : Manifold.laplaceBeltrami 𝓘(ℝ, E) H x₀ ≤ 0 :=
    Manifold.laplaceBeltrami_nonpos_of_isLocalMax hH2.contMDiffAt
      (hx₀_max.isLocalMax Filter.univ_mem)
  have hH_lap : Manifold.laplaceBeltrami 𝓘(ℝ, E) H x₀ =
      kahlerLaplacian hτ S x₀ + A * kahlerLaplacian hτ tr x₀ := by
    have hadd := Manifold.laplaceBeltrami_add 𝓘(ℝ, E) hS2 (htr2.const_smul A) x₀
    have hsm := Manifold.laplaceBeltrami_smul 𝓘(ℝ, E) A htr2 x₀
    rw [kahlerLaplacian_eq_laplaceBeltrami_withMetric hτ hS2.contMDiffAt,
      kahlerLaplacian_eq_laplaceBeltrami_withMetric hτ htr2.contMDiffAt]
    exact hadd.trans (by rw [hsm])
  have hS_x₀ : S x₀ ≤ C_boch + A * C₃ := by
    have h1 : kahlerLaplacian hτ S x₀ + A * kahlerLaplacian hτ tr x₀ ≤ 0 := hH_lap ▸ hmax
    have h2 : A * (2 * c₁ * S x₀ - C₃) ≤ A * kahlerLaplacian hτ tr x₀ :=
      mul_le_mul_of_nonneg_left (htr x₀) hA_pos.le
    have h3 : A * (2 * c₁ * S x₀ - C₃) = (C_boch + 1) * S x₀ - A * C₃ := by
      calc A * (2 * c₁ * S x₀ - C₃) = (2 * c₁ * A) * S x₀ - A * C₃ := by ring
        _ = (C_boch + 1) * S x₀ - A * C₃ := by rw [h2c₁A]
    linarith [hboch x₀]
  have htr_x₀ : tr x₀ ≤ 2 * (n : ℝ) / c₁ :=
    kahlerMetricTrace_le_of_lower_bound hσ hτ hn x₀ hc₁ (hlow x₀)
  have htr_x : 0 ≤ A * tr x := mul_nonneg hA_pos.le (kahlerMetricTrace_nonneg hσ hτ x)
  have hH_le : H x ≤ H x₀ := hx₀_max (mem_univ x)
  have hAtr_x₀ : A * tr x₀ ≤ A * (2 * (n : ℝ) / c₁) :=
    mul_le_mul_of_nonneg_left htr_x₀ hA_pos.le
  dsimp only [H, A] at hH_le hS_x₀ htr_x hAtr_x₀ ⊢
  linarith

/-- **Uniform Calabi `C³` a priori estimate along the Bando–Mabuchi continuity path**:
on a compact Hausdorff Kähler–Einstein Fano manifold `(M, σ)` with `Ric(σ) = σ`, given a uniform
`C⁰` potential bound `B₀`, there exist constants `c₁ > 0`, `C₂ > 0`, `C_S ≥ 0` depending only on
`(M, σ, B₀)` such that for every `t ∈ [0, 1]` and every smooth Kähler potential `φ` with
`|φ| ≤ B₀` and `τ^n / σ^n = exp(-t φ)`, we have `c₁ g_σ ≤ g_τ ≤ C₂ g_σ` and
`connDiffTauNormSq hσ hτ x ≤ C_S` everywhere on `M`. -/
theorem exists_connDiffTauNormSq_bound [CompactSpace M] [T2Space M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E) {n : ℕ} (hn : Module.finrank ℂ E = n)
    (hKE : PaperLib.Geometry.Complex.IsKahlerEinstein hσ 1) (B₀ : ℝ) :
    ∃ (c₁ C₂ C_S : ℝ), 0 < c₁ ∧ 0 < C₂ ∧ 0 ≤ C_S ∧
      ∀ (t : ℝ), 0 ≤ t → t ≤ 1 →
        ∀ (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (hτ : (σ.perturbedForm φ).IsKahler E),
          (∀ x, |φ x| ≤ B₀) →
          (∀ x, volumeRatioFun σ (σ.perturbedForm φ) hn x = Real.exp (-t * φ x)) →
          (∀ (x : M) (v : TangentSpace 𝓘(ℝ, E) x),
            c₁ * hσ.toContMDiffRiemannianMetric.inner x v v ≤
                hτ.toContMDiffRiemannianMetric.inner x v v ∧
              hτ.toContMDiffRiemannianMetric.inner x v v ≤
                C₂ * hσ.toContMDiffRiemannianMetric.inner x v v) ∧
          (∀ x : M, connDiffTauNormSq hσ hτ x ≤ C_S) := by
  let B₀' : ℝ := max B₀ 0
  have hB₀'_nn : 0 ≤ B₀' := le_max_right B₀ 0
  obtain ⟨c₁, C₂₀, C₃, hc₁, hC₂₀, hC₃, hChernLu⟩ :=
    exists_chernLu_c2_constants hσ hn (2 * B₀') (Real.exp B₀') (Real.exp_pos _)
  let C₂ : ℝ := max C₂₀ c₁
  have hC₂_pos : 0 < C₂ := lt_of_lt_of_le hc₁ (le_max_right C₂₀ c₁)
  obtain ⟨C_boch, hCboch, hBoch⟩ :=
    exists_calabi_bochner_lower_bound hσ hc₁ (le_max_right C₂₀ c₁)
  let C_S : ℝ := C_boch + ((C_boch + 1) / (2 * c₁)) * (C₃ + 2 * (n : ℝ) / c₁)
  have hCS_nn : 0 ≤ C_S := by dsimp only [C_S]; positivity
  refine ⟨c₁, C₂, C_S, hc₁, hC₂_pos, hCS_nn, fun t ht0 ht1 φ hτ hφ_le hMA ↦ ?_⟩
  have hφ_pot : φ ∈ σ.kahlerPotentials := (hσ.isKahler_perturbedForm_iff φ).mp hτ
  have hRicForm : hτ.ricciForm = t • σ.perturbedForm φ + (1 - t) • σ :=
    ricciForm_of_continuity_mongeAmpere hσ hn hKE hφ_pot hMA
  have hRic_nn (x : M) (v : TangentSpace 𝓘(ℝ, E) x) : 0 ≤ hτ.ricciTensor x v v := by
    rw [ricciTensor_eq_of_continuity_ricciForm hσ hτ hRicForm x v v]
    have h1 : 0 ≤ t * hτ.toContMDiffRiemannianMetric.inner x v v :=
      mul_nonneg ht0 (c3_inner_self_nonneg hτ x v)
    have h2 : 0 ≤ (1 - t) * hσ.toContMDiffRiemannianMetric.inner x v v :=
      mul_nonneg (by linarith) (c3_inner_self_nonneg hσ x v)
    linarith
  have hφ_bnd (x : M) : -B₀' ≤ φ x ∧ φ x ≤ B₀' :=
    abs_le.mp ((hφ_le x).trans (le_max_left B₀ 0))
  have hV_le (x : M) : volumeRatioFun σ (σ.perturbedForm φ) hn x ≤ Real.exp B₀' := by
    rw [hMA x]
    refine Real.exp_le_exp.mpr ?_
    have h1 : -t * φ x ≤ t * B₀' := by nlinarith [(hφ_bnd x).1]
    nlinarith
  have ⟨hmet₀, htr_lo⟩ := hChernLu φ (-B₀') B₀' (by ring_nf; exact le_rfl) hφ_bnd hτ hRic_nn hV_le
  have hmet (x : M) (v : TangentSpace 𝓘(ℝ, E) x) :
      c₁ * hσ.toContMDiffRiemannianMetric.inner x v v ≤
          hτ.toContMDiffRiemannianMetric.inner x v v ∧
        hτ.toContMDiffRiemannianMetric.inner x v v ≤
          C₂ * hσ.toContMDiffRiemannianMetric.inner x v v :=
    ⟨(hmet₀ x v).1, (hmet₀ x v).2.trans (mul_le_mul_of_nonneg_right (le_max_left C₂₀ c₁)
      (c3_inner_self_nonneg hσ x v))⟩
  have ht_abs : |t| ≤ 1 := abs_le.mpr ⟨by linarith, ht1⟩
  have hboch_lo := hBoch hτ ht_abs hRicForm hmet
  exact ⟨hmet, connDiffTauNormSq_le_of_bochner_and_trace hσ hτ hn hc₁ hCboch
    (fun y v ↦ (hmet y v).1) htr_lo hboch_lo⟩

end CalabiMaximumPrinciple

/-! ### Part 2: First Derivative and Gradient Estimate for `Δ_{g_σ} φ` -/

section LaplacianGradient

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- For a Kähler perturbation `τ = σ + i∂∂̄ φ`, the trace of `g_τ` with respect to `g_σ` is
`tr_{g_σ} g_τ = 2 n + Δ_{g_σ} φ`. -/
theorem kahlerMetricTrace_perturbedForm_eq {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E)
    {n : ℕ} (hn : Module.finrank ℂ E = n) (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯)
    (hτ : (σ.perturbedForm φ).IsKahler E) (x : M) :
    kahlerMetricTrace hτ hσ x = 2 * (n : ℝ) + kahlerLaplacian hσ φ x := by
  obtain ⟨c, hc00, hc11, hc01⟩ := exists_unitaryBasis hσ hn x
  have htr := kahlerMetricTrace_eq_two_mul_sum_unitary hτ hσ x hc00 hc11 hc01
  have hdel := sum_realIDelDelBar_eval₂_eq_half_kahlerLaplacian hσ φ x hc00 hc11 hc01
  have hpt (j : Fin n) :
      hτ.toContMDiffRiemannianMetric.inner x (c j) (c j) =
        1 + (realIDelDelBar E φ).eval₂ x (c j) (Complex.I • c j) := by
    let cj : TangentSpace 𝓘(ℝ, E) x := c j
    let Icj : TangentSpace 𝓘(ℝ, E) x := Complex.I • c j
    change hτ.toContMDiffRiemannianMetric.inner x cj cj =
      1 + (realIDelDelBar E φ).eval₂ x cj Icj
    rw [hτ.toContMDiffRiemannianMetric_inner,
      SmoothAlmostComplexStructure.ofComplexManifold_apply]
    change (σ.perturbedForm φ).eval₂ x cj Icj = _
    rw [SmoothTwoForm.perturbedForm_def, SmoothBundleForm.eval₂_add]
    have h1 : σ.eval₂ x cj Icj = 1 := by simpa only [↓reduceIte] using hc01 j j
    rw [h1]
  rw [htr]
  simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, hdel]
  ring

/-- Antisymmetry of `connDiff` under swapping the two Kähler metrics:
`connDiff hτ hσ = -connDiff hσ hτ`. -/
theorem connDiff_swap {σ τ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E) (hτ : τ.IsKahler E)
    (x : M) (u v : TangentSpace 𝓘(ℝ, E) x) :
    connDiff hτ hσ x u v = -connDiff hσ hτ x u v := by
  rw [connDiff_apply_eq_extend, connDiff_apply_eq_extend, neg_sub]

/-- **Algebraic derivative of `Δ_{g_σ} φ` from `T = ∇^τ - ∇^σ`**:
for `τ = σ + i∂∂̄ φ` Kähler and any `g_σ`-orthonormal basis `b` at `x`,
`d(Δ_{g_σ} φ)_x(w) = 2 ∑_a g_τ(T(w, b a), b a)`. -/
theorem mvfderiv_kahlerLaplacian_eq_two_mul_sum_connDiff {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsKahler E) {n : ℕ} (hn : Module.finrank ℂ E = n)
    (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (hτ : (σ.perturbedForm φ).IsKahler E)
    (x : M) {ι : Type*} [Fintype ι]
    (b : have : FiniteDimensional ℝ E := .trans ℝ ℂ E
      OrthonormalBasis ι ℝ (TangentSpace 𝓘(ℝ, E)
        (WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric x)))
    (w : TangentSpace 𝓘(ℝ, E) x) :
    mvfderiv 𝓘(ℝ, E) (kahlerLaplacian hσ φ) x w =
      2 * ∑ a, hτ.toContMDiffRiemannianMetric.inner x (connDiff hσ hτ x w (b a)) (b a) := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  have hfun : kahlerLaplacian hσ φ = kahlerMetricTrace hτ hσ - fun _ ↦ 2 * (n : ℝ) :=
    funext fun y ↦ by
      rw [Pi.sub_apply]
      linarith [kahlerMetricTrace_perturbedForm_eq hσ hn φ hτ y]
  have hdiff_tr : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (kahlerMetricTrace hτ hσ) x :=
    (contMDiff_kahlerMetricTrace hτ hσ).mdifferentiableAt (by simp)
  have hmvf : mvfderiv 𝓘(ℝ, E) (kahlerLaplacian hσ φ) x w =
      mvfderiv 𝓘(ℝ, E) (kahlerMetricTrace hτ hσ) x w := by
    rw [hfun]
    have hsub := hdiff_tr.hasMFDerivAt.sub (hasMFDerivAt_const (c := 2 * (n : ℝ))
      (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, ℝ)) (x := x))
    exact (congrArg (fun L : TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ ↦ L w) hsub.mfderiv).trans
      (sub_zero _)
  rw [hmvf, mvfderiv_kahlerMetricTrace_eq hτ hσ x b w]
  have hterm (a : ι) :
      hτ.toContMDiffRiemannianMetric.inner x (connDiff hτ hσ x w (b a)) (b a) =
        -hτ.toContMDiffRiemannianMetric.inner x (connDiff hσ hτ x w (b a)) (b a) := by
    let v : TangentSpace 𝓘(ℝ, E) x := b a
    change hτ.toContMDiffRiemannianMetric.inner x (connDiff hτ hσ x w v) v =
      -hτ.toContMDiffRiemannianMetric.inner x (connDiff hσ hτ x w v) v
    rw [connDiff_swap hσ hτ x w v]
    let _ := c3RB hτ
    exact inner_neg_left (connDiff hσ hτ x w v) v
  simp_rw [hterm, Finset.sum_neg_distrib]; ring

/-- Pointwise `C⁰` bound on `Δ_{g_σ} φ` from `g_τ ≤ C₂ g_σ`. -/
theorem abs_kahlerLaplacian_le_of_metric_upper_bound {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsKahler E) {n : ℕ} (hn : Module.finrank ℂ E = n)
    (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (hτ : (σ.perturbedForm φ).IsKahler E)
    (x : M) {C₂ : ℝ}
    (hup : ∀ v : TangentSpace 𝓘(ℝ, E) x,
      hτ.toContMDiffRiemannianMetric.inner x v v ≤
        C₂ * hσ.toContMDiffRiemannianMetric.inner x v v) :
    |kahlerLaplacian hσ φ x| ≤ 2 * (n : ℝ) * (C₂ + 1) := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let x' : KahlerSpace hσ := WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric x
  let b := stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, E) x')
  have htr_nn : 0 ≤ kahlerMetricTrace hτ hσ x := kahlerMetricTrace_nonneg hτ hσ x
  have htr_le : kahlerMetricTrace hτ hσ x ≤ 2 * (n : ℝ) * C₂ := by
    rw [kahlerMetricTrace_eq_sum hτ hσ x b]
    calc ∑ a, hτ.toContMDiffRiemannianMetric.inner x (b a) (b a)
        ≤ ∑ _a : Fin (Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) x')), C₂ :=
          Finset.sum_le_sum fun a _ ↦ by
            simpa only [kahlerInner_basis_self hσ x b a, mul_one] using hup (b a)
      _ = (Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) x') : ℝ) * C₂ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = 2 * (n : ℝ) * C₂ := by
          have hfr : Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) x') = 2 * n :=
            (TauCeti.finrank_tangentSpace (I := 𝓘(ℝ, E)) x').trans (finrank_real_eq_two_mul hn)
          rw [hfr, Nat.cast_mul, Nat.cast_ofNat]
  have heq := kahlerMetricTrace_perturbedForm_eq hσ hn φ hτ x
  rw [abs_le]; constructor <;> nlinarith

/-- Pointwise gradient bound on `Δ_{g_σ} φ` from `g_τ ≤ C₂ g_σ` and `S ≤ C_S`. -/
theorem abs_mvfderiv_kahlerLaplacian_le {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E)
    {n : ℕ} (hn : Module.finrank ℂ E = n) (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯)
    (hτ : (σ.perturbedForm φ).IsKahler E) (x : M) {C₂ C_S : ℝ} (hC₂ : 0 ≤ C₂) (hCS : 0 ≤ C_S)
    (hup : ∀ v : TangentSpace 𝓘(ℝ, E) x,
      hτ.toContMDiffRiemannianMetric.inner x v v ≤
        C₂ * hσ.toContMDiffRiemannianMetric.inner x v v)
    (hS : connDiffTauNormSq hσ hτ x ≤ C_S) (w : TangentSpace 𝓘(ℝ, E) x) :
    |mvfderiv 𝓘(ℝ, E) (kahlerLaplacian hσ φ) x w| ≤
      4 * (n : ℝ) * (C₂ * Real.sqrt C₂) * Real.sqrt C_S *
        Real.sqrt (hσ.toContMDiffRiemannianMetric.inner x w w) := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let x' : KahlerSpace hσ := WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric x
  let b := stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, E) x')
  rw [mvfderiv_kahlerLaplacian_eq_two_mul_sum_connDiff hσ hn φ hτ x b w, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  set B : ℝ := (C₂ * Real.sqrt C₂) * Real.sqrt C_S *
    Real.sqrt (hσ.toContMDiffRiemannianMetric.inner x w w)
  have hB_nn : 0 ≤ B := by positivity
  have hterm (a) :
      |hτ.toContMDiffRiemannianMetric.inner x (connDiff hσ hτ x w (b a)) (b a)| ≤ B := by
    have hgba : hτ.toContMDiffRiemannianMetric.inner x (b a) (b a) ≤ C₂ := by
      simpa only [kahlerInner_basis_self hσ x b a, mul_one] using hup (b a)
    have hT_sq : hτ.toContMDiffRiemannianMetric.inner x (connDiff hσ hτ x w (b a))
          (connDiff hσ hτ x w (b a)) ≤
        C₂ ^ 2 * C_S * hσ.toContMDiffRiemannianMetric.inner x w w := by
      have h1 := inner_connDiff_self_le_mul_connDiffTauNormSq hσ hτ x w (b a)
      have h2 : hτ.toContMDiffRiemannianMetric.inner x w w *
            hτ.toContMDiffRiemannianMetric.inner x (b a) (b a) ≤
          (C₂ * hσ.toContMDiffRiemannianMetric.inner x w w) * C₂ :=
        mul_le_mul (hup w) hgba (c3_inner_self_nonneg hτ x (b a))
          (mul_nonneg hC₂ (c3_inner_self_nonneg hσ x w))
      have h3 : hτ.toContMDiffRiemannianMetric.inner x w w *
            hτ.toContMDiffRiemannianMetric.inner x (b a) (b a) * connDiffTauNormSq hσ hτ x ≤
          ((C₂ * hσ.toContMDiffRiemannianMetric.inner x w w) * C₂) * C_S :=
        mul_le_mul h2 hS (by
          let bτ := stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, E)
            (WithMetric.toWithMetric hτ.toContMDiffRiemannianMetric x))
          rw [connDiffTauNormSq_eq_sum hσ hτ x bτ]
          exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
            c3_inner_self_nonneg hτ x _)
          (by positivity [c3_inner_self_nonneg hσ x w])
      exact h1.trans (h3.trans_eq (by ring))
    have hsq : |hτ.toContMDiffRiemannianMetric.inner x (connDiff hσ hτ x w (b a)) (b a)| ^ 2 ≤
        B ^ 2 := by
      rw [sq_abs]
      calc hτ.toContMDiffRiemannianMetric.inner x (connDiff hσ hτ x w (b a)) (b a) ^ 2
          ≤ hτ.toContMDiffRiemannianMetric.inner x (connDiff hσ hτ x w (b a))
                (connDiff hσ hτ x w (b a)) *
              hτ.toContMDiffRiemannianMetric.inner x (b a) (b a) :=
            c3_inner_sq_le hτ x _ _
        _ ≤ (C₂ ^ 2 * C_S * hσ.toContMDiffRiemannianMetric.inner x w w) * C₂ :=
            mul_le_mul hT_sq hgba (c3_inner_self_nonneg hτ x (b a))
              (by positivity [c3_inner_self_nonneg hσ x w])
        _ = B ^ 2 := by
            dsimp only [B]
            rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hC₂, Real.sq_sqrt hCS,
              Real.sq_sqrt (c3_inner_self_nonneg hσ x w)]
            ring
    nlinarith [abs_nonneg (hτ.toContMDiffRiemannianMetric.inner x (connDiff hσ hτ x w (b a)) (b a))]
  have hsum : |∑ a, hτ.toContMDiffRiemannianMetric.inner x (connDiff hσ hτ x w (b a)) (b a)| ≤
      2 * (n : ℝ) * B := by
    calc |∑ a, hτ.toContMDiffRiemannianMetric.inner x (connDiff hσ hτ x w (b a)) (b a)|
        ≤ ∑ a, |hτ.toContMDiffRiemannianMetric.inner x (connDiff hσ hτ x w (b a)) (b a)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _a : Fin (Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) x')), B :=
          Finset.sum_le_sum fun a _ ↦ hterm a
      _ = (Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) x') : ℝ) * B := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = 2 * (n : ℝ) * B := by
          have hfr : Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) x') = 2 * n :=
            (TauCeti.finrank_tangentSpace (I := 𝓘(ℝ, E)) x').trans (finrank_real_eq_two_mul hn)
          rw [hfr, Nat.cast_mul, Nat.cast_ofNat]
  dsimp only [B] at hsum; linarith

end LaplacianGradient

/-! ### Part 3: Uniform `C^{2,α}` A Priori Estimate on the Continuity Path -/

section ContinuityC2Alpha

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

/-- If the ambient `RiemannianBundle` on `M` agrees pointwise with `g_σ`, then
`kahlerLaplacian hσ u x` agrees with `Manifold.laplaceBeltrami 𝓘(ℝ, E) u x`. -/
theorem kahlerLaplacian_eq_laplaceBeltrami_of_inner_eq {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsKahler E)
    (hg : ∀ (x : M) (u v : TangentSpace 𝓘(ℝ, E) x),
      inner ℝ u v = hσ.toContMDiffRiemannianMetric.inner x u v)
    {u : M → ℝ} {x : M} (hu : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 u x) :
    kahlerLaplacian hσ u x = Manifold.laplaceBeltrami 𝓘(ℝ, E) u x := by
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E
      (fun y : KahlerSpace hσ ↦ TangentSpace 𝓘(ℝ, E) y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hiso : IsLocalRiemannianIsometry 𝓘(ℝ, E) 𝓘(ℝ, E)
      (WithMetric.ofWithMetric : KahlerSpace hσ → M) := by
    refine ⟨WithMetric.contMDiff_ofWithMetric, fun y ↦ ?_, fun y a b ↦ ?_⟩
    · rw [WithMetric.mfderiv_ofWithMetric]; exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩
    · rw [hg, WithMetric.inner_def]
  let x' : KahlerSpace hσ := WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric x
  let eIso : TangentSpace 𝓘(ℝ, E) x ≃ₗᵢ[ℝ] TangentSpace 𝓘(ℝ, E) x' :=
    { toLinearEquiv :=
        { toFun := fun v : TangentSpace 𝓘(ℝ, E) x ↦ (v : TangentSpace 𝓘(ℝ, E) x')
          invFun := fun v : TangentSpace 𝓘(ℝ, E) x' ↦ (v : TangentSpace 𝓘(ℝ, E) x)
          map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
      norm_map' := fun v ↦ by
        let v' : TangentSpace 𝓘(ℝ, E) x' := v
        have hsq : ‖v'‖ ^ 2 = ‖v‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq v', ← real_inner_self_eq_norm_sq v, hg]
          have hw := WithMetric.inner_def (g := hσ.toContMDiffRiemannianMetric) (x := x') v' v'
          rw [WithMetric.mfderiv_ofWithMetric_apply] at hw; exact hw
        change ‖v'‖ = ‖v‖; nlinarith [norm_nonneg v', norm_nonneg v] }
  let b := stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, E) x)
  change Manifold.laplaceBeltrami 𝓘(ℝ, E) (u ∘ WithMetric.ofWithMetric) x' =
    Manifold.laplaceBeltrami 𝓘(ℝ, E) u x
  rw [Manifold.laplaceBeltrami_eq_sum_hessian 𝓘(ℝ, E) _ x' (b.map eIso),
    Manifold.laplaceBeltrami_eq_sum_hessian 𝓘(ℝ, E) u x b]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h := hiso.hessian_comp (x := x') hu (b.map eIso i) (b.map eIso i)
  rw [WithMetric.mfderiv_ofWithMetric_apply] at h
  exact h

/-- Converting global `C⁰` and `C¹` bounds on `Δ_{g_σ} φ` into a uniform `C^{0,α}(M)` bound on
`laplaceBeltramiCLM A α hα1 (ofSmooth φ)`. -/
theorem exists_norm_laplaceBeltramiCLM_bound_of_c0_c1 {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsKahler E)
    (hg : ∀ (x : M) (u v : TangentSpace 𝓘(ℝ, E) x),
      inner ℝ u v = hσ.toContMDiffRiemannianMetric.inner x u v)
    (A : PrecompactAtlas E M) {α : ℝ≥0} (hα1 : α ≤ 1) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (C₀ C₁ : ℝ), 0 ≤ C₀ → 0 ≤ C₁ →
        (∀ x, |kahlerLaplacian hσ φ x| ≤ C₀) →
        (∀ (x : M) (w : TangentSpace 𝓘(ℝ, E) x),
          |mvfderiv 𝓘(ℝ, E) (kahlerLaplacian hσ φ) x w| ≤
            C₁ * Real.sqrt (hσ.toContMDiffRiemannianMetric.inner x w w)) →
        ‖laplaceBeltramiCLM A α hα1 (ManifoldC2Alpha.ofSmooth A α hα1 φ)‖ ≤ C₀ + K * C₁ := by
  have : IsManifold 𝓘(ℝ, E) (∞ + 1) M := by simpa using (inferInstance : IsManifold 𝓘(ℝ, E) ∞ M)
  let e : E ≃L[ℝ] (Fin (Module.finrank ℝ E) → ℝ) :=
    (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv
  have hcoord (v : E) (k : Fin (Module.finrank ℝ E)) :
      |(Module.finBasis ℝ E).repr v k| ≤ ‖(e : E →L[ℝ] (Fin (Module.finrank ℝ E) → ℝ))‖ * ‖v‖ := by
    have h1 : |e v k| ≤ ‖e v‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm (e v) k
    exact h1.trans ((e : E →L[ℝ] (Fin (Module.finrank ℝ E) → ℝ)).le_opNorm v)
  have hchart (i : Fin A.N) : ∃ G : ℝ, 0 ≤ G ∧
      ∀ y ∈ A.innerClosedBall i,
        ∑ k : Fin (Module.finrank ℝ E),
          Real.sqrt (Riemannian.Tensor.chartGramMatrix (I := 𝓘(ℝ, E)) (A.pt i)
            ((A.chart i).symm y) k k) ≤ G := by
    have hcont_k (k : Fin (Module.finrank ℝ E)) :
        ContinuousOn (fun y : E ↦
          Real.sqrt (Riemannian.Tensor.chartGramMatrix (I := 𝓘(ℝ, E)) (A.pt i)
            ((A.chart i).symm y) k k)) (A.innerClosedBall i) := by
      have hcm := (Riemannian.Tensor.contMDiffOn_chartGramMatrix_entry (I := 𝓘(ℝ, E)) (n := ∞)
        (A.pt i) k k).continuousOn
      have hcomp : ContinuousOn (fun y : E ↦
          Riemannian.Tensor.chartGramMatrix (I := 𝓘(ℝ, E)) (A.pt i) ((A.chart i).symm y) k k)
          (A.innerClosedBall i) :=
        hcm.comp ((continuousOn_extChartAt_symm (I := 𝓘(ℝ, E)) (A.pt i)).mono
          (A.innerClosedBall_subset_target i)) fun y hy ↦ by
            have hsrc := A.symm_mem_source_of_mem_innerClosedBall hy
            simpa only [TangentBundle.trivializationAt_baseSet, extChartAt_source] using hsrc
      exact Real.continuous_sqrt.comp_continuousOn hcomp
    have hcont_sum : ContinuousOn (fun y : E ↦ ∑ k : Fin (Module.finrank ℝ E),
        Real.sqrt (Riemannian.Tensor.chartGramMatrix (I := 𝓘(ℝ, E)) (A.pt i)
          ((A.chart i).symm y) k k)) (A.innerClosedBall i) :=
      continuousOn_finset_sum_aux fun k _ ↦ hcont_k k
    obtain ⟨G, hG⟩ := (isCompact_closedBall (A.center i) (A.rad i)).exists_bound_of_continuousOn
      hcont_sum
    refine ⟨max G 0, le_max_right G 0, fun y hy ↦ ?_⟩
    have h1 : ∑ k : Fin (Module.finrank ℝ E),
        Real.sqrt (Riemannian.Tensor.chartGramMatrix (I := 𝓘(ℝ, E)) (A.pt i)
          ((A.chart i).symm y) k k) ≤
        ‖∑ k : Fin (Module.finrank ℝ E),
          Real.sqrt (Riemannian.Tensor.chartGramMatrix (I := 𝓘(ℝ, E)) (A.pt i)
            ((A.chart i).symm y) k k)‖ := by
      rw [Real.norm_eq_abs]; exact le_abs_self _
    exact h1.trans ((hG y hy).trans (le_max_left G 0))
  choose G hG_nn hG_le using hchart
  let Ki : Fin A.N → ℝ≥0 := fun i ↦
    (2 * A.rad i).toNNReal ^ (1 - (α : ℝ)) *
      (‖(e : E →L[ℝ] (Fin (Module.finrank ℝ E) → ℝ))‖₊ * (G i).toNNReal)
  let Knn : ℝ≥0 := Finset.univ.sup Ki
  refine ⟨(Knn : ℝ), NNReal.coe_nonneg Knn, fun φ C₀ C₁ hC₀ hC₁ hΔ₀ hΔ₁ ↦ ?_⟩
  let u := ManifoldC2Alpha.ofSmooth A α hα1 φ
  let f : M → ℝ := kahlerLaplacian hσ φ
  have hf_eq : f = Manifold.laplaceBeltrami 𝓘(ℝ, E) (φ : M → ℝ) :=
    funext fun x ↦ kahlerLaplacian_eq_laplaceBeltrami_of_inner_eq hσ hg
      ((φ.contMDiff.of_le (by simp)).contMDiffAt)
  have hf_sm : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f := by
    rw [hf_eq]
    exact Manifold.contMDiff_laplaceBeltrami (n := ∞) (m := ∞) (k := ∞) (by simp) (by simp)
      (φ.contMDiff.of_le (by simp))
  have hlap_eq (x : M) : laplaceBeltramiCLM A α hα1 u x = f x := by
    rw [laplaceBeltramiCLM_apply]
    have hu_eq : (u : M → ℝ) = (φ : M → ℝ) := funext (ManifoldC2Alpha.ofSmooth_apply A α hα1 φ)
    rw [hu_eq, ← hf_eq]
  refine (ManifoldC0Alpha.norm_le_iff (by positivity)).2 fun i ↦ ?_
  have hval_eq (y : ↥(A.innerClosedBall i)) :
      ((laplaceBeltramiCLM A α hα1 u).chartVal i) y = f ((A.chart i).symm y.1) := by
    rw [ManifoldC0Alpha.chartVal_apply, hlap_eq]
  have hsup : ‖((laplaceBeltramiCLM A α hα1 u).chartVal i).toBoundedContinuousFunction‖ ≤ C₀ :=
    (BoundedContinuousFunction.norm_le hC₀).2 fun y ↦ by
      rw [HolderSpace.toBoundedContinuousFunction_apply, hval_eq, Real.norm_eq_abs]
      exact hΔ₀ _
  have hcd1 : ContDiffOn ℝ 1 (f ∘ (A.chart i).symm) (A.chart i).target :=
    contMDiffOn_iff_contDiffOn.mp ((hf_sm.comp_contMDiffOn
      (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (A.pt i))).of_le (by simp))
  let Lnn : ℝ≥0 := ‖(e : E →L[ℝ] (Fin (Module.finrank ℝ E) → ℝ))‖₊ * (G i).toNNReal * C₁.toNNReal
  have hL_coe : (Lnn : ℝ) =
      ‖(e : E →L[ℝ] (Fin (Module.finrank ℝ E) → ℝ))‖ * G i * C₁ := by
    dsimp only [Lnn]; push_cast
    rw [Real.coe_toNNReal _ (hG_nn i), Real.coe_toNNReal _ hC₁]
  have hfd_le (y : E) (hy : y ∈ A.innerClosedBall i) :
      ‖fderiv ℝ (f ∘ (A.chart i).symm) y‖ ≤ (Lnn : ℝ) := by
    rw [hL_coe]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity [hG_nn i]) fun v ↦ ?_
    let x := (A.chart i).symm y
    have hyt : y ∈ (A.chart i).target := A.innerClosedBall_subset_target i hy
    have hxs : x ∈ (chartAt E (A.pt i)).source := by
      simpa only [extChartAt_source] using (A.chart i).map_target hyt
    have hxy : A.chart i x = y := (A.chart i).right_inv hyt
    have hexp : fderiv ℝ (f ∘ (A.chart i).symm) y v =
        ∑ k : Fin (Module.finrank ℝ E),
          (Module.finBasis ℝ E).repr v k *
            fderiv ℝ (f ∘ (A.chart i).symm) y (Module.finBasis ℝ E k) := by
      conv_lhs => rw [← (Module.finBasis ℝ E).sum_repr v]
      simp only [map_sum, map_smul, smul_eq_mul]
    rw [Real.norm_eq_abs, hexp]
    have hterm (k : Fin (Module.finrank ℝ E)) :
        |fderiv ℝ (f ∘ (A.chart i).symm) y (Module.finBasis ℝ E k)| ≤
          C₁ * Real.sqrt (Riemannian.Tensor.chartGramMatrix (I := 𝓘(ℝ, E)) (A.pt i) x k k) := by
      have hmv := Riemannian.Tensor.mvfderiv_chartLocalFrame (I := 𝓘(ℝ, E)) (A.pt i) hxs
        (hf_sm.mdifferentiableAt (x := x) (by simp)) k
      rw [show extChartAt 𝓘(ℝ, E) (A.pt i) x = y from hxy] at hmv
      rw [← hmv]
      have hgram : Riemannian.Tensor.chartGramMatrix (I := 𝓘(ℝ, E)) (A.pt i) x k k =
          hσ.toContMDiffRiemannianMetric.inner x
            (Riemannian.Tensor.chartLocalFrame (I := 𝓘(ℝ, E)) (A.pt i) k x)
            (Riemannian.Tensor.chartLocalFrame (I := 𝓘(ℝ, E)) (A.pt i) k x) := by
        rw [Riemannian.Tensor.chartGramMatrix_apply, hg]
      rw [hgram]; exact hΔ₁ x _
    calc |∑ k, (Module.finBasis ℝ E).repr v k *
            fderiv ℝ (f ∘ (A.chart i).symm) y (Module.finBasis ℝ E k)|
        ≤ ∑ k, |(Module.finBasis ℝ E).repr v k *
            fderiv ℝ (f ∘ (A.chart i).symm) y (Module.finBasis ℝ E k)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k, (‖(e : E →L[ℝ] (Fin (Module.finrank ℝ E) → ℝ))‖ * ‖v‖) *
            (C₁ * Real.sqrt (Riemannian.Tensor.chartGramMatrix (I := 𝓘(ℝ, E)) (A.pt i) x k k)) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [abs_mul]
          exact mul_le_mul (hcoord v k) (hterm k) (abs_nonneg _) (by positivity)
      _ = ‖(e : E →L[ℝ] (Fin (Module.finrank ℝ E) → ℝ))‖ *
            (∑ k, Real.sqrt (Riemannian.Tensor.chartGramMatrix (I := 𝓘(ℝ, E)) (A.pt i) x k k)) *
            C₁ * ‖v‖ := by
          rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ ≤ ‖(e : E →L[ℝ] (Fin (Module.finrank ℝ E) → ℝ))‖ * G i * C₁ * ‖v‖ := by
          have hsum_le := hG_le i y hy
          have hnn : 0 ≤ ‖(e : E →L[ℝ] (Fin (Module.finrank ℝ E) → ℝ))‖ := norm_nonneg _
          have hvn : 0 ≤ ‖v‖ := norm_nonneg v
          gcongr
  have hlip : LipschitzOnWith Lnn (f ∘ (A.chart i).symm) (A.innerClosedBall i) :=
    lipschitzOnWith_of_contDiffOn_bound (isOpen_extChartAt_target _)
      (A.innerClosedBall_subset_target i) (convex_closedBall _ _)
      (uniqueDiffOn_closedBall_pos _ (A.rad_pos i)) hcd1 hfd_le
  have hdiam (y : E) (hy : y ∈ A.innerClosedBall i) (z : E) (hz : z ∈ A.innerClosedBall i) :
      dist y z ≤ ((2 * A.rad i).toNNReal : ℝ) := by
    rw [Real.coe_toNNReal _ (by linarith [A.rad_pos i])]
    rw [mem_closedBall] at hy hz
    linarith [dist_triangle_right y z (A.center i)]
  have hholOn := holderOnWith_of_lipschitzOnWith_diam hα1 hlip hdiam
  have hhol : HolderWith ((2 * A.rad i).toNNReal ^ (1 - (α : ℝ)) * Lnn) α
      (((laplaceBeltramiCLM A α hα1 u).chartVal i).toBoundedContinuousFunction :
        ↥(A.innerClosedBall i) → ℝ) := fun y z ↦ by
    rw [HolderSpace.toBoundedContinuousFunction_apply,
      HolderSpace.toBoundedContinuousFunction_apply, hval_eq y, hval_eq z, Subtype.edist_eq]
    exact hholOn y.1 y.2 z.1 z.2
  have hsem_nn :
      nnHolderNorm α (((laplaceBeltramiCLM A α hα1 u).chartVal i).toBoundedContinuousFunction :
        ↥(A.innerClosedBall i) → ℝ) ≤ Knn * C₁.toNNReal := by
    refine hhol.nnholderNorm_le.trans ?_
    have hKi : Ki i ≤ Knn := Finset.le_sup (f := Ki) (Finset.mem_univ i)
    calc (2 * A.rad i).toNNReal ^ (1 - (α : ℝ)) * Lnn
        = Ki i * C₁.toNNReal := by dsimp only [Ki, Lnn]; ring
      _ ≤ Knn * C₁.toNNReal := mul_le_mul_of_nonneg_right hKi zero_le
  have hsem : (nnHolderNorm α
      (((laplaceBeltramiCLM A α hα1 u).chartVal i).toBoundedContinuousFunction :
        ↥(A.innerClosedBall i) → ℝ) : ℝ) ≤ (Knn : ℝ) * C₁ := by
    have h1 := NNReal.coe_le_coe.2 hsem_nn
    push_cast at h1
    rwa [Real.coe_toNNReal _ hC₁] at h1
  rw [HolderSpace.norm_def]
  linarith

/-- **Uniform metric equivalence and `C^{2,α}(M)` a priori estimate along the Bando–Mabuchi
continuity path**: on a compact Hausdorff Kähler–Einstein Fano manifold `(M, σ)` with
`Ric(σ) = σ`, for every `0 < α < 1` and `C⁰` bound `B₀`, there exist `c₁ > 0`, `C₂ > 0`, and
`C_hol > 0` depending only on `(M, σ, A, α, B₀)` such that every solution `(t, φ)` with
`t ∈ [0, 1]`, `|φ| ≤ B₀`, and `τ^n / σ^n = exp(-t φ)` satisfies both `c₁ g_σ ≤ g_τ ≤ C₂ g_σ`
and `‖ManifoldC2Alpha.ofSmooth A α hα1.le φ‖ ≤ C_hol`. -/
theorem exists_c2Alpha_and_metric_bound_of_continuity_mongeAmpere
    [CompactSpace M] [T2Space M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E) {n : ℕ} (hn : Module.finrank ℂ E = n)
    (hKE : PaperLib.Geometry.Complex.IsKahlerEinstein hσ 1)
    (hg : ∀ (x : M) (u v : TangentSpace 𝓘(ℝ, E) x),
      inner ℝ u v = hσ.toContMDiffRiemannianMetric.inner x u v)
    (A : PrecompactAtlas E M) {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1) (B₀ : ℝ) :
    ∃ (c₁ C₂ C_hol : ℝ), 0 < c₁ ∧ 0 < C₂ ∧ 0 < C_hol ∧
      ∀ (t : ℝ), 0 ≤ t → t ≤ 1 →
        ∀ (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (hτ : (σ.perturbedForm φ).IsKahler E),
          (∀ x, |φ x| ≤ B₀) →
          (∀ x, volumeRatioFun σ (σ.perturbedForm φ) hn x = Real.exp (-t * φ x)) →
          (∀ (x : M) (v : TangentSpace 𝓘(ℝ, E) x),
            c₁ * hσ.toContMDiffRiemannianMetric.inner x v v ≤
                hτ.toContMDiffRiemannianMetric.inner x v v ∧
              hτ.toContMDiffRiemannianMetric.inner x v v ≤
                C₂ * hσ.toContMDiffRiemannianMetric.inner x v v) ∧
          ‖ManifoldC2Alpha.ofSmooth A α hα1.le φ‖ ≤ C_hol := by
  obtain ⟨c₁, C₂, C_S, hc₁, hC₂, hCS, hCalabi⟩ := exists_connDiffTauNormSq_bound hσ hn hKE B₀
  obtain ⟨K, hK, hLapNorm⟩ := exists_norm_laplaceBeltramiCLM_bound_of_c0_c1 hσ hg A hα1.le
  let C₀ : ℝ := 2 * (n : ℝ) * (C₂ + 1)
  let C₁ : ℝ := 4 * (n : ℝ) * (C₂ * Real.sqrt C₂) * Real.sqrt C_S
  have hC₀_nn : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  have hC₁_nn : 0 ≤ C₁ := by dsimp only [C₁]; positivity
  let B₀' : ℝ := max B₀ 0
  let B₁ : ℝ := C₀ + K * C₁
  obtain ⟨C_hol, hC_hol, hSchauder⟩ :=
    exists_c2Alpha_bound_of_laplace_c0_bound A hα0 hα1 B₀' B₁
  refine ⟨c₁, C₂, C_hol, hc₁, hC₂, hC_hol, fun t ht0 ht1 φ hτ hφ_le hMA ↦ ?_⟩
  obtain ⟨hmet, hS_le⟩ := hCalabi t ht0 ht1 φ hτ hφ_le hMA
  refine ⟨hmet, ?_⟩
  have hΔ₀ (x : M) : |kahlerLaplacian hσ φ x| ≤ C₀ :=
    abs_kahlerLaplacian_le_of_metric_upper_bound hσ hn φ hτ x fun v ↦ (hmet x v).2
  have hΔ₁ (x : M) (w : TangentSpace 𝓘(ℝ, E) x) :
      |mvfderiv 𝓘(ℝ, E) (kahlerLaplacian hσ φ) x w| ≤
        C₁ * Real.sqrt (hσ.toContMDiffRiemannianMetric.inner x w w) :=
    abs_mvfderiv_kahlerLaplacian_le hσ hn φ hτ x hC₂.le hCS (fun v ↦ (hmet x v).2) (hS_le x) w
  have hLap_le : ‖laplaceBeltramiCLM A α hα1.le (ManifoldC2Alpha.ofSmooth A α hα1.le φ)‖ ≤ B₁ :=
    hLapNorm φ C₀ C₁ hC₀_nn hC₁_nn hΔ₀ hΔ₁
  have hc0_eq : c0Norm (ManifoldC2Alpha.ofSmooth A α hα1.le φ : M → ℝ) = c0Norm φ := by
    congr 1; funext x; exact ManifoldC2Alpha.ofSmooth_apply A α hα1.le φ x
  have hc0_le : c0Norm (ManifoldC2Alpha.ofSmooth A α hα1.le φ : M → ℝ) ≤ B₀' := by
    rw [hc0_eq]
    exact c0Norm_le_of_forall_abs_le (le_max_right B₀ 0) fun x ↦ (hφ_le x).trans (le_max_left B₀ 0)
  exact hSchauder (ManifoldC2Alpha.ofSmooth A α hα1.le φ) hc0_le hLap_le

/-- **Uniform `C^{2,α}(M)` a priori estimate along the Bando–Mabuchi continuity path**:
given a uniform `C⁰` bound `B₀`, every continuity-path solution `(t, φ)` (`t ∈ [0, 1]`,
`τ^n / σ^n = exp(-t φ)`) satisfies `‖ManifoldC2Alpha.ofSmooth A α hα1.le φ‖ ≤ C₂`. -/
theorem exists_c2Alpha_bound_of_continuity_mongeAmpere
    [CompactSpace M] [T2Space M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E) {n : ℕ} (hn : Module.finrank ℂ E = n)
    (hKE : PaperLib.Geometry.Complex.IsKahlerEinstein hσ 1)
    (hg : ∀ (x : M) (u v : TangentSpace 𝓘(ℝ, E) x),
      inner ℝ u v = hσ.toContMDiffRiemannianMetric.inner x u v)
    (A : PrecompactAtlas E M) {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1) (B₀ : ℝ) :
    ∃ C₂ : ℝ, 0 < C₂ ∧
      ∀ (t : ℝ), 0 ≤ t → t ≤ 1 →
        ∀ (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯),
          (σ.perturbedForm φ).IsKahler E →
          (∀ x, |φ x| ≤ B₀) →
          (∀ x, volumeRatioFun σ (σ.perturbedForm φ) hn x = Real.exp (-t * φ x)) →
          ‖ManifoldC2Alpha.ofSmooth A α hα1.le φ‖ ≤ C₂ := by
  obtain ⟨_, _, C_hol, _, _, hC_hol, hEst⟩ :=
    exists_c2Alpha_and_metric_bound_of_continuity_mongeAmpere hσ hn hKE hg A hα0 hα1 B₀
  exact ⟨C_hol, hC_hol, fun t ht0 ht1 φ hτ hφ hMA ↦ (hEst t ht0 ht1 φ hτ hφ hMA).2⟩

end ContinuityC2Alpha

end BandoMabuchi
end TauCeti

end
