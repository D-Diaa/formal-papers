/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.BandoMabuchi.KahlerIntegration
public import TauCeti.Analysis.InnerProductSpace.Trace.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

import Mathlib.Analysis.InnerProductSpace.CanonicalTensor
import TauCeti.Geometry.Manifold.Riemannian.Hessian.WithMetric
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.AddOneForm
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Metric
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Trace
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.ChartGram
import TauCeti.Geometry.Manifold.VectorBundle.Tensoriality

/-!
# Connection Difference Tensor and Trace Quantities for the Chern–Lu Inequality

Under standard Lean axioms, coordinate-free foundations for the Chern–Lu Bochner identity on a
Kähler manifold:

1. **Connection difference tensor `T = ∇^τ - ∇^σ`**: symmetry (`connDiff_comm`), `J`-bilinearity
   (`connDiff_apply_J_left`, `connDiff_apply_J_right`, `connDiff_apply_J_J`), trace vanishing
   identities (`sum_connDiff_self_eq_zero`, `sum_connDiff_connDiff_eq_zero`), covariant derivative
   `∇^τ T` (`derivConnDiff`), curvature difference formula `R^τ - R^σ`
   (`curvatureTensor_sub_eq_derivConnDiff`), and its contraction
   (`sum_derivConnDiff_eq_sum_curvatureTensor_sub`).
2. **Trace quantities**: `kahlerMetricTrace` (`tr_{g_τ} g_σ`), smoothness, first derivative
   `mvfderiv_kahlerMetricTrace_eq`, potential identity `Δ_{g_τ}(-φ) = tr_{g_τ} g_σ - 2 n`,
   connection norm squares (`connDiffNormSq`, `connDiffTauNormSq`), `ricciTrace`, and
   `curvatureTrace` together with basis-independence and curvature-contraction identities.
-/

@[expose] public section
noncomputable section

open Bundle FiberBundle VectorField CovariantDerivative Set
open scoped ContDiff Manifold RealInnerProductSpace Topology TauCeti.ComplexManifold

namespace TauCeti
namespace BandoMabuchi

section Helpers

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

@[instance_reducible]
private def kahlerRB {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E) :
    RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
  ⟨hσ.toContMDiffRiemannianMetric.toRiemannianMetric⟩

private theorem kahlerCMDRB {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E) :
    let _ := kahlerRB hσ
    IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
  let _ := kahlerRB hσ; Bundle.instIsContMDiffRiemannianBundle hσ.toContMDiffRiemannianMetric

private theorem kahlerRB_inner {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E) (x : M)
    (u v : TangentSpace 𝓘(ℝ, E) x) :
    let _ := kahlerRB hσ; ⟪u, v⟫ = hσ.toContMDiffRiemannianMetric.inner x u v := rfl

private theorem gM_self_nonneg {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E) (x : M)
    (v : TangentSpace 𝓘(ℝ, E) x) : 0 ≤ hσ.toContMDiffRiemannianMetric.inner x v v := by
  let _ := kahlerRB hσ; rw [← kahlerRB_inner hσ]; exact real_inner_self_nonneg

private theorem gM_comm {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E) (x : M)
    (u v : TangentSpace 𝓘(ℝ, E) x) :
    hσ.toContMDiffRiemannianMetric.inner x u v = hσ.toContMDiffRiemannianMetric.inner x v u := by
  let _ := kahlerRB hσ; rw [← kahlerRB_inner hσ, ← kahlerRB_inner hσ, real_inner_comm]

omit [FiniteDimensional ℂ E] in
/-- Evaluation of `unitaryRealBasis c` on the real (`q = 0`) index of complex slot `j`. -/
theorem unitaryRealBasis_eval_zero {n : ℕ} (c : Module.Basis (Fin n) ℂ E) (j : Fin n) :
    unitaryRealBasis c (complexRealIndexEquiv n (j, 0)) = c j := by
  change (c.complexToReal.reindex (complexRealIndexEquiv n)) (complexRealIndexEquiv n (j, 0)) = c j
  rw [Module.Basis.reindex_apply, Equiv.symm_apply_apply]; simp

omit [FiniteDimensional ℂ E] in
/-- Evaluation of `unitaryRealBasis c` on the imaginary (`q = 1`) index of complex slot `j`. -/
theorem unitaryRealBasis_eval_one {n : ℕ} (c : Module.Basis (Fin n) ℂ E) (j : Fin n) :
    unitaryRealBasis c (complexRealIndexEquiv n (j, 1)) = Complex.I • c j := by
  change (c.complexToReal.reindex (complexRealIndexEquiv n))
    (complexRealIndexEquiv n (j, 1)) = Complex.I • c j
  rw [Module.Basis.reindex_apply, Equiv.symm_apply_apply]; simp

private def toKahlerSpaceLIE {τ : SmoothTwoForm 𝓘(ℝ, E) M} (hτ : τ.IsKahler E) (x : M) :
    have : FiniteDimensional ℝ E := .trans ℝ ℂ E
    let _ := kahlerRB hτ
    TangentSpace 𝓘(ℝ, E) x ≃ₗᵢ[ℝ]
      TangentSpace 𝓘(ℝ, E) (WithMetric.toWithMetric hτ.toContMDiffRiemannianMetric x) :=
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let _ := kahlerRB hτ
  let x' : KahlerSpace hτ := WithMetric.toWithMetric hτ.toContMDiffRiemannianMetric x
  { toLinearEquiv :=
      { toFun := fun v : TangentSpace 𝓘(ℝ, E) x ↦ (v : TangentSpace 𝓘(ℝ, E) x')
        invFun := fun v : TangentSpace 𝓘(ℝ, E) x' ↦ (v : TangentSpace 𝓘(ℝ, E) x)
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    norm_map' := fun v ↦ by
      let v' : TangentSpace 𝓘(ℝ, E) x' := v
      have hsq : ‖v'‖ ^ 2 = ‖v‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq v', ← real_inner_self_eq_norm_sq v]
        have hw := WithMetric.inner_def (g := hτ.toContMDiffRiemannianMetric) (x := x') v' v'
        rw [WithMetric.mfderiv_ofWithMetric_apply] at hw; exact hw
      have h1 : 0 ≤ ‖v'‖ := norm_nonneg _; have h2 : 0 ≤ ‖v‖ := norm_nonneg _
      change ‖v'‖ = ‖v‖; nlinarith }

/-- `J`-invariance of the Kähler metric inner product: `g_σ(J u, J v) = g_σ(u, v)`. -/
theorem kahlerMetric_inner_J_J {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E)
    (x : M) (u v : TangentSpace 𝓘(ℝ, E) x) :
    hσ.toContMDiffRiemannianMetric.inner x
        (SmoothAlmostComplexStructure.ofComplexManifold E M x u)
        (SmoothAlmostComplexStructure.ofComplexManifold E M x v) =
      hσ.toContMDiffRiemannianMetric.inner x u v := by
  rw [hσ.toContMDiffRiemannianMetric_inner, hσ.toContMDiffRiemannianMetric_inner]
  exact SmoothTwoForm.invariant_iff.mp hσ.invariant x u _

/-- Skew-adjointness of `J` for the Kähler metric: `g_σ(J u, v) = -g_σ(u, J v)`. -/
theorem kahlerMetric_inner_J_left {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E)
    (x : M) (u v : TangentSpace 𝓘(ℝ, E) x) :
    hσ.toContMDiffRiemannianMetric.inner x
        (SmoothAlmostComplexStructure.ofComplexManifold E M x u) v =
      -hσ.toContMDiffRiemannianMetric.inner x u
        (SmoothAlmostComplexStructure.ofComplexManifold E M x v) := by
  let J := SmoothAlmostComplexStructure.ofComplexManifold E M
  have h := kahlerMetric_inner_J_J hσ x u (J x v)
  change hσ.toContMDiffRiemannianMetric.inner x (J x u) (J x (J x v)) =
    hσ.toContMDiffRiemannianMetric.inner x u (J x v) at h
  rw [J.apply_apply] at h
  have hneg : hσ.toContMDiffRiemannianMetric.inner x (J x u) (-v) =
      -hσ.toContMDiffRiemannianMetric.inner x (J x u) v := by
    let _ := kahlerRB hσ; rw [← kahlerRB_inner hσ, ← kahlerRB_inner hσ, inner_neg_right]
  change hσ.toContMDiffRiemannianMetric.inner x (J x u) v = _; linarith

/-- Matrix entries of a Kähler metric in a simultaneously diagonalizing complex basis `c`. -/
theorem simultaneousUnitaryBasis_inner {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E)
    {n : ℕ} (x : M) {c : Module.Basis (Fin n) ℂ E} {lam : Fin n → ℝ}
    (hs00 : ∀ i j, σ.eval₂ x (c i) (c j) = 0)
    (hs11 : ∀ i j, σ.eval₂ x (Complex.I • c i) (Complex.I • c j) = 0)
    (hs01 : ∀ i j, σ.eval₂ x (c i) (Complex.I • c j) = if i = j then lam i else 0)
    (p q : Fin (2 * n)) :
    hσ.toContMDiffRiemannianMetric.inner x (unitaryRealBasis c p) (unitaryRealBasis c q) =
      if p = q then lam ⟨p.val / 2, by omega⟩ else 0 := by
  let vp : TangentSpace 𝓘(ℝ, E) x := unitaryRealBasis c p
  let vq : TangentSpace 𝓘(ℝ, E) x := unitaryRealBasis c q
  change hσ.toContMDiffRiemannianMetric.inner x vp vq = _
  rw [hσ.toContMDiffRiemannianMetric_inner, SmoothAlmostComplexStructure.ofComplexManifold_apply]
  change σ.eval₂ x (unitaryRealBasis c p) (Complex.I • unitaryRealBasis c q) = _
  simp only [unitaryRealBasis_symm_eq]
  have hsame (hpq_mod : p.val % 2 = q.val % 2) :
      (if (⟨p.val / 2, by omega⟩ : Fin n) = ⟨q.val / 2, by omega⟩
        then lam ⟨p.val / 2, by omega⟩ else 0) =
      if p = q then lam ⟨p.val / 2, by omega⟩ else 0 := by
    by_cases hdiv : p.val / 2 = q.val / 2
    · have hpq : p = q := Fin.ext (by omega); simp only [hpq, ↓reduceIte]
    · have hpq : p ≠ q := fun h ↦ hdiv (congrArg (fun r : Fin (2 * n) ↦ r.val / 2) h)
      have hfin : (⟨p.val / 2, by omega⟩ : Fin n) ≠ ⟨q.val / 2, by omega⟩ :=
        fun h ↦ hdiv (congrArg Fin.val h)
      simp only [hpq, hfin, ↓reduceIte]
  by_cases hp : p.val % 2 = 0 <;> by_cases hq : q.val % 2 = 0
  · simp only [hp, hq, ↓reduceIte, hs01]; exact hsame (by omega)
  · simp only [hp, hq, ↓reduceIte, smul_smul, Complex.I_mul_I, neg_one_smul]
    have hpq : p ≠ q := fun h ↦ hq (h ▸ hp)
    let u : TangentSpace 𝓘(ℝ, E) x := c ⟨p.val / 2, by omega⟩
    let v : TangentSpace 𝓘(ℝ, E) x := c ⟨q.val / 2, by omega⟩
    change σ.eval₂ x u (-v) = if p = q then _ else 0
    rw [SmoothBundleForm.eval₂_neg_right, hs00, neg_zero]; simp only [hpq, ↓reduceIte]
  · have hpq : p ≠ q := fun h ↦ hp (h ▸ hq); simp only [hp, hq, ↓reduceIte, hpq, hs11]
  · simp only [hp, hq, ↓reduceIte, smul_smul, Complex.I_mul_I, neg_one_smul]
    have hp1 : p.val % 2 = 1 := (Nat.mod_two_eq_zero_or_one p.val).resolve_left hp
    have hq1 : q.val % 2 = 1 := (Nat.mod_two_eq_zero_or_one q.val).resolve_left hq
    let u : TangentSpace 𝓘(ℝ, E) x := Complex.I • c ⟨p.val / 2, by omega⟩
    let v : TangentSpace 𝓘(ℝ, E) x := c ⟨q.val / 2, by omega⟩
    change σ.eval₂ x u (-v) = if p = q then _ else 0
    rw [SmoothBundleForm.eval₂_neg_right, SmoothBundleForm.eval₂_swap, neg_neg]
    change σ.eval₂ x (c ⟨q.val / 2, by omega⟩) (Complex.I • c ⟨p.val / 2, by omega⟩) = _
    rw [hs01]; by_cases hdiv : p.val / 2 = q.val / 2
    · have hpq : p = q := Fin.ext (by omega)
      have hfin : (⟨q.val / 2, by omega⟩ : Fin n) = ⟨p.val / 2, by omega⟩ := Fin.ext hdiv.symm
      simp only [hpq, hfin, ↓reduceIte]
    · have hpq : p ≠ q := fun h ↦ hdiv (congrArg (fun r : Fin (2 * n) ↦ r.val / 2) h)
      have hfin : (⟨q.val / 2, by omega⟩ : Fin n) ≠ ⟨p.val / 2, by omega⟩ :=
        fun h ↦ hdiv (congrArg Fin.val h).symm
      simp only [hpq, hfin, ↓reduceIte]

private theorem sum_bilin_orthonormalBasis_eq {W U ι₁ ι₂ : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [AddCommGroup U] [Module ℝ U] [Fintype ι₁] [Fintype ι₂]
    (B : W →ₗ[ℝ] W →ₗ[ℝ] U) (b₁ : OrthonormalBasis ι₁ ℝ W) (b₂ : OrthonormalBasis ι₂ ℝ W) :
    ∑ i, B (b₁ i) (b₁ i) = ∑ j, B (b₂ j) (b₂ j) := by
  have h1 : ∑ i, B (b₁ i) (b₁ i) =
      TensorProduct.lift B (InnerProductSpace.canonicalCovariantTensor W) := by
    rw [InnerProductSpace.canonicalCovariantTensor_eq_sum W b₁, map_sum]
    simp only [TensorProduct.lift.tmul]
  have h2 : ∑ j, B (b₂ j) (b₂ j) =
      TensorProduct.lift B (InnerProductSpace.canonicalCovariantTensor W) := by
    rw [InnerProductSpace.canonicalCovariantTensor_eq_sum W b₂, map_sum]
    simp only [TensorProduct.lift.tmul]
  exact h1.trans h2.symm

private theorem sum_quad_orthonormalBasis_eq {W ι₁ ι₂ : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [Fintype ι₁] [Fintype ι₂] (Q : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ)
    (b₁ : OrthonormalBasis ι₁ ℝ W) (b₂ : OrthonormalBasis ι₂ ℝ W) :
    ∑ i, ∑ j, Q (b₁ i) (b₁ i) (b₁ j) (b₁ j) = ∑ i, ∑ j, Q (b₂ i) (b₂ i) (b₂ j) (b₂ j) := by
  have hinner (u : W) : ∑ j, Q u u (b₁ j) (b₁ j) = ∑ j, Q u u (b₂ j) (b₂ j) :=
    sum_bilin_orthonormalBasis_eq (Q u u) b₁ b₂
  simp_rw [hinner]; rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ sum_bilin_orthonormalBasis_eq
    (LinearMap.mk₂ ℝ (fun u v ↦ Q u v (b₂ j) (b₂ j))
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp))
    b₁ b₂

private theorem sum_bilin_eq_zero_of_J_anti {τ : SmoothTwoForm 𝓘(ℝ, E) M} (hτ : τ.IsKahler E)
    (x : M) {U ι : Type*} [AddCommGroup U] [Module ℝ U] [Fintype ι]
    (B : TangentSpace 𝓘(ℝ, E) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, E) x →ₗ[ℝ] U)
    (hJ : ∀ u v, B (SmoothAlmostComplexStructure.ofComplexManifold E M x u)
      (SmoothAlmostComplexStructure.ofComplexManifold E M x v) = -B u v)
    (b : have : FiniteDimensional ℝ E := .trans ℝ ℂ E
      OrthonormalBasis ι ℝ (TangentSpace 𝓘(ℝ, E)
        (WithMetric.toWithMetric hτ.toContMDiffRiemannianMetric x))) :
    ∑ i, B (b i) (b i) = 0 := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let x' : KahlerSpace hτ := WithMetric.toWithMetric hτ.toContMDiffRiemannianMetric x
  let J' := hτ.withMetricComplexStructure
  let Jiso : TangentSpace 𝓘(ℝ, E) x' ≃ₗᵢ[ℝ] TangentSpace 𝓘(ℝ, E) x' :=
    { toLinearEquiv :=
        { toFun := fun w ↦ J' x' w, invFun := fun w ↦ -(J' x' w)
          map_add' := (J'.toEndomorphism x').map_add, map_smul' := (J'.toEndomorphism x').map_smul
          left_inv := fun w ↦ by simp only [J'.apply_apply, _root_.neg_neg]
          right_inv := fun w ↦ by
            change J'.toEndomorphism x' (-(J'.toEndomorphism x' w)) = w
            rw [map_neg]; simp only [J'.apply_apply, _root_.neg_neg] }
      norm_map' := hτ.isRiemannianHermitian_withMetricComplexStructure.norm_apply x' }
  let bJ := b.map Jiso
  have h1 : ∑ i, B (b i) (b i) = ∑ i, B (bJ i) (bJ i) :=
    sum_bilin_orthonormalBasis_eq (W := TangentSpace 𝓘(ℝ, E) x') B b bJ
  have h2 : ∑ i, B (bJ i) (bJ i) = -∑ i, B (b i) (b i) := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : (bJ i : TangentSpace 𝓘(ℝ, E) x) =
        SmoothAlmostComplexStructure.ofComplexManifold E M x (b i) := by
      have h := hτ.mfderiv_ofWithMetric_withMetricComplexStructure x' (b i)
      rwa [WithMetric.mfderiv_ofWithMetric_apply, WithMetric.mfderiv_ofWithMetric_apply] at h
    rw [hi]; exact hJ (b i) (b i)
  have htwo : (2 : ℝ) • (∑ i, B (b i) (b i)) = 0 := by
    rw [two_smul, ← add_neg_cancel (∑ i, B (b i) (b i)), ← h2, ← h1]
  exact (smul_eq_zero.mp htwo).resolve_left two_ne_zero

/-- Hermitian Cauchy–Schwarz inequality for a Kähler metric:
`g_σ(u, v)² + g_σ(u, J v)² ≤ g_σ(u, u) g_σ(v, v)`. -/
theorem inner_sq_add_inner_J_sq_le {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E)
    (x : M) (u v : TangentSpace 𝓘(ℝ, E) x) :
    hσ.toContMDiffRiemannianMetric.inner x u v ^ 2 +
      hσ.toContMDiffRiemannianMetric.inner x u
        (SmoothAlmostComplexStructure.ofComplexManifold E M x v) ^ 2 ≤
      hσ.toContMDiffRiemannianMetric.inner x u u *
        hσ.toContMDiffRiemannianMetric.inner x v v := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let _ := kahlerRB hσ; let J := SmoothAlmostComplexStructure.ofComplexManifold E M
  simp only [← kahlerRB_inner hσ]
  by_cases hv : v = 0
  · subst hv; have h0 : J x (0 : TangentSpace 𝓘(ℝ, E) x) = 0 := (J.toEndomorphism x).map_zero
    change ⟪u, 0⟫ ^ 2 + ⟪u, J x 0⟫ ^ 2 ≤ ⟪u, u⟫ * ⟪0, 0⟫; rw [h0]; simp
  · have hv_pos : 0 < ⟪v, v⟫ := real_inner_self_pos.mpr hv
    have hJv_norm : ⟪J x v, J x v⟫ = ⟪v, v⟫ := kahlerMetric_inner_J_J hσ x v v
    have hJv_orth : ⟪v, J x v⟫ = 0 := by
      have h := kahlerMetric_inner_J_left hσ x v v
      rw [← kahlerRB_inner hσ, ← kahlerRB_inner hσ, real_inner_comm] at h; linarith
    have hJv_orth' : ⟪J x v, v⟫ = 0 := by rw [real_inner_comm]; exact hJv_orth
    let w : TangentSpace 𝓘(ℝ, E) x := ⟪v, v⟫ • u - ⟪u, v⟫ • v - ⟪u, J x v⟫ • J x v
    have hnn : 0 ≤ ⟪w, w⟫ := real_inner_self_nonneg
    have hexp : ⟪w, w⟫ = ⟪v, v⟫ * (⟪u, u⟫ * ⟪v, v⟫ - ⟪u, v⟫ ^ 2 - ⟪u, J x v⟫ ^ 2) := by
      simp only [w, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
        hJv_norm, hJv_orth, hJv_orth', real_inner_comm v u, real_inner_comm (J x v) u]; ring
    rw [hexp] at hnn; nlinarith

private theorem kahlerLaplacian_eq_laplaceBeltrami {τ : SmoothTwoForm 𝓘(ℝ, E) M} (hτ : τ.IsKahler E)
    {u : M → ℝ} {x : M} (hu : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 u x) :
    have : FiniteDimensional ℝ E := .trans ℝ ℂ E
    let _ := kahlerRB hτ
    let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
      let _ := kahlerCMDRB hτ; IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
    kahlerLaplacian hτ u x = Manifold.laplaceBeltrami 𝓘(ℝ, E) u x := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let _ := kahlerRB hτ; let _ := kahlerCMDRB hτ
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E
      (fun y : KahlerSpace hτ ↦ TangentSpace 𝓘(ℝ, E) y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let b := stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, E) x)
  change Manifold.laplaceBeltrami 𝓘(ℝ, E) (u ∘ WithMetric.ofWithMetric)
      (WithMetric.toWithMetric hτ.toContMDiffRiemannianMetric x) =
    Manifold.laplaceBeltrami 𝓘(ℝ, E) u x
  rw [Manifold.laplaceBeltrami_eq_sum_hessian 𝓘(ℝ, E) _ _ (b.map (toKahlerSpaceLIE hτ x)),
    Manifold.laplaceBeltrami_eq_sum_hessian 𝓘(ℝ, E) u x b]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h := WithMetric.hessian_comp_ofWithMetric (g := hτ.toContMDiffRiemannianMetric)
    (by simp : (1 : ℕ∞ω) ≤ ∞) hu (b i) (b i)
  rw [WithMetric.mfderiv_toWithMetric_apply] at h; exact h

end Helpers

/-! ### Part 1: Connection difference tensor `T = ∇^τ - ∇^σ` and curvature difference -/

section ConnectionDifference

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- Connection difference tensor `T(u, v) = (∇^τ - ∇^σ)_v U` between two Kähler metrics `σ` and
`τ` on `M`. -/
def connDiff {σ τ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E) (hτ : τ.IsKahler E) (x : M) :
    TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x :=
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  (leviCivitaOfKahler hτ).difference (leviCivitaOfKahler hσ) x

/-- Evaluation of `connDiff hσ hτ` on any section `U` differentiable at `x`. -/
theorem connDiff_apply_section {σ τ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E)
    (hτ : τ.IsKahler E) {U : Π y : M, TangentSpace 𝓘(ℝ, E) y} {x : M}
    (hU : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) (T% U) x)
    (v : TangentSpace 𝓘(ℝ, E) x) :
    connDiff hσ hτ x (U x) v = leviCivitaOfKahler hτ U x v - leviCivitaOfKahler hσ U x v := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  have h := (leviCivitaOfKahler hτ).difference_apply (leviCivitaOfKahler hσ) hU
  change ((leviCivitaOfKahler hτ).difference (leviCivitaOfKahler hσ) x (U x)) v = _
  rw [h, sub_apply]

/-- Evaluation of `connDiff hσ hτ` via `FiberBundle.extend`. -/
theorem connDiff_apply_eq_extend {σ τ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E)
    (hτ : τ.IsKahler E) (x : M) (u v : TangentSpace 𝓘(ℝ, E) x) :
    connDiff hσ hτ x u v =
      leviCivitaOfKahler hτ (FiberBundle.extend E u) x v -
        leviCivitaOfKahler hσ (FiberBundle.extend E u) x v := by
  have h := connDiff_apply_section hσ hτ (FiberBundle.mdifferentiableAt_extend 𝓘(ℝ, E) E u) v
  rwa [FiberBundle.extend_apply_self] at h

/-- `connDiff hσ hσ` vanishes identically. -/
@[simp]
theorem connDiff_self {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E) (x : M) :
    connDiff hσ hσ x = 0 := by
  ext u v; rw [connDiff_apply_eq_extend, sub_self, zero_apply, zero_apply]

/-- **Symmetry of `connDiff`**: `T(u, v) = T(v, u)` by torsion-freeness. -/
theorem connDiff_comm {σ τ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E) (hτ : τ.IsKahler E)
    (x : M) (u v : TangentSpace 𝓘(ℝ, E) x) : connDiff hσ hτ x u v = connDiff hσ hτ x v u := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let U := FiberBundle.extend E u; let V := FiberBundle.extend E v
  have hU := FiberBundle.mdifferentiableAt_extend 𝓘(ℝ, E) E u
  have hV := FiberBundle.mdifferentiableAt_extend 𝓘(ℝ, E) E v
  have hcomm := ((leviCivitaOfKahler hτ).torsion_eq_zero_iff.mp
    (torsion_leviCivitaOfKahler hτ) hU hV).trans
    ((leviCivitaOfKahler hσ).torsion_eq_zero_iff.mp (torsion_leviCivitaOfKahler hσ) hU hV).symm
  rw [← FiberBundle.extend_apply_self E u, ← FiberBundle.extend_apply_self E v]
  change connDiff hσ hτ x (U x) (V x) = connDiff hσ hτ x (V x) (U x)
  rw [connDiff_apply_section hσ hτ hU, connDiff_apply_section hσ hτ hV]
  calc leviCivitaOfKahler hτ U x (V x) - leviCivitaOfKahler hσ U x (V x)
      = (leviCivitaOfKahler hτ V x (U x) - leviCivitaOfKahler hσ V x (U x)) -
          ((leviCivitaOfKahler hτ V x (U x) - leviCivitaOfKahler hτ U x (V x)) -
            (leviCivitaOfKahler hσ V x (U x) - leviCivitaOfKahler hσ U x (V x))) := by abel
    _ = _ := by rw [hcomm, sub_self, sub_zero]

/-- Left `J`-linearity of `connDiff`: `T(J u, v) = J(T(u, v))`. -/
theorem connDiff_apply_J_left {σ τ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E)
    (hτ : τ.IsKahler E) (x : M) (u v : TangentSpace 𝓘(ℝ, E) x) :
    connDiff hσ hτ x (SmoothAlmostComplexStructure.ofComplexManifold E M x u) v =
      SmoothAlmostComplexStructure.ofComplexManifold E M x (connDiff hσ hτ x u v) := by
  let J := SmoothAlmostComplexStructure.ofComplexManifold E M
  have hU := FiberBundle.mdifferentiableAt_extend 𝓘(ℝ, E) E u
  have h1 := connDiff_apply_section hσ hτ (J.mdifferentiableAt_apply hU) v
  have h2 := connDiff_apply_section hσ hτ hU v
  rw [FiberBundle.extend_apply_self] at h1 h2
  change connDiff hσ hτ x (J x u) v = J x (connDiff hσ hτ x u v)
  rw [h1, h2, leviCivitaOfKahler_apply_J hτ hU v, leviCivitaOfKahler_apply_J hσ hU v]
  exact ((J.toEndomorphism x).map_sub _ _).symm

/-- Right `J`-linearity of `connDiff`: `T(u, J v) = J(T(u, v))`. -/
theorem connDiff_apply_J_right {σ τ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E)
    (hτ : τ.IsKahler E) (x : M) (u v : TangentSpace 𝓘(ℝ, E) x) :
    connDiff hσ hτ x u (SmoothAlmostComplexStructure.ofComplexManifold E M x v) =
      SmoothAlmostComplexStructure.ofComplexManifold E M x (connDiff hσ hτ x u v) := by
  rw [connDiff_comm hσ hτ x u _, connDiff_apply_J_left hσ hτ x v u, connDiff_comm]

/-- `J`-anti-invariance of `connDiff`: `T(J u, J v) = -T(u, v)`. -/
theorem connDiff_apply_J_J {σ τ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E)
    (hτ : τ.IsKahler E) (x : M) (u v : TangentSpace 𝓘(ℝ, E) x) :
    connDiff hσ hτ x (SmoothAlmostComplexStructure.ofComplexManifold E M x u)
        (SmoothAlmostComplexStructure.ofComplexManifold E M x v) =
      -connDiff hσ hτ x u v := by
  rw [connDiff_apply_J_left, connDiff_apply_J_right,
    (SmoothAlmostComplexStructure.ofComplexManifold E M).apply_apply]

/-- Smoothness of `y ↦ connDiff hσ hτ y (U y) (V y)` for smooth vector fields `U`, `V`. -/
theorem contMDiff_connDiff_apply {σ τ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E)
    (hτ : τ.IsKahler E) {U V : Π y : M, TangentSpace 𝓘(ℝ, E) y}
    (hU : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞ (T% U))
    (hV : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞ (T% V)) :
    ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞ (T% (fun y ↦ connDiff hσ hτ y (U y) (V y))) := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  have : ContMDiffCovariantDerivative (leviCivitaOfKahler hσ) ∞ :=
    contMDiffCovariantDerivative_leviCivitaOfKahler hσ
  have : ContMDiffCovariantDerivative (leviCivitaOfKahler hτ) ∞ :=
    contMDiffCovariantDerivative_leviCivitaOfKahler hτ
  have heq : (T% (fun y ↦ connDiff hσ hτ y (U y) (V y))) =
      T% (fun y ↦ leviCivitaOfKahler hτ U y (V y) - leviCivitaOfKahler hσ U y (V y)) := by
    funext y; congr 1
    exact connDiff_apply_section hσ hτ (hU.mdifferentiableAt (x := y) (by simp)) (V y)
  rw [heq]
  exact ((leviCivitaOfKahler hτ).contMDiff_apply hV (hU.of_le (by simp))).sub_section
    ((leviCivitaOfKahler hσ).contMDiff_apply hV (hU.of_le (by simp)))

/-- **First trace vanishing identity**: `∑ a, T(b a, b a) = 0`. -/
theorem sum_connDiff_self_eq_zero {σ τ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E)
    (hτ : τ.IsKahler E) (x : M) {ι : Type*} [Fintype ι]
    (b : have : FiniteDimensional ℝ E := .trans ℝ ℂ E
      OrthonormalBasis ι ℝ (TangentSpace 𝓘(ℝ, E)
        (WithMetric.toWithMetric hτ.toContMDiffRiemannianMetric x))) :
    ∑ a, connDiff hσ hτ x (b a) (b a) = 0 := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  exact sum_bilin_eq_zero_of_J_anti hτ x
    (LinearMap.mk₂ ℝ (fun u v ↦ connDiff hσ hτ x u v)
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp))
    (connDiff_apply_J_J hσ hτ x) b

/-- **Second trace vanishing identity**: `∑ a, T(b a, T(b a, w)) = 0`. -/
theorem sum_connDiff_connDiff_eq_zero {σ τ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E)
    (hτ : τ.IsKahler E) (x : M) {ι : Type*} [Fintype ι]
    (b : have : FiniteDimensional ℝ E := .trans ℝ ℂ E
      OrthonormalBasis ι ℝ (TangentSpace 𝓘(ℝ, E)
        (WithMetric.toWithMetric hτ.toContMDiffRiemannianMetric x)))
    (w : TangentSpace 𝓘(ℝ, E) x) :
    ∑ a, connDiff hσ hτ x (b a) (connDiff hσ hτ x (b a) w) = 0 := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  refine sum_bilin_eq_zero_of_J_anti hτ x
    (LinearMap.mk₂ ℝ (fun u v ↦ connDiff hσ hτ x u (connDiff hσ hτ x v w))
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp))
    (fun u v ↦ ?_) b
  change connDiff hσ hτ x (SmoothAlmostComplexStructure.ofComplexManifold E M x u)
      (connDiff hσ hτ x (SmoothAlmostComplexStructure.ofComplexManifold E M x v) w) =
    -connDiff hσ hτ x u (connDiff hσ hτ x v w)
  rw [connDiff_apply_J_left hσ hτ x v w, connDiff_apply_J_J]

private def derivConnDiffAux {σ τ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E)
    (hτ : τ.IsKahler E) (U V : Π y : M, TangentSpace 𝓘(ℝ, E) y) (x : M)
    (w : TangentSpace 𝓘(ℝ, E) x) : TangentSpace 𝓘(ℝ, E) x :=
  leviCivitaOfKahler hτ (fun y ↦ connDiff hσ hτ y (U y) (V y)) x w -
    connDiff hσ hτ x (leviCivitaOfKahler hτ U x w) (V x) -
    connDiff hσ hτ x (U x) (leviCivitaOfKahler hτ V x w)

/-- Pointwise covariant derivative `(∇^τ_w T)(u, v)` of the connection difference tensor `T`. -/
def derivConnDiff [T2Space M] {σ τ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E)
    (hτ : τ.IsKahler E) (x : M) (w u v : TangentSpace 𝓘(ℝ, E) x) : TangentSpace 𝓘(ℝ, E) x :=
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let U := Classical.choose (exists_contMDiff_section_eq 𝓘(ℝ, E) E ∞ u)
  let V := Classical.choose (exists_contMDiff_section_eq 𝓘(ℝ, E) E ∞ v)
  leviCivitaOfKahler hτ (fun y ↦ connDiff hσ hτ y (U y) (V y)) x w -
    connDiff hσ hτ x (leviCivitaOfKahler hτ U x w) (V x) -
    connDiff hσ hτ x (U x) (leviCivitaOfKahler hτ V x w)

private theorem derivConnDiffAux_add_left {σ τ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E)
    (hτ : τ.IsKahler E) {U₁ U₂ V : Π y : M, TangentSpace 𝓘(ℝ, E) y} {x : M}
    (hU₁ : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞ (T% U₁))
    (hU₂ : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞ (T% U₂))
    (hV : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞ (T% V)) (w : TangentSpace 𝓘(ℝ, E) x) :
    derivConnDiffAux hσ hτ (U₁ + U₂) V x w =
      derivConnDiffAux hσ hτ U₁ V x w + derivConnDiffAux hσ hτ U₂ V x w := by
  have h1 : (fun y ↦ connDiff hσ hτ y ((U₁ + U₂) y) (V y)) =
      (fun y ↦ connDiff hσ hτ y (U₁ y) (V y)) + fun y ↦ connDiff hσ hτ y (U₂ y) (V y) := by
    funext y; simp
  dsimp only [derivConnDiffAux]
  rw [h1, (leviCivitaOfKahler hτ).isCovariantDerivativeOnUniv.add
      ((contMDiff_connDiff_apply hσ hτ hU₁ hV).mdifferentiableAt (x := x) (by simp))
      ((contMDiff_connDiff_apply hσ hτ hU₂ hV).mdifferentiableAt (x := x) (by simp)),
    (leviCivitaOfKahler hτ).isCovariantDerivativeOnUniv.add
      (hU₁.mdifferentiableAt (x := x) (by simp)) (hU₂.mdifferentiableAt (x := x) (by simp))]
  simp only [add_apply, Pi.add_apply, map_add]; abel

private theorem derivConnDiffAux_smul_left {σ τ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E)
    (hτ : τ.IsKahler E) {f : M → ℝ} {U V : Π y : M, TangentSpace 𝓘(ℝ, E) y} {x : M}
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f)
    (hU : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞ (T% U))
    (hV : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞ (T% V)) (w : TangentSpace 𝓘(ℝ, E) x) :
    derivConnDiffAux hσ hτ (f • U) V x w = f x • derivConnDiffAux hσ hτ U V x w := by
  have h1 : (fun y ↦ connDiff hσ hτ y ((f • U) y) (V y)) =
      f • fun y ↦ connDiff hσ hτ y (U y) (V y) := by funext y; simp
  dsimp only [derivConnDiffAux]
  rw [h1, (leviCivitaOfKahler hτ).isCovariantDerivativeOnUniv.leibniz
      ((contMDiff_connDiff_apply hσ hτ hU hV).mdifferentiableAt (x := x) (by simp))
      (hf.mdifferentiableAt (x := x) (by simp)),
    (leviCivitaOfKahler hτ).isCovariantDerivativeOnUniv.leibniz
      (hU.mdifferentiableAt (x := x) (by simp)) (hf.mdifferentiableAt (x := x) (by simp))]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, Pi.smul_apply',
    map_add, map_smul, smul_sub]; abel

private theorem derivConnDiffAux_comm {σ τ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E)
    (hτ : τ.IsKahler E) (U V : Π y : M, TangentSpace 𝓘(ℝ, E) y) (x : M)
    (w : TangentSpace 𝓘(ℝ, E) x) :
    derivConnDiffAux hσ hτ U V x w = derivConnDiffAux hσ hτ V U x w := by
  have h1 : (fun y ↦ connDiff hσ hτ y (U y) (V y)) = fun y ↦ connDiff hσ hτ y (V y) (U y) :=
    funext fun y ↦ connDiff_comm hσ hτ y (U y) (V y)
  simp only [derivConnDiffAux, h1]
  rw [connDiff_comm hσ hτ x (leviCivitaOfKahler hτ U x w) (V x),
    connDiff_comm hσ hτ x (U x) (leviCivitaOfKahler hτ V x w)]; abel

/-- Evaluation of `derivConnDiff hσ hτ` on any smooth vector fields `U`, `V`. -/
theorem derivConnDiff_apply [T2Space M] {σ τ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E)
    (hτ : τ.IsKahler E) {U V : Π y : M, TangentSpace 𝓘(ℝ, E) y}
    (hU : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞ (T% U))
    (hV : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞ (T% V))
    (x : M) (w : TangentSpace 𝓘(ℝ, E) x) :
    derivConnDiff hσ hτ x w (U x) (V x) =
      leviCivitaOfKahler hτ (fun y ↦ connDiff hσ hτ y (U y) (V y)) x w -
        connDiff hσ hτ x (leviCivitaOfKahler hτ U x w) (V x) -
        connDiff hσ hτ x (U x) (leviCivitaOfKahler hτ V x w) := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let U' := Classical.choose (exists_contMDiff_section_eq 𝓘(ℝ, E) E ∞ (U x))
  let V' := Classical.choose (exists_contMDiff_section_eq 𝓘(ℝ, E) E ∞ (V x))
  have hU' := Classical.choose_spec (exists_contMDiff_section_eq 𝓘(ℝ, E) E ∞ (U x))
  have hV' := Classical.choose_spec (exists_contMDiff_section_eq 𝓘(ℝ, E) E ∞ (V x))
  change derivConnDiffAux hσ hτ U' V' x w = derivConnDiffAux hσ hτ U V x w
  refine (TauCeti.Manifold.eq_of_contMDiff_tensorial (I := 𝓘(ℝ, E))
      (fun Z ↦ derivConnDiffAux hσ hτ Z V' x w) x
      (fun h₁ h₂ ↦ derivConnDiffAux_add_left hσ hτ h₁ h₂ hV'.1 w)
      (fun hf hZ ↦ derivConnDiffAux_smul_left hσ hτ hf hZ hV'.1 w) hU'.1 hU hU'.2).trans ?_
  rw [derivConnDiffAux_comm hσ hτ U V', derivConnDiffAux_comm hσ hτ U V]
  exact TauCeti.Manifold.eq_of_contMDiff_tensorial (I := 𝓘(ℝ, E))
    (fun Z ↦ derivConnDiffAux hσ hτ Z U x w) x
    (fun h₁ h₂ ↦ derivConnDiffAux_add_left hσ hτ h₁ h₂ hU w)
    (fun hf hZ ↦ derivConnDiffAux_smul_left hσ hτ hf hZ hU w) hV'.1 hV hV'.2

private theorem leviCivitaOfKahler_neg_section {τ : SmoothTwoForm 𝓘(ℝ, E) M} (hτ : τ.IsKahler E)
    {S : Π y : M, TangentSpace 𝓘(ℝ, E) y} {x : M}
    (hS : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) (T% S) x)
    (w : TangentSpace 𝓘(ℝ, E) x) :
    leviCivitaOfKahler hτ (-S) x w = -leviCivitaOfKahler hτ S x w := by
  have h := (leviCivitaOfKahler hτ).isCovariantDerivativeOnUniv.leibniz hS
    (mdifferentiableAt_const (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, ℝ)) (c := (-1 : ℝ)))
  have hsm : (fun _ : M ↦ (-1 : ℝ)) • S = -S := by funext y; simp
  rw [hsm] at h
  have hw := congrArg (fun L : TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x ↦ L w) h
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, mvfderiv_const,
    zero_apply, zero_smul, add_zero, neg_one_smul] at hw; exact hw

/-- Trace vanishing of `derivConnDiff`: `∑ k, (∇^τ_w T)(b k, b k) = 0`. -/
theorem sum_derivConnDiff_self_eq_zero [T2Space M] {σ τ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsKahler E) (hτ : τ.IsKahler E) (x : M) (w : TangentSpace 𝓘(ℝ, E) x)
    {ι : Type*} [Fintype ι]
    (b : have : FiniteDimensional ℝ E := .trans ℝ ℂ E
      OrthonormalBasis ι ℝ (TangentSpace 𝓘(ℝ, E)
        (WithMetric.toWithMetric hτ.toContMDiffRiemannianMetric x))) :
    ∑ k, derivConnDiff hσ hτ x w (b k) (b k) = 0 := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  have hcomm (u v : TangentSpace 𝓘(ℝ, E) x) :
      derivConnDiff hσ hτ x w u v = derivConnDiff hσ hτ x w v u := by
    obtain ⟨U, hU, rfl⟩ := exists_contMDiff_section_eq 𝓘(ℝ, E) E ∞ u
    obtain ⟨V, hV, rfl⟩ := exists_contMDiff_section_eq 𝓘(ℝ, E) E ∞ v
    rw [derivConnDiff_apply hσ hτ hU hV, derivConnDiff_apply hσ hτ hV hU]
    exact derivConnDiffAux_comm hσ hτ U V x w
  have hadd (u₁ u₂ v : TangentSpace 𝓘(ℝ, E) x) :
      derivConnDiff hσ hτ x w (u₁ + u₂) v =
        derivConnDiff hσ hτ x w u₁ v + derivConnDiff hσ hτ x w u₂ v := by
    obtain ⟨U₁, hU₁, rfl⟩ := exists_contMDiff_section_eq 𝓘(ℝ, E) E ∞ u₁
    obtain ⟨U₂, hU₂, rfl⟩ := exists_contMDiff_section_eq 𝓘(ℝ, E) E ∞ u₂
    obtain ⟨V, hV, rfl⟩ := exists_contMDiff_section_eq 𝓘(ℝ, E) E ∞ v
    rw [← Pi.add_apply U₁ U₂, derivConnDiff_apply hσ hτ (hU₁.add_section hU₂) hV,
      derivConnDiff_apply hσ hτ hU₁ hV, derivConnDiff_apply hσ hτ hU₂ hV]
    exact derivConnDiffAux_add_left hσ hτ hU₁ hU₂ hV w
  have hsmul (r : ℝ) (u v : TangentSpace 𝓘(ℝ, E) x) :
      derivConnDiff hσ hτ x w (r • u) v = r • derivConnDiff hσ hτ x w u v := by
    obtain ⟨U, hU, rfl⟩ := exists_contMDiff_section_eq 𝓘(ℝ, E) E ∞ u
    obtain ⟨V, hV, rfl⟩ := exists_contMDiff_section_eq 𝓘(ℝ, E) E ∞ v
    have h := derivConnDiff_apply hσ hτ ((contMDiff_const (c := r)).smul_section hU) hV x w
    simp only [Pi.smul_apply'] at h
    rw [h, derivConnDiff_apply hσ hτ hU hV]
    exact derivConnDiffAux_smul_left hσ hτ contMDiff_const hU hV w
  have hJJ (u v : TangentSpace 𝓘(ℝ, E) x) :
      derivConnDiff hσ hτ x w (SmoothAlmostComplexStructure.ofComplexManifold E M x u)
          (SmoothAlmostComplexStructure.ofComplexManifold E M x v) =
        -derivConnDiff hσ hτ x w u v := by
    let J := SmoothAlmostComplexStructure.ofComplexManifold E M
    obtain ⟨U, hU, rfl⟩ := exists_contMDiff_section_eq 𝓘(ℝ, E) E ∞ u
    obtain ⟨V, hV, rfl⟩ := exists_contMDiff_section_eq 𝓘(ℝ, E) E ∞ v
    have hJU := J.toEndomorphism.contMDiff.clm_bundle_apply hU
    have hJV := J.toEndomorphism.contMDiff.clm_bundle_apply hV
    have hneg : (fun y ↦ connDiff hσ hτ y (J y (U y)) (J y (V y))) =
        -(fun y ↦ connDiff hσ hτ y (U y) (V y)) :=
      funext fun y ↦ connDiff_apply_J_J hσ hτ y (U y) (V y)
    change derivConnDiff hσ hτ x w (J x (U x)) (J x (V x)) = -derivConnDiff hσ hτ x w (U x) (V x)
    rw [derivConnDiff_apply hσ hτ hJU hJV, derivConnDiff_apply hσ hτ hU hV, hneg,
      leviCivitaOfKahler_neg_section hτ
        ((contMDiff_connDiff_apply hσ hτ hU hV).mdifferentiableAt (x := x) (by simp)) w,
      leviCivitaOfKahler_apply_J hτ (hU.mdifferentiableAt (x := x) (by simp)) w,
      leviCivitaOfKahler_apply_J hτ (hV.mdifferentiableAt (x := x) (by simp)) w,
      connDiff_apply_J_J hσ hτ x (leviCivitaOfKahler hτ U x w) (V x),
      connDiff_apply_J_J hσ hτ x (U x) (leviCivitaOfKahler hτ V x w)]; abel
  exact sum_bilin_eq_zero_of_J_anti hτ x
    (LinearMap.mk₂ ℝ (fun u v ↦ derivConnDiff hσ hτ x w u v) hadd hsmul
      (fun u v₁ v₂ ↦ by rw [hcomm u, hadd, hcomm v₁ u, hcomm v₂ u])
      (fun r u v ↦ by rw [hcomm u, hsmul, hcomm])) hJJ b

/-- **Curvature difference formula** for two Kähler metrics `σ` and `τ`. -/
theorem curvatureTensor_sub_eq_derivConnDiff [T2Space M] {σ τ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsKahler E) (hτ : τ.IsKahler E) (x : M) (u v w : TangentSpace 𝓘(ℝ, E) x) :
    have : FiniteDimensional ℝ E := .trans ℝ ℂ E
    have : ContMDiffCovariantDerivative (leviCivitaOfKahler hτ) ∞ :=
      contMDiffCovariantDerivative_leviCivitaOfKahler hτ
    have : ContMDiffCovariantDerivative (leviCivitaOfKahler hσ) ∞ :=
      contMDiffCovariantDerivative_leviCivitaOfKahler hσ
    (leviCivitaOfKahler hτ).curvatureTensor x u v w -
        (leviCivitaOfKahler hσ).curvatureTensor x u v w =
      derivConnDiff hσ hτ x u w v - derivConnDiff hσ hτ x v w u -
        connDiff hσ hτ x (connDiff hσ hτ x w v) u +
        connDiff hσ hτ x (connDiff hσ hτ x w u) v := by
  intro _ _ _
  obtain ⟨U, hU, rfl⟩ := exists_contMDiff_section_eq 𝓘(ℝ, E) E ∞ u
  obtain ⟨V, hV, rfl⟩ := exists_contMDiff_section_eq 𝓘(ℝ, E) E ∞ v
  obtain ⟨W, hW, rfl⟩ := exists_contMDiff_section_eq 𝓘(ℝ, E) E ∞ w
  let covτ := leviCivitaOfKahler hτ; let covσ := leviCivitaOfKahler hσ
  let A : Π y : M, TangentSpace 𝓘(ℝ, E) y →L[ℝ] TangentSpace 𝓘(ℝ, E) y →L[ℝ]
      TangentSpace 𝓘(ℝ, E) y := fun y ↦ -connDiff hσ hτ y
  have hcongr : ∀ ⦃S : Π y : M, TangentSpace 𝓘(ℝ, E) y⦄ ⦃y : M⦄,
      MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) (T% S) y →
      covσ S y = covτ.addOneForm A S y := fun S y hS ↦ by
    ext z; change covσ S y z = covτ S y z + (-connDiff hσ hτ y) (S y) z
    rw [neg_apply, neg_apply, connDiff_apply_section hσ hτ hS z]; abel
  have hcovW (Z : Π y : M, TangentSpace 𝓘(ℝ, E) y)
      (hZ : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞ (T% Z)) :=
    covτ.contMDiff_apply hZ (hW.of_le (by simp))
  have hAW (Z : Π y : M, TangentSpace 𝓘(ℝ, E) y)
      (hZ : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞ (T% Z)) :
      ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞ (T% (fun y ↦ A y (W y) (Z y))) := by
    have heq : (T% (fun y ↦ A y (W y) (Z y))) =
        T% ((fun _ : M ↦ (-1 : ℝ)) • fun y ↦ connDiff hσ hτ y (W y) (Z y)) := by
      funext y; congr 1; simp [A]
    rw [heq]; exact contMDiff_const.smul_section (contMDiff_connDiff_apply hσ hτ hW hZ)
  have hadd_sm (Z : Π y : M, TangentSpace 𝓘(ℝ, E) y)
      (hZ : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞ (T% Z)) :=
    ((hcovW Z hZ).add_section (hAW Z hZ)).mdifferentiableAt (x := x) (by simp)
  have hRσ_eq : covσ.curvatureTensor x (U x) (V x) (W x) =
      (covτ.addOneForm A).curvatureOperator U V W x := by
    rw [covσ.curvatureTensor_apply x hU hV hW]
    exact CovariantDerivative.curvatureOperator_congr_covariantDerivative covσ hcongr
      (hW.mdifferentiable (by simp)) (hadd_sm U hU) (hadd_sm V hV)
  have hadd := CovariantDerivative.curvatureOperator_addOneForm_of_torsion_eq_zero covτ
    (torsion_leviCivitaOfKahler hτ) A (hU.mdifferentiableAt (x := x) (by simp))
    (hV.mdifferentiableAt (x := x) (by simp)) ((hcovW U hU).mdifferentiableAt (x := x) (by simp))
    ((hcovW V hV).mdifferentiableAt (x := x) (by simp))
    ((hAW U hU).mdifferentiableAt (x := x) (by simp))
    ((hAW V hV).mdifferentiableAt (x := x) (by simp))
  have hneg_cov (Z : Π y : M, TangentSpace 𝓘(ℝ, E) y)
      (hZ : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞ (T% Z)) (z : TangentSpace 𝓘(ℝ, E) x) :
      covτ (fun y ↦ A y (W y) (Z y)) x z = -covτ (fun y ↦ connDiff hσ hτ y (W y) (Z y)) x z := by
    have heq : (fun y ↦ A y (W y) (Z y)) = -(fun y ↦ connDiff hσ hτ y (W y) (Z y)) := by
      funext y; simp [A]
    rw [heq]; exact leviCivitaOfKahler_neg_section hτ
      ((contMDiff_connDiff_apply hσ hτ hW hZ).mdifferentiableAt (x := x) (by simp)) z
  change covτ.curvatureTensor x (U x) (V x) (W x) - covσ.curvatureTensor x (U x) (V x) (W x) = _
  rw [covτ.curvatureTensor_apply x hU hV hW, hRσ_eq, hadd,
    derivConnDiff_apply hσ hτ hW hV x (U x), derivConnDiff_apply hσ hτ hW hU x (V x),
    hneg_cov V hV (U x), hneg_cov U hU (V x)]
  simp only [A, neg_apply, map_neg, neg_neg]; abel

/-- **Contracted curvature difference formula**:
`∑ k, (∇^τ_{b k} T)(b k, v) = ∑ k, (R^τ(b k, v) b k - R^σ(b k, v) b k)`. -/
theorem sum_derivConnDiff_eq_sum_curvatureTensor_sub [T2Space M]
    {σ τ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E) (hτ : τ.IsKahler E) (x : M)
    {ι : Type*} [Fintype ι]
    (b : have : FiniteDimensional ℝ E := .trans ℝ ℂ E
      OrthonormalBasis ι ℝ (TangentSpace 𝓘(ℝ, E)
        (WithMetric.toWithMetric hτ.toContMDiffRiemannianMetric x)))
    (v : TangentSpace 𝓘(ℝ, E) x) :
    have : FiniteDimensional ℝ E := .trans ℝ ℂ E
    have : ContMDiffCovariantDerivative (leviCivitaOfKahler hτ) ∞ :=
      contMDiffCovariantDerivative_leviCivitaOfKahler hτ
    have : ContMDiffCovariantDerivative (leviCivitaOfKahler hσ) ∞ :=
      contMDiffCovariantDerivative_leviCivitaOfKahler hσ
    ∑ k, derivConnDiff hσ hτ x (b k) (b k) v =
      ∑ k, ((leviCivitaOfKahler hτ).curvatureTensor x (b k) v (b k) -
        (leviCivitaOfKahler hσ).curvatureTensor x (b k) v (b k)) := by
  intro _ _ _
  have h1 := sum_derivConnDiff_self_eq_zero hσ hτ x v b
  have h2 : ∑ k, connDiff hσ hτ x (connDiff hσ hτ x (b k) v) (b k) = 0 := by
    have heq (k) : connDiff hσ hτ x (connDiff hσ hτ x (b k) v) (b k) =
        connDiff hσ hτ x (b k) (connDiff hσ hτ x (b k) v) := connDiff_comm hσ hτ x _ (b k)
    simp_rw [heq]; exact sum_connDiff_connDiff_eq_zero hσ hτ x b v
  have h3 : ∑ k, connDiff hσ hτ x (connDiff hσ hτ x (b k) (b k)) v = 0 := by
    rw [← sum_apply, ← map_sum, sum_connDiff_self_eq_zero hσ hτ x b, map_zero, zero_apply]
  have hcurv (k : ι) := curvatureTensor_sub_eq_derivConnDiff hσ hτ x (b k) v (b k)
  simp_rw [hcurv]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, h1, h2, h3]; abel

end ConnectionDifference

/-! ### Part 2: Trace quantities, derivatives, and curvature contractions -/

section TraceQuantities

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- The metric trace `tr_{g_τ} g_σ (x) = ∑_a g_σ(e_a, e_a)` in a `g_τ`-orthonormal basis. -/
def kahlerMetricTrace {σ τ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E) (hτ : τ.IsKahler E)
    (x : M) : ℝ :=
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let b := stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, E)
    (WithMetric.toWithMetric hτ.toContMDiffRiemannianMetric x))
  ∑ a, hσ.toContMDiffRiemannianMetric.inner x (b a) (b a)

private def gσBilin {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E) (x : M) :
    TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ :=
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let _ := kahlerRB hσ
  (LinearMap.mk₂ ℝ (fun u v : TangentSpace 𝓘(ℝ, E) x ↦ ⟪u, v⟫)
    (fun _ _ _ ↦ inner_add_left _ _ _) (fun _ _ _ ↦ real_inner_smul_left _ _ _)
    (fun _ _ _ ↦ inner_add_right _ _ _)
    (fun _ _ _ ↦ real_inner_smul_right _ _ _)).toContinuousBilinearMap

private theorem gσBilin_apply {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E) (x : M)
    (u v : TangentSpace 𝓘(ℝ, E) x) :
    gσBilin hσ x u v = hσ.toContMDiffRiemannianMetric.inner x u v := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let _ := kahlerRB hσ
  simp only [gσBilin, LinearMap.toContinuousBilinearMap_apply, LinearMap.mk₂_apply]; rfl

/-- Basis independence of `kahlerMetricTrace`. -/
theorem kahlerMetricTrace_eq_sum {σ τ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E)
    (hτ : τ.IsKahler E) (x : M) {ι : Type*} [Fintype ι]
    (b : have : FiniteDimensional ℝ E := .trans ℝ ℂ E
      OrthonormalBasis ι ℝ (TangentSpace 𝓘(ℝ, E)
        (WithMetric.toWithMetric hτ.toContMDiffRiemannianMetric x))) :
    kahlerMetricTrace hσ hτ x = ∑ a, hσ.toContMDiffRiemannianMetric.inner x (b a) (b a) := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E; let _ := kahlerRB hτ
  let x' : KahlerSpace hτ := WithMetric.toWithMetric hτ.toContMDiffRiemannianMetric x
  exact sum_bilin_orthonormalBasis_eq (W := TangentSpace 𝓘(ℝ, E) x) (gσBilin hσ x).toLinearMap₁₂
    ((stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, E) x')).map (toKahlerSpaceLIE hτ x).symm)
    (b.map (toKahlerSpaceLIE hτ x).symm)

private theorem kahlerMetricTrace_eq_bilinFormTrace {σ τ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsKahler E) (hτ : τ.IsKahler E) (x : M) :
    have : FiniteDimensional ℝ E := .trans ℝ ℂ E; let _ := kahlerRB hτ
    kahlerMetricTrace hσ hτ x = TauCeti.bilinFormTrace (gσBilin hσ x).toLinearMap₁₂ := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let _ := kahlerRB hτ; let b := stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, E) x)
  have h1 := kahlerMetricTrace_eq_sum hσ hτ x (b.map (toKahlerSpaceLIE hτ x))
  have h2 := TauCeti.bilinFormTrace_eq_sum (gσBilin hσ x).toLinearMap₁₂ b
  change kahlerMetricTrace hσ hτ x = TauCeti.bilinFormTrace (gσBilin hσ x).toLinearMap₁₂
  rw [h1, h2]; exact Finset.sum_congr rfl fun i _ ↦ (gσBilin_apply hσ x (b i) (b i)).symm

/-- In any `τ`-unitary complex basis `c`, `tr_{g_τ} g_σ = 2 ∑ j, g_σ(c j, c j)`. -/
theorem kahlerMetricTrace_eq_two_mul_sum_unitary {σ τ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsKahler E) (hτ : τ.IsKahler E) {n : ℕ} (x : M) {c : Module.Basis (Fin n) ℂ E}
    (hc00 : ∀ i j, τ.eval₂ x (c i) (c j) = 0)
    (hc11 : ∀ i j, τ.eval₂ x (Complex.I • c i) (Complex.I • c j) = 0)
    (hc01 : ∀ i j, τ.eval₂ x (c i) (Complex.I • c j) = if i = j then 1 else 0) :
    kahlerMetricTrace hσ hτ x =
      2 * ∑ j : Fin n, hσ.toContMDiffRiemannianMetric.inner x (c j) (c j) := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let x' : KahlerSpace hτ := WithMetric.toWithMetric hτ.toContMDiffRiemannianMetric x
  let d : Module.Basis (Fin (2 * n)) ℝ (TangentSpace 𝓘(ℝ, E) x') := unitaryRealBasis (E := E) c
  have hortho : Orthonormal ℝ d := unitaryRealBasis_orthonormal_kahlerSpace hτ x hc00 hc11 hc01
  rw [kahlerMetricTrace_eq_sum hσ hτ x (d.toOrthonormalBasis hortho),
    ← Equiv.sum_comp (complexRealIndexEquiv n), Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Fin.sum_univ_two]
  have hcoe (k : Fin (2 * n)) :
      ((d.toOrthonormalBasis hortho k : TangentSpace 𝓘(ℝ, E) x') : TangentSpace 𝓘(ℝ, E) x) =
        unitaryRealBasis c k := congrFun (d.coe_toOrthonormalBasis hortho) k
  simp_rw [hcoe, unitaryRealBasis_eval_zero, unitaryRealBasis_eval_one]
  let cj : TangentSpace 𝓘(ℝ, E) x := c j
  have hJ := kahlerMetric_inner_J_J hσ x cj cj
  rw [SmoothAlmostComplexStructure.ofComplexManifold_apply] at hJ
  change hσ.toContMDiffRiemannianMetric.inner x cj cj +
    hσ.toContMDiffRiemannianMetric.inner x (Complex.I • c j) (Complex.I • c j) = _
  rw [hJ]; ring

/-- `tr_{g_σ} g_σ = dim_ℝ E`. -/
@[simp]
theorem kahlerMetricTrace_self {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E) (x : M) :
    kahlerMetricTrace hσ hσ x = Module.finrank ℝ E := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let _ := kahlerRB hσ; let b := stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, E) x)
  rw [kahlerMetricTrace_eq_sum hσ hσ x (b.map (toKahlerSpaceLIE hσ x))]
  have h1 (i : Fin (Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) x))) :
      hσ.toContMDiffRiemannianMetric.inner x (b i) (b i) = 1 := by
    rw [← kahlerRB_inner hσ, real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow]
  change ∑ i, hσ.toContMDiffRiemannianMetric.inner x (b i) (b i) = Module.finrank ℝ E
  simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact congrArg Nat.cast (TauCeti.finrank_tangentSpace (I := 𝓘(ℝ, E)) x)

/-- Nonnegativity of `kahlerMetricTrace`. -/
theorem kahlerMetricTrace_nonneg {σ τ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E)
    (hτ : τ.IsKahler E) (x : M) : 0 ≤ kahlerMetricTrace hσ hτ x := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  exact Finset.sum_nonneg fun i _ ↦ gM_self_nonneg hσ x _

/-- Strict positivity of `kahlerMetricTrace` when `0 < dim_ℂ E`. -/
theorem kahlerMetricTrace_pos {σ τ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E)
    (hτ : τ.IsKahler E) (hpos : 0 < Module.finrank ℂ E) (x : M) :
    0 < kahlerMetricTrace hσ hτ x := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  obtain ⟨c, hc00, hc11, hc01⟩ := exists_unitaryBasis hτ rfl x
  rw [kahlerMetricTrace_eq_two_mul_sum_unitary hσ hτ x hc00 hc11 hc01]
  let _ := kahlerRB hσ
  have hterm (j : Fin (Module.finrank ℂ E)) :
      0 < hσ.toContMDiffRiemannianMetric.inner x (c j) (c j) := by
    let cj : TangentSpace 𝓘(ℝ, E) x := c j
    change 0 < hσ.toContMDiffRiemannianMetric.inner x cj cj
    rw [← kahlerRB_inner hσ]; exact real_inner_self_pos.mpr (c.ne_zero j)
  have := Finset.sum_pos (fun j _ ↦ hterm j) ⟨⟨0, hpos⟩, Finset.mem_univ _⟩; linarith

/-- Smoothness of `kahlerMetricTrace hσ hτ`. -/
theorem contMDiff_kahlerMetricTrace {σ τ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E)
    (hτ : τ.IsKahler E) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (kahlerMetricTrace hσ hτ) := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  have : IsManifold 𝓘(ℝ, E) (∞ + 1) M := by simpa using (inferInstance : IsManifold 𝓘(ℝ, E) ∞ M)
  intro x; let _ := kahlerRB hτ; let _ := kahlerCMDRB hτ
  let F := Riemannian.Tensor.chartLocalFrame (I := 𝓘(ℝ, E)) x
  let D := Riemannian.Tensor.chartDualFrame (I := 𝓘(ℝ, E)) x
  have hx := mem_baseSet_trivializationAt E (TangentSpace 𝓘(ℝ, E)) x
  have hU := (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).open_baseSet.mem_nhds hx
  have hF (i) := (Riemannian.Tensor.contMDiffOn_chartLocalFrame (n := ∞) x i).contMDiffAt hU
  have hD (i) := Riemannian.Tensor.contMDiffAt_chartDualFrame (n := ∞) x hx i
  have htr : kahlerMetricTrace hσ hτ =ᶠ[𝓝 x]
      fun y ↦ ∑ i, hσ.toContMDiffRiemannianMetric.inner y (F i y) (D i y) := by
    filter_upwards [hU] with y hy
    have hyc : y ∈ (chartAt E x).source := by
      simpa only [TangentBundle.trivializationAt_baseSet] using hy
    rw [kahlerMetricTrace_eq_bilinFormTrace hσ hτ y]
    let b := (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).basisAt (Module.finBasis ℝ E) hy
    have hb : ⇑b = fun i ↦ F i y :=
      funext fun i ↦ (Riemannian.Tensor.chartLocalFrame_apply_of_mem_chart_source x hyc i).symm
    have hgram : Matrix.gram ℝ b = Riemannian.Tensor.chartGramMatrix (I := 𝓘(ℝ, E)) x y := by
      ext i j; rw [Matrix.gram_apply, Riemannian.Tensor.chartGramMatrix_apply, hb]
    have hinv : (Matrix.gram ℝ b)⁻¹ = Riemannian.Tensor.chartInvGramMatrix (I := 𝓘(ℝ, E)) x y :=
      Matrix.inv_eq_left_inv
        (hgram ▸ Riemannian.Tensor.chartInvGramMatrix_mul_chartGramMatrix x hyc)
    rw [TauCeti.bilinFormTrace_eq_sum_inv_gram _ b, hinv, hb]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [D, Riemannian.Tensor.chartDualFrame_apply, ← gσBilin_apply hσ y, map_sum, map_smul,
      smul_eq_mul, ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply]; rfl
  refine ContMDiffAt.congr_of_eventuallyEq ?_ htr
  let _ := kahlerRB hσ; let _ := kahlerCMDRB hσ
  exact ContMDiffAt.sum fun i _ ↦ ContMDiffAt.inner_bundle (IB := 𝓘(ℝ, E)) (F := E)
    (E := fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) (b := id) (hF i) (hD i)

/-- First derivative of `kahlerMetricTrace hσ hτ`. -/
theorem mvfderiv_kahlerMetricTrace_eq {σ τ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E)
    (hτ : τ.IsKahler E) (x : M) {ι : Type*} [Fintype ι]
    (b : have : FiniteDimensional ℝ E := .trans ℝ ℂ E
      OrthonormalBasis ι ℝ (TangentSpace 𝓘(ℝ, E)
        (WithMetric.toWithMetric hτ.toContMDiffRiemannianMetric x)))
    (w : TangentSpace 𝓘(ℝ, E) x) :
    mvfderiv 𝓘(ℝ, E) (kahlerMetricTrace hσ hτ) x w =
      -2 * ∑ a, hσ.toContMDiffRiemannianMetric.inner x (connDiff hσ hτ x w (b a)) (b a) := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let _ := kahlerRB hτ; let _ := kahlerCMDRB hτ
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hfun : kahlerMetricTrace hσ hτ =
      fun y ↦ TauCeti.bilinFormTrace (gσBilin hσ y).toLinearMap₁₂ :=
    funext fun y ↦ kahlerMetricTrace_eq_bilinFormTrace hσ hτ y
  have hb_diff : ∀ ⦃U V : Π y : M, TangentSpace 𝓘(ℝ, E) y⦄,
      MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) (T% U) x →
      MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) (T% V) x →
      MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun y ↦ gσBilin hσ y (U y) (V y)) x := fun U V hU hV ↦ by
    let _ := kahlerRB hσ; let _ := kahlerCMDRB hσ
    let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
    exact MDifferentiableAt.inner_bundle (IB := 𝓘(ℝ, E)) (F := E)
      (E := fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) hU hV
  let bM := b.map (toKahlerSpaceLIE hτ x).symm
  have htr := (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, E)).mvfderiv_bilinFormTrace
    (b := gσBilin hσ) hb_diff bM w
  rw [← hfun] at htr; rw [htr, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  let v : TangentSpace 𝓘(ℝ, E) x := bM a
  change (leviCivitaConnection 𝓘(ℝ, E) M).derivBilinearTensor (gσBilin hσ) x v v w =
    -2 * hσ.toContMDiffRiemannianMetric.inner x (connDiff hσ hτ x w v) v
  rw [(leviCivitaConnection 𝓘(ℝ, E) M).derivBilinearTensor_apply_eq_extend hb_diff]
  have hd_inner : mvfderiv 𝓘(ℝ, E)
      (fun y ↦ gσBilin hσ y (FiberBundle.extend E v y) (FiberBundle.extend E v y)) x w =
      2 * gσBilin hσ x (leviCivitaOfKahler hσ (FiberBundle.extend E v) x w) v := by
    let _ := kahlerRB hσ; let _ := kahlerCMDRB hσ
    let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
    have hE := FiberBundle.mdifferentiableAt_extend 𝓘(ℝ, E) E v
    have hm := (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, E)).mvfderiv_inner_eq
      (FiberBundle.extend E w) hE hE
    simp only [FiberBundle.extend_apply_self] at hm
    change mvfderiv 𝓘(ℝ, E) (fun y ↦ ⟪FiberBundle.extend E v y, FiberBundle.extend E v y⟫) x w =
      2 * ⟪leviCivitaConnection 𝓘(ℝ, E) M (FiberBundle.extend E v) x w, v⟫
    rw [hm, real_inner_comm v]; ring
  have hτ_eq : leviCivitaConnection 𝓘(ℝ, E) M (FiberBundle.extend E v) x w =
      leviCivitaOfKahler hτ (FiberBundle.extend E v) x w := rfl
  rw [hd_inner, hτ_eq, ← gσBilin_apply hσ x, connDiff_comm hσ hτ x w v,
    connDiff_apply_eq_extend hσ hτ x v w, map_sub, sub_apply,
    show gσBilin hσ x v (leviCivitaOfKahler hτ (FiberBundle.extend E v) x w) =
      gσBilin hσ x (leviCivitaOfKahler hτ (FiberBundle.extend E v) x w) v from gM_comm hσ x _ _]
  ring

/-- For a Kähler perturbation `τ = σ + i∂∂̄ φ`, `Δ_{g_τ}(-φ) = tr_{g_τ} g_σ - 2 n`. -/
theorem kahlerLaplacian_neg_potential_eq_kahlerMetricTrace_sub
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E) {n : ℕ} (hn : Module.finrank ℂ E = n)
    (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (hτ : (σ.perturbedForm φ).IsKahler E) (x : M) :
    kahlerLaplacian hτ (fun y ↦ -φ y) x = kahlerMetricTrace hσ hτ x - 2 * (n : ℝ) := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  obtain ⟨c, hc00, hc11, hc01⟩ := exists_unitaryBasis hτ hn x
  have hdel := sum_realIDelDelBar_eval₂_eq_half_kahlerLaplacian hτ φ x hc00 hc11 hc01
  have htr := kahlerMetricTrace_eq_two_mul_sum_unitary hσ hτ x hc00 hc11 hc01
  have hsum : ∑ j : Fin n, (realIDelDelBar E φ).eval₂ x (c j) (Complex.I • c j) =
      (n : ℝ) - ∑ j : Fin n, hσ.toContMDiffRiemannianMetric.inner x (c j) (c j) := by
    have hpt (j : Fin n) : (realIDelDelBar E φ).eval₂ x (c j) (Complex.I • c j) =
        1 - hσ.toContMDiffRiemannianMetric.inner x (c j) (c j) := by
      let cj : TangentSpace 𝓘(ℝ, E) x := c j; let Icj : TangentSpace 𝓘(ℝ, E) x := Complex.I • c j
      have hp : (σ.perturbedForm φ).eval₂ x cj Icj =
          σ.eval₂ x cj Icj + (realIDelDelBar E φ).eval₂ x cj Icj := by
        rw [SmoothTwoForm.perturbedForm_def, SmoothBundleForm.eval₂_add]
      have h1 : (σ.perturbedForm φ).eval₂ x cj Icj = 1 := by simpa only [↓reduceIte] using hc01 j j
      have h2 : hσ.toContMDiffRiemannianMetric.inner x cj cj = σ.eval₂ x cj Icj := by
        rw [hσ.toContMDiffRiemannianMetric_inner,
          SmoothAlmostComplexStructure.ofComplexManifold_apply]
      change (realIDelDelBar E φ).eval₂ x cj Icj =
        1 - hσ.toContMDiffRiemannianMetric.inner x cj cj
      linarith
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
  have hneg : kahlerLaplacian hτ (fun y ↦ -φ y) x = -kahlerLaplacian hτ φ x := by
    let _ := kahlerRB hτ; let _ := kahlerCMDRB hτ
    let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
    have hφ2 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 (φ : M → ℝ) := φ.contMDiff.of_le (by simp)
    rw [kahlerLaplacian_eq_laplaceBeltrami hτ hφ2.neg.contMDiffAt,
      kahlerLaplacian_eq_laplaceBeltrami hτ hφ2.contMDiffAt]
    exact Manifold.laplaceBeltrami_neg 𝓘(ℝ, E) hφ2 x
  linarith

private theorem sum_connDiff_norm_eq {σ τ ρ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E)
    (hτ : τ.IsKahler E) (hρ : ρ.IsKahler E) (x : M) {ι : Type*} [Fintype ι]
    (b : have : FiniteDimensional ℝ E := .trans ℝ ℂ E
      OrthonormalBasis ι ℝ (TangentSpace 𝓘(ℝ, E)
        (WithMetric.toWithMetric hτ.toContMDiffRiemannianMetric x))) :
    have : FiniteDimensional ℝ E := .trans ℝ ℂ E
    let e := stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, E)
      (WithMetric.toWithMetric hτ.toContMDiffRiemannianMetric x))
    ∑ a, ∑ c, hρ.toContMDiffRiemannianMetric.inner x
        (connDiff hσ hτ x (e a) (e c)) (connDiff hσ hτ x (e a) (e c)) =
      ∑ a, ∑ c, hρ.toContMDiffRiemannianMetric.inner x
        (connDiff hσ hτ x (b a) (b c)) (connDiff hσ hτ x (b a) (b c)) := by
  intro _; let _ := kahlerRB hτ
  let x' : KahlerSpace hτ := WithMetric.toWithMetric hτ.toContMDiffRiemannianMetric x
  exact sum_quad_orthonormalBasis_eq
    (LinearMap.mk₂ ℝ (fun u₁ u₂ ↦ LinearMap.mk₂ ℝ
        (fun v₁ v₂ ↦ gσBilin hρ x (connDiff hσ hτ x u₁ v₁) (connDiff hσ hτ x u₂ v₂))
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp))
      (fun _ _ _ ↦ by ext; simp) (fun _ _ _ ↦ by ext; simp)
      (fun _ _ _ ↦ by ext; simp) (fun _ _ _ ↦ by ext; simp))
    ((stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, E) x')).map (toKahlerSpaceLIE hτ x).symm)
    (b.map (toKahlerSpaceLIE hτ x).symm)

/-- Squared `(g_τ, g_σ)`-norm of `T = ∇^τ - ∇^σ`. -/
def connDiffNormSq {σ τ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E) (hτ : τ.IsKahler E)
    (x : M) : ℝ :=
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let b := stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, E)
    (WithMetric.toWithMetric hτ.toContMDiffRiemannianMetric x))
  ∑ a, ∑ c, hσ.toContMDiffRiemannianMetric.inner x
    (connDiff hσ hτ x (b a) (b c)) (connDiff hσ hτ x (b a) (b c))

/-- Basis independence of `connDiffNormSq`. -/
theorem connDiffNormSq_eq_sum {σ τ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E)
    (hτ : τ.IsKahler E) (x : M) {ι : Type*} [Fintype ι]
    (b : have : FiniteDimensional ℝ E := .trans ℝ ℂ E
      OrthonormalBasis ι ℝ (TangentSpace 𝓘(ℝ, E)
        (WithMetric.toWithMetric hτ.toContMDiffRiemannianMetric x))) :
    connDiffNormSq hσ hτ x =
      ∑ a, ∑ c, hσ.toContMDiffRiemannianMetric.inner x
        (connDiff hσ hτ x (b a) (b c)) (connDiff hσ hτ x (b a) (b c)) :=
  sum_connDiff_norm_eq hσ hτ hσ x b

/-- Nonnegativity of `connDiffNormSq`. -/
theorem connDiffNormSq_nonneg {σ τ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E)
    (hτ : τ.IsKahler E) (x : M) : 0 ≤ connDiffNormSq hσ hτ x := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ gM_self_nonneg hσ x _

/-- Squared `g_τ`-norm of `T = ∇^τ - ∇^σ`. -/
def connDiffTauNormSq {σ τ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E) (hτ : τ.IsKahler E)
    (x : M) : ℝ :=
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let b := stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, E)
    (WithMetric.toWithMetric hτ.toContMDiffRiemannianMetric x))
  ∑ a, ∑ c, hτ.toContMDiffRiemannianMetric.inner x
    (connDiff hσ hτ x (b a) (b c)) (connDiff hσ hτ x (b a) (b c))

/-- Basis independence of `connDiffTauNormSq`. -/
theorem connDiffTauNormSq_eq_sum {σ τ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E)
    (hτ : τ.IsKahler E) (x : M) {ι : Type*} [Fintype ι]
    (b : have : FiniteDimensional ℝ E := .trans ℝ ℂ E
      OrthonormalBasis ι ℝ (TangentSpace 𝓘(ℝ, E)
        (WithMetric.toWithMetric hτ.toContMDiffRiemannianMetric x))) :
    connDiffTauNormSq hσ hτ x =
      ∑ a, ∑ c, hτ.toContMDiffRiemannianMetric.inner x
        (connDiff hσ hτ x (b a) (b c)) (connDiff hσ hτ x (b a) (b c)) :=
  sum_connDiff_norm_eq hσ hτ hτ x b

/-- The Ricci contraction `⟨g_σ, Ric^τ⟩_{g_τ}(x) = ∑_{a, l} g_σ(e_a, e_l) Ric^τ(e_a, e_l)`. -/
def ricciTrace [T2Space M] {σ τ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E)
    (hτ : τ.IsKahler E) (x : M) : ℝ :=
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let b := stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, E)
    (WithMetric.toWithMetric hτ.toContMDiffRiemannianMetric x))
  ∑ a, ∑ l, hσ.toContMDiffRiemannianMetric.inner x (b a) (b l) * hτ.ricciTensor x (b a) (b l)

/-- Basis independence of `ricciTrace`. -/
theorem ricciTrace_eq_sum [T2Space M] {σ τ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E)
    (hτ : τ.IsKahler E) (x : M) {ι : Type*} [Fintype ι]
    (b : have : FiniteDimensional ℝ E := .trans ℝ ℂ E
      OrthonormalBasis ι ℝ (TangentSpace 𝓘(ℝ, E)
        (WithMetric.toWithMetric hτ.toContMDiffRiemannianMetric x))) :
    ricciTrace hσ hτ x =
      ∑ a, ∑ l, hσ.toContMDiffRiemannianMetric.inner x (b a) (b l) *
        hτ.ricciTensor x (b a) (b l) := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E; let _ := kahlerRB hτ
  let x' : KahlerSpace hτ := WithMetric.toWithMetric hτ.toContMDiffRiemannianMetric x
  exact sum_quad_orthonormalBasis_eq
    (LinearMap.mk₂ ℝ (fun u₁ u₂ ↦ LinearMap.mk₂ ℝ
        (fun v₁ v₂ ↦ gσBilin hσ x u₁ v₁ * hτ.ricciTensor x u₂ v₂)
        (fun _ _ _ ↦ by simp [add_mul]) (fun _ _ _ ↦ by simp [mul_assoc])
        (fun _ _ _ ↦ by simp [mul_add]) (fun _ _ _ ↦ by simp; ring))
      (fun _ _ _ ↦ by ext; simp [add_mul]) (fun _ _ _ ↦ by ext; simp [mul_assoc])
      (fun _ _ _ ↦ by ext; simp [mul_add]) (fun _ _ _ ↦ by ext; simp; ring))
    ((stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, E) x')).map (toKahlerSpaceLIE hτ x).symm)
    (b.map (toKahlerSpaceLIE hτ x).symm)

/-- Curvature contraction form of `ricciTrace`. -/
theorem ricciTrace_eq_neg_sum_curvature [T2Space M] {σ τ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsKahler E) (hτ : τ.IsKahler E) (x : M) {ι : Type*} [Fintype ι]
    (b : have : FiniteDimensional ℝ E := .trans ℝ ℂ E
      OrthonormalBasis ι ℝ (TangentSpace 𝓘(ℝ, E)
        (WithMetric.toWithMetric hτ.toContMDiffRiemannianMetric x))) :
    have : FiniteDimensional ℝ E := .trans ℝ ℂ E
    have : ContMDiffCovariantDerivative (leviCivitaOfKahler hτ) ∞ :=
      contMDiffCovariantDerivative_leviCivitaOfKahler hτ
    ricciTrace hσ hτ x =
      -∑ k, ∑ a, hσ.toContMDiffRiemannianMetric.inner x
        ((leviCivitaOfKahler hτ).curvatureTensor x (b k) (b a) (b k)) (b a) := by
  intro _ _; let _ := kahlerRB hτ; let _ := kahlerCMDRB hτ
  let bM := b.map (toKahlerSpaceLIE hτ x).symm
  rw [ricciTrace_eq_sum hσ hτ x b]; conv_rhs => rw [Finset.sum_comm]
  rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hexp (k : ι) : hσ.toContMDiffRiemannianMetric.inner x
      ((leviCivitaOfKahler hτ).curvatureTensor x (bM k) (bM a) (bM k)) (bM a) =
      ∑ l, hσ.toContMDiffRiemannianMetric.inner x (bM l) (bM a) *
        ⟪bM l, (leviCivitaConnection 𝓘(ℝ, E) M).curvatureTensor x (bM k) (bM a) (bM k)⟫ := by
    let v : TangentSpace 𝓘(ℝ, E) x :=
      (leviCivitaConnection 𝓘(ℝ, E) M).curvatureTensor x (bM k) (bM a) (bM k)
    change gσBilin hσ x v (bM a) = _; conv_lhs => rw [← bM.sum_repr' v]
    simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, gσBilin_apply]
    refine Finset.sum_congr rfl fun l _ ↦ by ring
  change ∑ l, hσ.toContMDiffRiemannianMetric.inner x (bM a) (bM l) *
      hτ.ricciTensor x (bM a) (bM l) =
    -∑ k, hσ.toContMDiffRiemannianMetric.inner x
      ((leviCivitaOfKahler hτ).curvatureTensor x (bM k) (bM a) (bM k)) (bM a)
  simp_rw [hexp]; rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [gM_comm hσ x (bM a) (bM l), ← Finset.mul_sum, ← mul_neg,
    hτ.ricciTensor_eq_leviCivitaConnection x (bM a) (bM l),
    (leviCivitaConnection 𝓘(ℝ, E) M).ricciTensor_eq_sum_inner x bM (bM a) (bM l)]
  congr 1; rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hskew := (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, E)).inner_curvatureTensor_eq_neg
    x (bM k) (bM a) (bM l) (bM k)
  rw [real_inner_comm]; exact hskew

/-- Nonnegativity of `ricciTrace` when `Ric^τ ≥ 0`. -/
theorem ricciTrace_nonneg [T2Space M] {σ τ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E)
    (hτ : τ.IsKahler E) (x : M) (hRic : ∀ v : TangentSpace 𝓘(ℝ, E) x, 0 ≤ hτ.ricciTensor x v v) :
    0 ≤ ricciTrace hσ hτ x := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  obtain ⟨c, lam, hc00, hc11, hc01, hs00, hs11, hs01⟩ :=
    exists_simultaneousUnitaryBasis hτ hσ.invariant rfl x
  let x' : KahlerSpace hτ := WithMetric.toWithMetric hτ.toContMDiffRiemannianMetric x
  let d : Module.Basis (Fin (2 * Module.finrank ℂ E)) ℝ (TangentSpace 𝓘(ℝ, E) x') :=
    unitaryRealBasis (E := E) c
  have hortho : Orthonormal ℝ d := unitaryRealBasis_orthonormal_kahlerSpace hτ x hc00 hc11 hc01
  let ob := d.toOrthonormalBasis hortho
  rw [ricciTrace_eq_sum hσ hτ x ob]
  have hcoe (p) : (ob p : TangentSpace 𝓘(ℝ, E) x) = unitaryRealBasis c p :=
    congrFun (d.coe_toOrthonormalBasis hortho) p
  refine Finset.sum_nonneg fun a _ ↦ ?_
  rw [Finset.sum_eq_single a (fun l _ hla ↦ by
    rw [hcoe a, hcoe l, simultaneousUnitaryBasis_inner hσ x hs00 hs11 hs01]
    simp only [hla.symm, ↓reduceIte, zero_mul]) (by simp)]
  exact mul_nonneg (gM_self_nonneg hσ x (ob a)) (hRic (ob a))

/-- The fixed-metric curvature trace `tr(R^σ)(x) = ∑_{k, a} g_σ(e_k, R^σ(e_k, e_a) e_a)`. -/
def curvatureTrace [T2Space M] {σ τ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E)
    (hτ : τ.IsKahler E) (x : M) : ℝ :=
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  have : ContMDiffCovariantDerivative (leviCivitaOfKahler hσ) ∞ :=
    contMDiffCovariantDerivative_leviCivitaOfKahler hσ
  let b := stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, E)
    (WithMetric.toWithMetric hτ.toContMDiffRiemannianMetric x))
  ∑ k, ∑ a, hσ.toContMDiffRiemannianMetric.inner x (b k)
    ((leviCivitaOfKahler hσ).curvatureTensor x (b k) (b a) (b a))

/-- Basis independence of `curvatureTrace`. -/
theorem curvatureTrace_eq_sum [T2Space M] {σ τ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E)
    (hτ : τ.IsKahler E) (x : M) {ι : Type*} [Fintype ι]
    (b : have : FiniteDimensional ℝ E := .trans ℝ ℂ E
      OrthonormalBasis ι ℝ (TangentSpace 𝓘(ℝ, E)
        (WithMetric.toWithMetric hτ.toContMDiffRiemannianMetric x))) :
    have : FiniteDimensional ℝ E := .trans ℝ ℂ E
    have : ContMDiffCovariantDerivative (leviCivitaOfKahler hσ) ∞ :=
      contMDiffCovariantDerivative_leviCivitaOfKahler hσ
    curvatureTrace hσ hτ x =
      ∑ k, ∑ a, hσ.toContMDiffRiemannianMetric.inner x (b k)
        ((leviCivitaOfKahler hσ).curvatureTensor x (b k) (b a) (b a)) := by
  intro _ _; let _ := kahlerRB hτ
  let x' : KahlerSpace hτ := WithMetric.toWithMetric hτ.toContMDiffRiemannianMetric x
  exact sum_quad_orthonormalBasis_eq
    (LinearMap.mk₂ ℝ (fun u₁ u₂ ↦ LinearMap.mk₂ ℝ
        (fun v₁ v₂ ↦ gσBilin hσ x u₁ ((leviCivitaOfKahler hσ).curvatureTensor x u₂ v₁ v₂))
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp))
      (fun _ _ _ ↦ by ext; simp) (fun _ _ _ ↦ by ext; simp)
      (fun _ _ _ ↦ by ext; simp) (fun _ _ _ ↦ by ext; simp))
    ((stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, E) x')).map (toKahlerSpaceLIE hτ x).symm)
    (b.map (toKahlerSpaceLIE hτ x).symm)

/-- Skew-adjoint form of `curvatureTrace`. -/
theorem curvatureTrace_eq_neg_sum [T2Space M] {σ τ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E)
    (hτ : τ.IsKahler E) (x : M) {ι : Type*} [Fintype ι]
    (b : have : FiniteDimensional ℝ E := .trans ℝ ℂ E
      OrthonormalBasis ι ℝ (TangentSpace 𝓘(ℝ, E)
        (WithMetric.toWithMetric hτ.toContMDiffRiemannianMetric x))) :
    have : FiniteDimensional ℝ E := .trans ℝ ℂ E
    have : ContMDiffCovariantDerivative (leviCivitaOfKahler hσ) ∞ :=
      contMDiffCovariantDerivative_leviCivitaOfKahler hσ
    curvatureTrace hσ hτ x =
      -∑ k, ∑ a, hσ.toContMDiffRiemannianMetric.inner x
        ((leviCivitaOfKahler hσ).curvatureTensor x (b k) (b a) (b k)) (b a) := by
  intro _ _
  rw [curvatureTrace_eq_sum hσ hτ x b, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  let _ := kahlerRB hσ; let _ := kahlerCMDRB hσ
  let bk : TangentSpace 𝓘(ℝ, E) x := b k; let ba : TangentSpace 𝓘(ℝ, E) x := b a
  have hskew := (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, E)).inner_curvatureTensor_eq_neg
    x bk ba bk ba
  change ⟪bk, (leviCivitaConnection 𝓘(ℝ, E) M).curvatureTensor x bk ba ba⟫ =
    -⟪(leviCivitaConnection 𝓘(ℝ, E) M).curvatureTensor x bk ba bk, ba⟫
  linarith [hskew]

end TraceQuantities

end BandoMabuchi
end TauCeti

end
