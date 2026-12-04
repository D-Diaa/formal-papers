/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.ClosedSpectrum

import PaperLib.Geometry.Riemannian.OrientationCoverEigenbasis
import PaperLib.Geometry.RiemannianMetric.RelativeSpectral
import TauCeti.Geometry.Manifold.Riemannian.Harmonic

/-!
# First-Eigenvalue Positivity and Diffeomorphism Spectral Stability

This module proves two foundational variational spectral-geometry results on compact boundaryless
Hausdorff smooth Riemannian manifolds `(M, g)` under standard Lean axioms:

1. **Positivity of the first eigenvalue on connected closed manifolds**
   (`PaperLib.Riemannian.firstEigenvalue_pos_of_connected`): for any nonempty compact connected
   Hausdorff boundaryless smooth Riemannian manifold `(M, g)` of positive dimension,
   `0 < TauCeti.Manifold.laplaceEigenvalue I M 1` (without assuming orientability).
2. **Smooth Courant–Fischer nonemptiness and two-sided diffeomorphism spectral stability**
   (`PaperLib.Riemannian.courantFischerSet_smooth_nonempty`,
   `PaperLib.Riemannian.laplaceEigenvalue_bounds_of_diffeomorph`,
   `PaperLib.Riemannian.laplaceEigenvalue_dist_le_of_diffeomorph`): for any smooth diffeomorphism
   `Φ : M₁ ≃ₘ^∞⟮I, J⟯ M₂` between closed smooth Riemannian manifolds modeled on the same
   finite-dimensional real normed space `E` of dimension `d = Module.finrank ℝ E` satisfying
   `c ^ 2 * ‖v‖ ^ 2 ≤ ‖mfderiv I J Φ x v‖ ^ 2 ≤ C ^ 2 * ‖v‖ ^ 2`, every variational eigenvalue
   satisfies
   `(c ^ d / C ^ (d + 2)) * λ_k(M₁) ≤ λ_k(M₂) ≤ (C ^ d / c ^ (d + 2)) * λ_k(M₁)`,
   together with the explicit `δ`-perturbation distance bound for `c = 1 - δ`, `C = 1 + δ`
   (`0 < δ < 1`).
3. **Concrete non-vacuity and sharpness witness**: on the flat unit circle
   `WithMetric (TauCeti.Manifold.flatAddCircleMetric 1)`, `0 < λ₁(S¹)` and rescaling the metric
   by `4` (`c = C = 2`, `d = 1`) scales every eigenvalue `λ_k` by exactly `1 / 4` (verified as a
   private non-vacuity and sharpness theorem).

## Main declarations

* `PaperLib.Riemannian.firstEigenvalue_pos_of_connected`: `0 < λ₁(M, g)` on any nonempty compact
  connected Hausdorff boundaryless smooth Riemannian manifold of positive dimension.
* `PaperLib.Riemannian.courantFischerSet_smooth_nonempty`: nonemptiness of the `k`-th smooth
  Courant–Fischer set on any nonempty closed positive-dimensional smooth Riemannian manifold.
* `PaperLib.Riemannian.laplaceEigenvalue_bounds_of_diffeomorph`: two-sided Courant–Fischer
  eigenvalue comparison under smooth quasi-isometric diffeomorphisms.
* `PaperLib.Riemannian.laplaceEigenvalue_dist_le_of_diffeomorph`: explicit absolute spectral
  perturbation bound for `(1 ± δ)`-distortion diffeomorphisms (`0 < δ < 1`).

## References

* I. Chavel, *Eigenvalues in Riemannian Geometry*, Pure and Applied Mathematics, Academic Press /
  Elsevier, 1984.
* P. Bérard, *Spectral Geometry: Direct and Inverse Problems*, Lecture Notes in Mathematics 1207,
  Springer, 1986.
* T. Aubin, *Some Nonlinear Problems in Riemannian Geometry*, Springer Monographs in Mathematics,
  Springer, 1998.
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Metric Module Set TauCeti TauCeti.Manifold TopologicalSpace
open LinearMap (BilinForm)
open scoped ContDiff ENNReal InnerProductSpace Manifold Real Topology

namespace PaperLib.Riemannian

/-! ### Section 1: First-Eigenvalue Positivity and Smooth Courant–Fischer Nonemptiness -/

section FirstEigenvaluePos

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [Nonempty M] [T2Space M] [CompactSpace M] [IsManifold I ∞ M] [I.Boundaryless]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- **Positivity of the first Laplace–Beltrami eigenvalue on closed connected manifolds**:
for any nonempty compact connected Hausdorff boundaryless smooth Riemannian manifold `(M, g)` of
positive dimension `0 < Module.finrank ℝ E` (without assuming orientability), the first variational
eigenvalue is strictly positive: `0 < laplaceEigenvalue I M 1`. -/
theorem firstEigenvalue_pos_of_connected [ConnectedSpace M]
    (hdim : 0 < Module.finrank ℝ E) :
    0 < TauCeti.Manifold.laplaceEigenvalue I M 1 := by
  obtain ⟨b, φ, hmono, h0, _, hφ_sm, hb_ae, hφ_eig⟩ :=
    TauCeti.Manifold.exists_hilbertBasis_laplaceBeltrami (I := I) (M := M) hdim
  by_contra hle
  push Not at hle
  have hlam0 : TauCeti.Manifold.laplaceEigenvalue I M 0 = 0 :=
    le_antisymm ((hmono (Nat.zero_le 1)).trans hle) h0
  have hlam1 : TauCeti.Manifold.laplaceEigenvalue I M 1 = 0 :=
    le_antisymm hle (h0.trans (hmono (Nat.zero_le 1)))
  have hΔ0 : ∀ x : M, laplaceBeltrami I (φ 0) x = 0 := fun x ↦ by
    rw [hφ_eig 0 x, hlam0]; ring
  have hΔ1 : ∀ x : M, laplaceBeltrami I (φ 1) x = 0 := fun x ↦ by
    rw [hφ_eig 1 x, hlam1]; ring
  let x₀ : M := Classical.arbitrary M
  let c₀ : ℝ := φ 0 x₀
  let c₁ : ℝ := φ 1 x₀
  have hφ0_const : ∀ x : M, φ 0 x = c₀ := fun x ↦
    TauCeti.Manifold.apply_eq_of_laplaceBeltrami_eq_zero ((hφ_sm 0).of_le (by simp)) hΔ0 x x₀
  have hφ1_const : ∀ x : M, φ 1 x = c₁ := fun x ↦
    TauCeti.Manifold.apply_eq_of_laplaceBeltrami_eq_zero ((hφ_sm 1).of_le (by simp)) hΔ1 x x₀
  let μ := riemannianVolume I M
  have hinner_eq : ∀ i j : ℕ, ⟪b i, b j⟫_ℝ = ∫ x, φ i x * φ j x ∂μ := fun i j ↦ by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hb_ae i, hb_ae j] with x hxi hxj
    simp only [RCLike.inner_apply, conj_trivial]
    rw [hxi, hxj, mul_comm]
  have h00 : (1 : ℝ) = (μ.real Set.univ) * (c₀ * c₀) := by
    have h1 : ⟪b 0, b 0⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, b.orthonormal.1 0, one_pow]
    rw [← h1, hinner_eq 0 0]
    simp_rw [hφ0_const]
    rw [integral_const, smul_eq_mul]
  have h11 : (1 : ℝ) = (μ.real Set.univ) * (c₁ * c₁) := by
    have h1 : ⟪b 1, b 1⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, b.orthonormal.1 1, one_pow]
    rw [← h1, hinner_eq 1 1]
    simp_rw [hφ1_const]
    rw [integral_const, smul_eq_mul]
  have h01 : (0 : ℝ) = (μ.real Set.univ) * (c₀ * c₁) := by
    have h0' : ⟪b 0, b 1⟫_ℝ = 0 := b.orthonormal.2 (by decide : (0 : ℕ) ≠ 1)
    rw [← h0', hinner_eq 0 1]
    simp_rw [hφ0_const, hφ1_const]
    rw [integral_const, smul_eq_mul]
  have hvol_ne : μ.real Set.univ ≠ 0 := by
    intro hV; rw [hV, zero_mul] at h00; norm_num at h00
  have hc0_ne : c₀ ≠ 0 := by
    intro hc0; rw [hc0, zero_mul, mul_zero] at h00; norm_num at h00
  have hc1_ne : c₁ ≠ 0 := by
    intro hc1; rw [hc1, zero_mul, mul_zero] at h11; norm_num at h11
  exact mul_ne_zero hvol_ne (mul_ne_zero hc0_ne hc1_ne) h01.symm

/-- **Nonemptiness of the smooth Courant–Fischer set**: on any nonempty compact boundaryless
Hausdorff smooth Riemannian manifold `(M, g)` of positive dimension `0 < Module.finrank ℝ E`, the
smooth function space `C^∞⟮I, M; ℝ⟯` contains a `(k + 1)`-dimensional subspace for every `k : ℕ`,
so the `k`-th smooth Courant–Fischer set is nonempty. -/
theorem courantFischerSet_smooth_nonempty (hdim : 0 < Module.finrank ℝ E) (k : ℕ) :
    ((TauCeti.Manifold.closedDirichletBilinForm I M).courantFischerSet
      (TauCeti.Manifold.closedMassBilinForm I M) ⊤ k).Nonempty := by
  obtain ⟨b, φ, _, _, _, hφ_sm, hb_ae, _⟩ :=
    TauCeti.Manifold.exists_hilbertBasis_laplaceBeltrami (I := I) (M := M) hdim
  let u : Fin (k + 1) → C^∞⟮I, M; ℝ⟯ := fun i ↦ ⟨φ i, hφ_sm i⟩
  have hu_lin : LinearIndependent ℝ u := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum_zero : ∑ i : Fin (k + 1), c i • b (i : ℕ) = 0 := by
      have h1 : ∀ i : Fin (k + 1),
          (↑(c i • b (i : ℕ)) : M → ℝ) =ᵐ[riemannianVolume I M] fun x ↦ c i * φ i x := fun i ↦ by
        filter_upwards [Lp.coeFn_smul (c i) (b (i : ℕ)), hb_ae i] with x hx1 hx2
        rw [hx1, Pi.smul_apply, smul_eq_mul, hx2]
      have hfin : ∀ s : Finset (Fin (k + 1)),
          (↑(∑ i ∈ s, c i • b (i : ℕ)) : M → ℝ) =ᵐ[riemannianVolume I M]
            fun x ↦ ∑ i ∈ s, c i * φ i x := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
          filter_upwards [Lp.coeFn_zero ℝ 2 (riemannianVolume I M)] with x hx
          simp only [Finset.sum_empty]
          exact hx
        | @insert a s has ih =>
          rw [Finset.sum_insert has]
          filter_upwards [Lp.coeFn_add (c a • b (a : ℕ)) (∑ i ∈ s, c i • b (i : ℕ)),
            h1 a, ih] with x hadd ha hs
          rw [hadd, Pi.add_apply, ha, hs, Finset.sum_insert has]
      have hae : (↑(∑ i : Fin (k + 1), c i • b (i : ℕ)) : M → ℝ) =ᵐ[riemannianVolume I M]
          (0 : M → ℝ) := by
        filter_upwards [hfin Finset.univ] with x hx
        rw [hx]
        have hcx : (∑ i : Fin (k + 1), c i • u i) x = 0 := by rw [hc]; rfl
        have hval : (∑ i : Fin (k + 1), c i • u i) x = ∑ i : Fin (k + 1), c i * φ i x := by
          rw [ContMDiffMap.coe_sum, Finset.sum_apply]
          exact Finset.sum_congr rfl fun i _ ↦ rfl
        exact hval.symm.trans hcx
      exact (Lp.ext_iff).mpr (hae.trans (Lp.coeFn_zero ℝ 2 (riemannianVolume I M)).symm)
    have hlin_b : LinearIndependent ℝ (fun i : Fin (k + 1) ↦ b (i : ℕ)) :=
      b.orthonormal.linearIndependent.comp Fin.val Fin.val_injective
    exact (Fintype.linearIndependent_iff.mp hlin_b) c hsum_zero
  let W : Submodule ℝ C^∞⟮I, M; ℝ⟯ := Submodule.span ℝ (Set.range u)
  have hW_fin : Module.Finite ℝ W := Module.Finite.span_of_finite ℝ (Set.finite_range u)
  have hW_dim : Module.finrank ℝ W = k + 1 := by
    rw [finrank_span_eq_card hu_lin, Fintype.card_fin]
  exact ⟨(TauCeti.Manifold.closedDirichletBilinForm I M).subspaceRayleighSup
      (TauCeti.Manifold.closedMassBilinForm I M) W,
    W, ⟨le_top, hW_fin, hW_dim⟩, rfl⟩

end FirstEigenvaluePos

/-! ### Section 2: Diffeomorphism Spectral Stability -/

section DiffeomorphismStability

private lemma exists_contMDiffRiemannianMetric_of_bundle
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [hM : IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] :
    ∃ gM : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x),
      ∀ (x : M) (v w : TangentSpace I x), inner ℝ v w = gM.inner x v w := by
  obtain ⟨g₀, hg₀_sm, hg₀_eq⟩ := hM.exists_contMDiff
  refine ⟨⟨g₀, fun b v w ↦ by rw [← hg₀_eq, ← hg₀_eq, real_inner_comm],
    fun b v hv ↦ by rw [← hg₀_eq]; exact real_inner_self_pos.2 hv,
    fun b ↦ by
      have hset : {v : TangentSpace I b | g₀ b v v < 1} =
          {v : TangentSpace I b |
            (RiemannianBundle.g (E := fun x : M ↦ TangentSpace I x)).inner b v v < 1} := by
        ext v
        simp only [Set.mem_ofPred_eq, ← hg₀_eq b v v]
        rfl
      rw [hset]
      exact (RiemannianBundle.g (E := fun x : M ↦ TangentSpace I x)).isVonNBounded b,
    hg₀_sm⟩, hg₀_eq⟩

private def withMetricSelfIsometry
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (gM : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (hgM : ∀ (x : M) (v w : TangentSpace I x), inner ℝ v w = gM.inner x v w) :
    RiemannianIsometry I I (WithMetric gM) M where
  toDiffeomorph := WithMetric.diffeomorph gM ∞
  inner_mfderiv' x v w := by
    rw [WithMetric.inner_def, WithMetric.coe_diffeomorph, hgM]

private def pullbackWithMetricIsometry
    {E H₁ H₂ M₁ M₂ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H₁] {I : ModelWithCorners ℝ E H₁}
    [TopologicalSpace H₂] {J : ModelWithCorners ℝ E H₂}
    [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I ∞ M₁]
    [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold J ∞ M₂]
    [RiemannianBundle (fun y : M₂ ↦ TangentSpace J y)]
    (g₂₀ : ContMDiffRiemannianMetric J ∞ E (fun y : M₂ ↦ TangentSpace J y))
    (hg₂₀ : ∀ (y : M₂) (v w : TangentSpace J y), inner ℝ v w = g₂₀.inner y v w)
    (Φ : M₁ ≃ₘ^∞⟮I, J⟯ M₂)
    (hΦ_sm : ContMDiff I J ((∞ : ℕ∞ω) + 1) Φ)
    (hΦ_inj : ∀ x : M₁, Function.Injective (mfderiv I J Φ x)) :
    RiemannianIsometry I J (WithMetric (g₂₀.pullback Φ hΦ_sm hΦ_inj)) M₂ :=
  let g₂ := g₂₀.pullback Φ hΦ_sm hΦ_inj
  { toDiffeomorph := (WithMetric.diffeomorph g₂ ∞).trans Φ
    inner_mfderiv' := fun x v w ↦ by
      have hx : MDifferentiableAt I J Φ x.ofWithMetric :=
        (Φ.contMDiff.mdifferentiable (by simp)).mdifferentiableAt
      have hof : MDifferentiableAt I I (WithMetric.ofWithMetric : WithMetric g₂ → M₁) x :=
        (WithMetric.contMDiff_ofWithMetric (k := 1)).mdifferentiableAt one_ne_zero
      have hcoe : ⇑((WithMetric.diffeomorph g₂ ∞).trans Φ) =
          (Φ : M₁ → M₂) ∘ WithMetric.ofWithMetric := by
        ext q
        change Φ ((WithMetric.diffeomorph g₂ ∞) q) = Φ q.ofWithMetric
        rw [WithMetric.coe_diffeomorph]
      rw [hcoe, mfderiv_comp_apply x hx hof, mfderiv_comp_apply x hx hof,
        hg₂₀, WithMetric.inner_def (g := g₂) x v w,
        ContMDiffRiemannianMetric.pullback_inner] }

private def smoothMapWithMetricEquiv
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) :
    C^∞⟮I, M; ℝ⟯ ≃ₗ[ℝ] C^∞⟮I, WithMetric g; ℝ⟯ where
  toFun u := ⟨(u : M → ℝ) ∘ WithMetric.ofWithMetric,
    u.contMDiff.comp WithMetric.contMDiff_ofWithMetric⟩
  invFun v := ⟨(v : WithMetric g → ℝ) ∘ WithMetric.toWithMetric g,
    v.contMDiff.comp WithMetric.contMDiff_toWithMetric⟩
  left_inv u := DFunLike.ext _ _ fun x ↦ by simp
  right_inv v := DFunLike.ext _ _ fun x ↦ by simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma cotangentNorm_sq_bounds_of_inner_bounds
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    {g₁ g₂ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {c C : ℝ} (hc : 0 < c)
    (hlo : ∀ (x : M) (v : TangentSpace I x), c ^ 2 * g₁.inner x v v ≤ g₂.inner x v v)
    (hhi : ∀ (x : M) (v : TangentSpace I x), g₂.inner x v v ≤ C ^ 2 * g₁.inner x v v)
    (x : M) (α : TangentSpace I x →L[ℝ] ℝ) :
    (C ^ 2)⁻¹ * (g₁.cotangentNorm x α) ^ 2 ≤ (g₂.cotangentNorm x α) ^ 2 ∧
      (g₂.cotangentNorm x α) ^ 2 ≤ (c ^ 2)⁻¹ * (g₁.cotangentNorm x α) ^ 2 := by
  obtain ⟨e, lam, hlam_pos, _, he₁, he₂, _, _, _, _, _, _, _, hcot₂, hcot₁⟩ :=
    g₁.exists_orthonormalBasis_diagonalize g₂ x
  have hlam_bounds : ∀ i, c ^ 2 ≤ (lam i) ^ 2 ∧ (lam i) ^ 2 ≤ C ^ 2 := fun i ↦ by
    have h1 := hlo x (e i)
    have h2 := hhi x (e i)
    rw [he₁ i i, he₂ i i] at h1 h2
    simp only [↓reduceIte, mul_one] at h1 h2
    exact ⟨h1, h2⟩
  have hsq₁ : (g₁.cotangentNorm x α) ^ 2 = ∑ i, (α (e i)) ^ 2 := by
    rw [hcot₁ α, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]
  have hsq₂ : (g₂.cotangentNorm x α) ^ 2 = ∑ i, (lam i)⁻¹ ^ 2 * (α (e i)) ^ 2 := by
    rw [hcot₂ α, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))]
  rw [hsq₁, hsq₂, Finset.mul_sum, Finset.mul_sum]
  refine ⟨Finset.sum_le_sum fun i _ ↦ ?_, Finset.sum_le_sum fun i _ ↦ ?_⟩
  · have hinv : (C ^ 2)⁻¹ ≤ (lam i)⁻¹ ^ 2 := by
      rw [inv_pow]
      exact inv_anti₀ (sq_pos_of_pos (hlam_pos i)) (hlam_bounds i).2
    exact mul_le_mul_of_nonneg_right hinv (sq_nonneg _)
  · have hinv : (lam i)⁻¹ ^ 2 ≤ (c ^ 2)⁻¹ := by
      rw [inv_pow]
      exact inv_anti₀ (sq_pos_of_pos hc) (hlam_bounds i).1
    exact mul_le_mul_of_nonneg_right hinv (sq_nonneg _)

private lemma courantFischerSet_nonempty_of_linearEquiv
    {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
    {a₁ b₁ : BilinForm ℝ X} {a₂ b₂ : BilinForm ℝ Y} {k : ℕ}
    (e : X ≃ₗ[ℝ] Y) (hne : (a₁.courantFischerSet b₁ ⊤ k).Nonempty) :
    (a₂.courantFischerSet b₂ ⊤ k).Nonempty := by
  obtain ⟨_, W, ⟨_, hWfin, hWdim⟩, _⟩ := hne
  let W' : Submodule ℝ Y := W.map e.toLinearMap
  have hW'fin : Module.Finite ℝ W' := Module.Finite.map W e.toLinearMap
  have hW'dim : Module.finrank ℝ W' = k + 1 := by
    rw [LinearEquiv.finrank_map_eq, hWdim]
  exact ⟨a₂.subspaceRayleighSup b₂ W', W', ⟨le_top, hW'fin, hW'dim⟩, rfl⟩

private lemma withMetric_form_bounds
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M]
    (g₁ g₂ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hlo : ∀ (x : M) (v : TangentSpace I x), c ^ 2 * g₁.inner x v v ≤ g₂.inner x v v)
    (hhi : ∀ (x : M) (v : TangentSpace I x), g₂.inner x v v ≤ C ^ 2 * g₁.inner x v v)
    (u : C^∞⟮I, M; ℝ⟯) :
    let _ : CompactSpace (WithMetric g₁) := (WithMetric.homeomorph g₁).symm.compactSpace
    let _ : CompactSpace (WithMetric g₂) := (WithMetric.homeomorph g₂).symm.compactSpace
    let e₁ := smoothMapWithMetricEquiv g₁
    let e₂ := smoothMapWithMetricEquiv g₂
    let d := Module.finrank ℝ E
    c ^ d * closedMassBilinForm I (WithMetric g₁) (e₁ u) (e₁ u) ≤
        closedMassBilinForm I (WithMetric g₂) (e₂ u) (e₂ u) ∧
      closedMassBilinForm I (WithMetric g₂) (e₂ u) (e₂ u) ≤
        C ^ d * closedMassBilinForm I (WithMetric g₁) (e₁ u) (e₁ u) ∧
      (c ^ d / C ^ 2) * closedDirichletBilinForm I (WithMetric g₁) (e₁ u) (e₁ u) ≤
        closedDirichletBilinForm I (WithMetric g₂) (e₂ u) (e₂ u) ∧
      closedDirichletBilinForm I (WithMetric g₂) (e₂ u) (e₂ u) ≤
        (C ^ d / c ^ 2) * closedDirichletBilinForm I (WithMetric g₁) (e₁ u) (e₁ u) := by
  let _ : CompactSpace (WithMetric g₁) := (WithMetric.homeomorph g₁).symm.compactSpace
  let _ : CompactSpace (WithMetric g₂) := (WithMetric.homeomorph g₂).symm.compactSpace
  let e₁ := smoothMapWithMetricEquiv g₁
  let e₂ := smoothMapWithMetricEquiv g₂
  let d := Module.finrank ℝ E
  have hvol_lo : ∀ x : M, c ^ d ≤ g₁.volumeRatio g₂ x := fun x ↦ by
    have h := g₁.rpow_le_volumeRatio_of_forall_inner_le (sq_nonneg c) hlo x
    have hpow : (c ^ 2) ^ ((d : ℝ) / 2) = c ^ d := by
      rw [← Real.rpow_natCast c 2, ← Real.rpow_mul hc.le]
      have h2 : ((2 : ℕ) : ℝ) * ((d : ℝ) / 2) = (d : ℝ) := by push_cast; ring
      rw [h2, Real.rpow_natCast]
    rwa [hpow] at h
  have hvol_hi : ∀ x : M, g₁.volumeRatio g₂ x ≤ C ^ d := fun x ↦ by
    have h := g₁.volumeRatio_le_rpow_of_forall_inner_le (sq_pos_of_pos hC) hhi x
    have hpow : (C ^ 2) ^ ((d : ℝ) / 2) = C ^ d := by
      rw [← Real.rpow_natCast C 2, ← Real.rpow_mul hC.le]
      have h2 : ((2 : ℕ) : ℝ) * ((d : ℝ) / 2) = (d : ℝ) := by push_cast; ring
      rw [h2, Real.rpow_natCast]
    rwa [hpow] at h
  have hmass_eq : ∀ (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)),
      let _ : CompactSpace (WithMetric g) := (WithMetric.homeomorph g).symm.compactSpace
      closedMassBilinForm I (WithMetric g) (smoothMapWithMetricEquiv g u)
        (smoothMapWithMetricEquiv g u) = ∫ x, u x * u x ∂g.volume := fun g ↦ by
    dsimp only
    rw [closedMassBilinForm_apply, g.integral_volume (fun x ↦ u x * u x)]
    rfl
  have hdir_eq : ∀ (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)),
      let _ : CompactSpace (WithMetric g) := (WithMetric.homeomorph g).symm.compactSpace
      closedDirichletBilinForm I (WithMetric g) (smoothMapWithMetricEquiv g u)
        (smoothMapWithMetricEquiv g u) =
        ∫ x, (g.cotangentNorm x (mvfderiv I (u : M → ℝ) x)) ^ 2 ∂g.volume := fun g ↦ by
    dsimp only
    rw [closedDirichletBilinForm_apply,
      g.integral_volume (fun x ↦ (g.cotangentNorm x (mvfderiv I (u : M → ℝ) x)) ^ 2)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only
    rw [real_inner_self_eq_norm_sq]
    have hcot := g.cotangentNorm_mvfderiv_eq_norm_mgradient (u : M → ℝ) z.ofWithMetric
    exact congrArg (· ^ 2) hcot.symm
  have hmass₁ : closedMassBilinForm I (WithMetric g₁) (e₁ u) (e₁ u) =
      ∫ x, u x * u x ∂g₁.volume := hmass_eq g₁
  have hmass₂ : closedMassBilinForm I (WithMetric g₂) (e₂ u) (e₂ u) =
      ∫ x, g₁.volumeRatio g₂ x * (u x * u x) ∂g₁.volume := by
    rw [hmass_eq g₂, g₁.integral_volume_eq_integral_volumeRatio_smul g₂]
    simp only [smul_eq_mul]
  have hdir₁ : closedDirichletBilinForm I (WithMetric g₁) (e₁ u) (e₁ u) =
      ∫ x, (g₁.cotangentNorm x (mvfderiv I (u : M → ℝ) x)) ^ 2 ∂g₁.volume := hdir_eq g₁
  have hdir₂ : closedDirichletBilinForm I (WithMetric g₂) (e₂ u) (e₂ u) =
      ∫ x, g₁.volumeRatio g₂ x *
        (g₂.cotangentNorm x (mvfderiv I (u : M → ℝ) x)) ^ 2 ∂g₁.volume := by
    rw [hdir_eq g₂, g₁.integral_volume_eq_integral_volumeRatio_smul g₂]
    simp only [smul_eq_mul]
  have hu_cont : Continuous (fun x : M ↦ u x * u x) :=
    (map_continuous u).mul (map_continuous u)
  have h_int_m₁ : Integrable (fun x : M ↦ u x * u x) g₁.volume :=
    hu_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h_int_m₂ : Integrable (fun x : M ↦ g₁.volumeRatio g₂ x * (u x * u x)) g₁.volume :=
    ((g₁.continuous_volumeRatio g₂).mul hu_cont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hu1 : ContMDiff I 𝓘(ℝ) 1 (u : M → ℝ) := u.contMDiff.of_le (by simp)
  have hd₁_cont : Continuous (fun x : M ↦ (g₁.cotangentNorm x (mvfderiv I (u : M → ℝ) x)) ^ 2) :=
    (g₁.continuous_cotangentNorm_mvfderiv hu1).pow 2
  have hd₂_cont : Continuous (fun x : M ↦ (g₂.cotangentNorm x (mvfderiv I (u : M → ℝ) x)) ^ 2) :=
    (g₂.continuous_cotangentNorm_mvfderiv hu1).pow 2
  have h_int_d₁ : Integrable
      (fun x : M ↦ (g₁.cotangentNorm x (mvfderiv I (u : M → ℝ) x)) ^ 2) g₁.volume :=
    hd₁_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h_int_d₂ : Integrable
      (fun x : M ↦ g₁.volumeRatio g₂ x *
        (g₂.cotangentNorm x (mvfderiv I (u : M → ℝ) x)) ^ 2) g₁.volume :=
    ((g₁.continuous_volumeRatio g₂).mul hd₂_cont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hmass₁, hmass₂, ← integral_const_mul]
    exact integral_mono (h_int_m₁.const_mul _) h_int_m₂ fun x ↦
      mul_le_mul_of_nonneg_right (hvol_lo x) (mul_self_nonneg _)
  · rw [hmass₁, hmass₂, ← integral_const_mul]
    exact integral_mono h_int_m₂ (h_int_m₁.const_mul _) fun x ↦
      mul_le_mul_of_nonneg_right (hvol_hi x) (mul_self_nonneg _)
  · rw [hdir₁, hdir₂, ← integral_const_mul]
    refine integral_mono (h_int_d₁.const_mul _) h_int_d₂ fun x ↦ ?_
    have hcot := (cotangentNorm_sq_bounds_of_inner_bounds hc hlo hhi x
      (mvfderiv I (u : M → ℝ) x)).1
    calc
      (c ^ d / C ^ 2) * (g₁.cotangentNorm x (mvfderiv I (u : M → ℝ) x)) ^ 2
          = c ^ d * ((C ^ 2)⁻¹ * (g₁.cotangentNorm x (mvfderiv I (u : M → ℝ) x)) ^ 2) := by ring
      _ ≤ g₁.volumeRatio g₂ x * (g₂.cotangentNorm x (mvfderiv I (u : M → ℝ) x)) ^ 2 :=
        mul_le_mul (hvol_lo x) hcot
          (mul_nonneg (inv_nonneg.mpr (sq_nonneg C)) (sq_nonneg _)) (g₁.volumeRatio_nonneg g₂ x)
  · rw [hdir₁, hdir₂, ← integral_const_mul]
    refine integral_mono h_int_d₂ (h_int_d₁.const_mul _) fun x ↦ ?_
    have hcot := (cotangentNorm_sq_bounds_of_inner_bounds hc hlo hhi x
      (mvfderiv I (u : M → ℝ) x)).2
    calc
      g₁.volumeRatio g₂ x * (g₂.cotangentNorm x (mvfderiv I (u : M → ℝ) x)) ^ 2
          ≤ C ^ d * ((c ^ 2)⁻¹ * (g₁.cotangentNorm x (mvfderiv I (u : M → ℝ) x)) ^ 2) :=
        mul_le_mul (hvol_hi x) hcot (sq_nonneg _) (pow_nonneg hC.le d)
      _ = (C ^ d / c ^ 2) * (g₁.cotangentNorm x (mvfderiv I (u : M → ℝ) x)) ^ 2 := by ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H₁ : Type*} [TopologicalSpace H₁] {I : ModelWithCorners ℝ E H₁} [I.Boundaryless]
  {H₂ : Type*} [TopologicalSpace H₂] {J : ModelWithCorners ℝ E H₂}
  {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
  [T2Space M₁] [CompactSpace M₁] [IsManifold I ∞ M₁]
  [MeasurableSpace M₁] [BorelSpace M₁]
  [RiemannianBundle (fun x : M₁ ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M₁ ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M₁ ↦ TangentSpace I x)]
  {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
  [CompactSpace M₂] [IsManifold J ∞ M₂]
  [MeasurableSpace M₂] [BorelSpace M₂]
  [RiemannianBundle (fun y : M₂ ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ E (fun y : M₂ ↦ TangentSpace J y)]
  [IsContinuousRiemannianBundle E (fun y : M₂ ↦ TangentSpace J y)]

/-- **Courant–Fischer spectral stability under smooth quasi-isometric diffeomorphisms**:
given a smooth diffeomorphism `Φ : M₁ ≃ₘ^∞⟮I, J⟯ M₂` between compact smooth Riemannian manifolds
modeled on the same finite-dimensional real normed space `E` of dimension
`d = Module.finrank ℝ E` (with `M₁` Hausdorff and `I` boundaryless), with uniform pointwise tangent
distortion `c ^ 2 * ‖v‖ ^ 2 ≤ ‖mfderiv I J Φ x v‖ ^ 2 ≤ C ^ 2 * ‖v‖ ^ 2` (`0 < c`, `0 < C`), every
variational Laplace–Beltrami eigenvalue with nonempty smooth Courant–Fischer set satisfies
`(c ^ d / C ^ (d + 2)) * λ_k(M₁) ≤ λ_k(M₂) ≤ (C ^ d / c ^ (d + 2)) * λ_k(M₁)`. -/
theorem laplaceEigenvalue_bounds_of_diffeomorph
    (Φ : M₁ ≃ₘ^∞⟮I, J⟯ M₂) {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hbound : ∀ (x : M₁) (v : TangentSpace I x),
      c ^ 2 * ‖v‖ ^ 2 ≤ ‖mfderiv I J Φ x v‖ ^ 2 ∧
        ‖mfderiv I J Φ x v‖ ^ 2 ≤ C ^ 2 * ‖v‖ ^ 2)
    (k : ℕ)
    (hne₁ : ((TauCeti.Manifold.closedDirichletBilinForm I M₁).courantFischerSet
      (TauCeti.Manifold.closedMassBilinForm I M₁) ⊤ k).Nonempty) :
    (c ^ Module.finrank ℝ E / C ^ (Module.finrank ℝ E + 2)) *
        TauCeti.Manifold.laplaceEigenvalue I M₁ k ≤
        TauCeti.Manifold.laplaceEigenvalue J M₂ k ∧
      TauCeti.Manifold.laplaceEigenvalue J M₂ k ≤
        (C ^ Module.finrank ℝ E / c ^ (Module.finrank ℝ E + 2)) *
          TauCeti.Manifold.laplaceEigenvalue I M₁ k := by
  obtain ⟨g₁, hg₁⟩ := exists_contMDiffRiemannianMetric_of_bundle (I := I) (M := M₁)
  obtain ⟨g₂₀, hg₂₀⟩ := exists_contMDiffRiemannianMetric_of_bundle (I := J) (M := M₂)
  have hΦ_sm : ContMDiff I J ((∞ : ℕ∞ω) + 1) Φ := by simpa using Φ.contMDiff
  have hΦ_inj : ∀ x : M₁, Function.Injective (mfderiv I J Φ x) := fun x ↦ by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hlo := (hbound x v).1
    rw [hv, norm_zero, zero_pow two_ne_zero] at hlo
    have hvsq : ‖v‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hlo (sq_pos_of_pos hc)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hvsq (sq_nonneg _)))
  let g₂ := g₂₀.pullback Φ hΦ_sm hΦ_inj
  let _ : CompactSpace (WithMetric g₁) := (WithMetric.homeomorph g₁).symm.compactSpace
  let _ : CompactSpace (WithMetric g₂) := (WithMetric.homeomorph g₂).symm.compactSpace
  let _ : T2Space (WithMetric g₁) := (WithMetric.homeomorph g₁).symm.t2Space
  let _ : T2Space (WithMetric g₂) := (WithMetric.homeomorph g₂).symm.t2Space
  let Ψ₁ : RiemannianIsometry I I (WithMetric g₁) M₁ := withMetricSelfIsometry g₁ hg₁
  let Ψ₂ : RiemannianIsometry I J (WithMetric g₂) M₂ :=
    pullbackWithMetricIsometry g₂₀ hg₂₀ Φ hΦ_sm hΦ_inj
  have heq₁ : TauCeti.Manifold.laplaceEigenvalue I (WithMetric g₁) k =
      TauCeti.Manifold.laplaceEigenvalue I M₁ k :=
    TauCeti.Manifold.laplaceEigenvalue_eq_of_isometry Ψ₁ k
  have heq₂ : TauCeti.Manifold.laplaceEigenvalue I (WithMetric g₂) k =
      TauCeti.Manifold.laplaceEigenvalue J M₂ k :=
    TauCeti.Manifold.laplaceEigenvalue_eq_of_isometry Ψ₂ k
  have hlo : ∀ (x : M₁) (v : TangentSpace I x), c ^ 2 * g₁.inner x v v ≤ g₂.inner x v v := by
    intro x v
    have h1 : g₁.inner x v v = ‖v‖ ^ 2 := by rw [← hg₁, real_inner_self_eq_norm_sq]
    have h2 : g₂.inner x v v = ‖mfderiv I J Φ x v‖ ^ 2 := by
      rw [ContMDiffRiemannianMetric.pullback_inner, ← hg₂₀, real_inner_self_eq_norm_sq]
    rw [h1, h2]; exact (hbound x v).1
  have hhi : ∀ (x : M₁) (v : TangentSpace I x), g₂.inner x v v ≤ C ^ 2 * g₁.inner x v v := by
    intro x v
    have h1 : g₁.inner x v v = ‖v‖ ^ 2 := by rw [← hg₁, real_inner_self_eq_norm_sq]
    have h2 : g₂.inner x v v = ‖mfderiv I J Φ x v‖ ^ 2 := by
      rw [ContMDiffRiemannianMetric.pullback_inner, ← hg₂₀, real_inner_self_eq_norm_sq]
    rw [h1, h2]; exact (hbound x v).2
  let e₁ : C^∞⟮I, M₁; ℝ⟯ ≃ₗ[ℝ] C^∞⟮I, WithMetric g₁; ℝ⟯ := smoothMapWithMetricEquiv g₁
  let e₂ : C^∞⟮I, M₁; ℝ⟯ ≃ₗ[ℝ] C^∞⟮I, WithMetric g₂; ℝ⟯ := smoothMapWithMetricEquiv g₂
  let D₁ : BilinForm ℝ C^∞⟮I, M₁; ℝ⟯ :=
    (closedDirichletBilinForm I (WithMetric g₁)).comp e₁.toLinearMap e₁.toLinearMap
  let M₁f : BilinForm ℝ C^∞⟮I, M₁; ℝ⟯ :=
    (closedMassBilinForm I (WithMetric g₁)).comp e₁.toLinearMap e₁.toLinearMap
  let D₂ : BilinForm ℝ C^∞⟮I, M₁; ℝ⟯ :=
    (closedDirichletBilinForm I (WithMetric g₂)).comp e₂.toLinearMap e₂.toLinearMap
  let M₂f : BilinForm ℝ C^∞⟮I, M₁; ℝ⟯ :=
    (closedMassBilinForm I (WithMetric g₂)).comp e₂.toLinearMap e₂.toLinearMap
  have hne_g₁ : ((closedDirichletBilinForm I (WithMetric g₁)).courantFischerSet
      (closedMassBilinForm I (WithMetric g₁)) ⊤ k).Nonempty :=
    courantFischerSet_nonempty_of_linearEquiv e₁ hne₁
  have hne_g₂ : ((closedDirichletBilinForm I (WithMetric g₂)).courantFischerSet
      (closedMassBilinForm I (WithMetric g₂)) ⊤ k).Nonempty :=
    courantFischerSet_nonempty_of_linearEquiv e₂ hne₁
  have hne_D₁ : (D₁.courantFischerSet M₁f ⊤ k).Nonempty :=
    courantFischerSet_nonempty_of_linearEquiv (LinearEquiv.refl ℝ _) hne₁
  have hne_D₂ : (D₂.courantFischerSet M₂f ⊤ k).Nonempty :=
    courantFischerSet_nonempty_of_linearEquiv (LinearEquiv.refl ℝ _) hne₁
  have hcf₁ : TauCeti.Manifold.laplaceEigenvalue I M₁ k = D₁.courantFischer M₁f ⊤ k := by
    rw [← heq₁, laplaceEigenvalue_eq_smooth hne_g₁]
    have hcomp := BilinForm.courantFischer_comp_linearEquiv
      (closedDirichletBilinForm I (WithMetric g₁)) (closedMassBilinForm I (WithMetric g₁)) e₁ ⊤ k
    rw [Submodule.map_top, LinearEquiv.range] at hcomp
    exact hcomp.symm
  have hcf₂ : TauCeti.Manifold.laplaceEigenvalue J M₂ k = D₂.courantFischer M₂f ⊤ k := by
    rw [← heq₂, laplaceEigenvalue_eq_smooth hne_g₂]
    have hcomp := BilinForm.courantFischer_comp_linearEquiv
      (closedDirichletBilinForm I (WithMetric g₂)) (closedMassBilinForm I (WithMetric g₂)) e₂ ⊤ k
    rw [Submodule.map_top, LinearEquiv.range] at hcomp
    exact hcomp.symm
  have hD₁_nn : D₁.IsNonnegOn ⊤ := fun u _ ↦ closedDirichletBilinForm_self_nonneg (e₁ u)
  have hD₂_nn : D₂.IsNonnegOn ⊤ := fun u _ ↦ closedDirichletBilinForm_self_nonneg (e₂ u)
  have hM₁_pd : M₁f.IsPosDefOn ⊤ := fun u _ hu ↦
    isPosDefOn_closedMassBilinForm (I := I) (M := WithMetric g₁) (e₁ u) trivial
      (fun h ↦ hu (e₁.injective (h.trans (map_zero e₁).symm)))
  have hM₂_pd : M₂f.IsPosDefOn ⊤ := fun u _ hu ↦
    isPosDefOn_closedMassBilinForm (I := I) (M := WithMetric g₂) (e₂ u) trivial
      (fun h ↦ hu (e₂.injective (h.trans (map_zero e₂).symm)))
  have hforms : ∀ u : C^∞⟮I, M₁; ℝ⟯,
      c ^ Module.finrank ℝ E * M₁f u u ≤ M₂f u u ∧
      M₂f u u ≤ C ^ Module.finrank ℝ E * M₁f u u ∧
      (c ^ Module.finrank ℝ E / C ^ 2) * D₁ u u ≤ D₂ u u ∧
      D₂ u u ≤ (C ^ Module.finrank ℝ E / c ^ 2) * D₁ u u := fun u ↦
    withMetric_form_bounds g₁ g₂ hc hC hlo hhi u
  let d := Module.finrank ℝ E
  rw [hcf₁, hcf₂]
  constructor
  · have hup1 := BilinForm.courantFischer_le_of_form_bounds
      (a₁ := D₁) (a₂ := D₂) (b₁ := M₁f) (b₂ := M₂f) (V := ⊤) (k := k)
      (c₁ := C ^ 2 / c ^ d) (c₂ := (C ^ d)⁻¹)
      (div_nonneg (sq_nonneg C) (pow_nonneg hc.le d))
      (inv_pos.mpr (pow_pos hC d))
      hD₁_nn hM₁_pd hM₂_pd hne_D₂
      (fun u _ ↦ by
        have h := (hforms u).2.2.1
        calc
          D₁ u u = (C ^ 2 / c ^ d) * ((c ^ d / C ^ 2) * D₁ u u) := by
            field_simp [hc.ne', hC.ne']
          _ ≤ (C ^ 2 / c ^ d) * D₂ u u :=
            mul_le_mul_of_nonneg_left h (div_nonneg (sq_nonneg C) (pow_nonneg hc.le d)))
      (fun u _ ↦ by
        have h := (hforms u).2.1
        calc
          (C ^ d)⁻¹ * M₂f u u ≤ (C ^ d)⁻¹ * (C ^ d * M₁f u u) :=
            mul_le_mul_of_nonneg_left h (inv_nonneg.mpr (pow_nonneg hC.le d))
          _ = M₁f u u := by field_simp [hC.ne'])
    have hcoeff : (C ^ 2 / c ^ d) / (C ^ d)⁻¹ = C ^ (d + 2) / c ^ d := by
      rw [div_inv_eq_mul, div_mul_eq_mul_div, ← pow_add, add_comm 2 d]
    rw [hcoeff] at hup1
    have hpos : 0 < c ^ d / C ^ (d + 2) := div_pos (pow_pos hc d) (pow_pos hC (d + 2))
    calc
      (c ^ d / C ^ (d + 2)) * D₁.courantFischer M₁f ⊤ k
          ≤ (c ^ d / C ^ (d + 2)) * ((C ^ (d + 2) / c ^ d) * D₂.courantFischer M₂f ⊤ k) :=
        mul_le_mul_of_nonneg_left hup1 hpos.le
      _ = D₂.courantFischer M₂f ⊤ k := by field_simp [hc.ne', hC.ne']
  · have hup2 := BilinForm.courantFischer_le_of_form_bounds
      (a₁ := D₂) (a₂ := D₁) (b₁ := M₂f) (b₂ := M₁f) (V := ⊤) (k := k)
      (c₁ := C ^ d / c ^ 2) (c₂ := c ^ d)
      (div_nonneg (pow_nonneg hC.le d) (sq_nonneg c))
      (pow_pos hc d)
      hD₂_nn hM₂_pd hM₁_pd hne_D₁
      (fun u _ ↦ (hforms u).2.2.2)
      (fun u _ ↦ (hforms u).1)
    have hcoeff : (C ^ d / c ^ 2) / c ^ d = C ^ d / c ^ (d + 2) := by
      rw [div_div, ← pow_add, add_comm 2 d]
    rwa [hcoeff] at hup2

private lemma one_sub_le_sub_one_of_unit_interval (d : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 - (1 - δ) ^ d / (1 + δ) ^ (d + 2) ≤ (1 + δ) ^ d / (1 - δ) ^ (d + 2) - 1 := by
  have h1m : 0 < 1 - δ := sub_pos.mpr hδ1
  have h1p : 0 < 1 + δ := by linarith
  have h1m2 : 1 - δ ^ 2 ≠ 0 := by nlinarith
  set x := (1 + δ) ^ d / (1 - δ) ^ (d + 2)
  set y := (1 - δ) ^ d / (1 + δ) ^ (d + 2)
  have hy_pos : 0 < y := div_pos (pow_pos h1m d) (pow_pos h1p (d + 2))
  have hxy : 1 < x * y := by
    have hprod : x * y = ((1 - δ ^ 2) ^ 2)⁻¹ := by
      simp only [x, y, pow_add, pow_two]
      field_simp [h1m.ne', h1p.ne', h1m2]
      ring
    rw [hprod]
    have hsq_pos : 0 < (1 - δ ^ 2) ^ 2 := sq_pos_of_pos (by nlinarith)
    have hsq_lt : (1 - δ ^ 2) ^ 2 < 1 := by
      have h1 : 1 - δ ^ 2 < 1 := by nlinarith
      have h0 : 0 < 1 - δ ^ 2 := by nlinarith
      nlinarith
    exact one_lt_inv₀ hsq_pos |>.mpr hsq_lt
  have hdiff : 0 < x * y - 1 + (1 - y) ^ 2 := by nlinarith [sq_nonneg (1 - y)]
  have hfac : x * y - 1 + (1 - y) ^ 2 = y * ((x - 1) - (1 - y)) := by ring
  rw [hfac] at hdiff
  linarith [pos_of_mul_pos_right hdiff hy_pos.le]

/-- **Quantitative spectral perturbation bound under `(1 ± δ)`-distortion diffeomorphisms**:
if `Φ : M₁ ≃ₘ^∞⟮I, J⟯ M₂` satisfies
`(1 - δ) ^ 2 * ‖v‖ ^ 2 ≤ ‖mfderiv I J Φ x v‖ ^ 2 ≤ (1 + δ) ^ 2 * ‖v‖ ^ 2` with `0 < δ < 1`, then
`|λ_k(M₂) - λ_k(M₁)| ≤ ((1 + δ) ^ d / (1 - δ) ^ (d + 2) - 1) * λ_k(M₁)` where
`d = Module.finrank ℝ E`. -/
theorem laplaceEigenvalue_dist_le_of_diffeomorph
    (Φ : M₁ ≃ₘ^∞⟮I, J⟯ M₂) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hbound : ∀ (x : M₁) (v : TangentSpace I x),
      (1 - δ) ^ 2 * ‖v‖ ^ 2 ≤ ‖mfderiv I J Φ x v‖ ^ 2 ∧
        ‖mfderiv I J Φ x v‖ ^ 2 ≤ (1 + δ) ^ 2 * ‖v‖ ^ 2)
    (k : ℕ)
    (hne₁ : ((TauCeti.Manifold.closedDirichletBilinForm I M₁).courantFischerSet
      (TauCeti.Manifold.closedMassBilinForm I M₁) ⊤ k).Nonempty) :
    |TauCeti.Manifold.laplaceEigenvalue J M₂ k - TauCeti.Manifold.laplaceEigenvalue I M₁ k| ≤
      ((1 + δ) ^ Module.finrank ℝ E / (1 - δ) ^ (Module.finrank ℝ E + 2) - 1) *
        TauCeti.Manifold.laplaceEigenvalue I M₁ k := by
  have hc : 0 < 1 - δ := sub_pos.mpr hδ1
  have hC : 0 < 1 + δ := by linarith
  obtain ⟨hlo, hhi⟩ := laplaceEigenvalue_bounds_of_diffeomorph Φ hc hC hbound k hne₁
  have hnn : 0 ≤ TauCeti.Manifold.laplaceEigenvalue I M₁ k :=
    TauCeti.Manifold.laplaceEigenvalue_nonneg k
  have hdom := one_sub_le_sub_one_of_unit_interval (Module.finrank ℝ E) hδ0 hδ1
  rw [abs_le]
  constructor
  · have h1 : -(1 - (1 - δ) ^ Module.finrank ℝ E / (1 + δ) ^ (Module.finrank ℝ E + 2)) *
        TauCeti.Manifold.laplaceEigenvalue I M₁ k ≤
        TauCeti.Manifold.laplaceEigenvalue J M₂ k - TauCeti.Manifold.laplaceEigenvalue I M₁ k := by
      linarith
    have h2 : -(((1 + δ) ^ Module.finrank ℝ E / (1 - δ) ^ (Module.finrank ℝ E + 2) - 1) *
        TauCeti.Manifold.laplaceEigenvalue I M₁ k) ≤
        -(1 - (1 - δ) ^ Module.finrank ℝ E / (1 + δ) ^ (Module.finrank ℝ E + 2)) *
          TauCeti.Manifold.laplaceEigenvalue I M₁ k := by
      have hmul := mul_le_mul_of_nonneg_right hdom hnn
      linarith
    exact h2.trans h1
  · linarith

end DiffeomorphismStability

/-! ### Section 3: Concrete Non-Vacuity and Sharpness Witness -/

section Witness

/-- **Concrete non-vacuity and sharpness witness on the flat unit circle**:
on `M₁ := WithMetric (TauCeti.Manifold.flatAddCircleMetric 1)` and its constant rescaling
`M₂ := WithMetric ((TauCeti.Manifold.flatAddCircleMetric 1).rescale (fun _ ↦ 4) ...)`
(distortion ratio `c = C = 2`, dimension `d = 1`), the first eigenvalue satisfies `0 < λ₁(M₁)` and
every variational eigenvalue satisfies `λ_k(M₂) = (1 / 4) * λ_k(M₁)`. -/
private theorem witness_laplaceEigenvalue_bounds_rescale :
    let _ : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
    let g₁ := TauCeti.Manifold.flatAddCircleMetric (1 : ℝ)
    let g₂ := g₁.rescale (fun _ ↦ (4 : ℝ)) contMDiff_const (fun _ ↦ by norm_num)
    let _ : CompactSpace (WithMetric g₁) := (WithMetric.homeomorph g₁).symm.compactSpace
    let _ : CompactSpace (WithMetric g₂) := (WithMetric.homeomorph g₂).symm.compactSpace
    0 < TauCeti.Manifold.laplaceEigenvalue 𝓘(ℝ) (WithMetric g₁) 1 ∧
      ∀ k : ℕ, TauCeti.Manifold.laplaceEigenvalue 𝓘(ℝ) (WithMetric g₂) k =
        (1 / 4 : ℝ) * TauCeti.Manifold.laplaceEigenvalue 𝓘(ℝ) (WithMetric g₁) k := by
  let _ : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  let g₁ := TauCeti.Manifold.flatAddCircleMetric (1 : ℝ)
  let g₂ := g₁.rescale (fun _ ↦ (4 : ℝ)) contMDiff_const (fun _ ↦ by norm_num)
  let _ : CompactSpace (WithMetric g₁) := (WithMetric.homeomorph g₁).symm.compactSpace
  let _ : CompactSpace (WithMetric g₂) := (WithMetric.homeomorph g₂).symm.compactSpace
  let _ : T2Space (WithMetric g₁) := (WithMetric.homeomorph g₁).symm.t2Space
  let _ : T2Space (WithMetric g₂) := (WithMetric.homeomorph g₂).symm.t2Space
  have hconn₁ : ConnectedSpace (WithMetric g₁) :=
    (WithMetric.homeomorph g₁).symm.surjective.connectedSpace
      (WithMetric.homeomorph g₁).symm.continuous
  have hdim : 0 < Module.finrank ℝ ℝ := by simp
  refine ⟨firstEigenvalue_pos_of_connected (I := 𝓘(ℝ)) (M := WithMetric g₁) hdim, fun k ↦ ?_⟩
  let Φ : WithMetric g₁ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ WithMetric g₂ :=
    (WithMetric.diffeomorph g₁ ∞).trans (WithMetric.diffeomorph g₂ ∞).symm
  have hΦq : ∀ q : WithMetric g₁, (Φ q).ofWithMetric = q.ofWithMetric := fun q ↦ by
    have h1 : (Φ q).ofWithMetric = (WithMetric.diffeomorph g₂ ∞) (Φ q) := by
      rw [WithMetric.coe_diffeomorph]
    rw [h1]
    change (WithMetric.diffeomorph g₂ ∞)
      ((WithMetric.diffeomorph g₂ ∞).symm ((WithMetric.diffeomorph g₁ ∞) q)) = q.ofWithMetric
    rw [(WithMetric.diffeomorph g₂ ∞).apply_symm_apply, WithMetric.coe_diffeomorph]
  have hbound : ∀ (x : WithMetric g₁) (v : TangentSpace 𝓘(ℝ) x),
      (2 : ℝ) ^ 2 * ‖v‖ ^ 2 ≤ ‖mfderiv 𝓘(ℝ) 𝓘(ℝ) Φ x v‖ ^ 2 ∧
        ‖mfderiv 𝓘(ℝ) 𝓘(ℝ) Φ x v‖ ^ 2 ≤ (2 : ℝ) ^ 2 * ‖v‖ ^ 2 := fun x v ↦ by
    have hnorm : ‖mfderiv 𝓘(ℝ) 𝓘(ℝ) Φ x v‖ ^ 2 = (2 : ℝ) ^ 2 * ‖v‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        WithMetric.inner_def (g := g₁), WithMetric.inner_def (g := g₂)]
      have hmf : mfderiv 𝓘(ℝ) 𝓘(ℝ) WithMetric.ofWithMetric (Φ x) (mfderiv 𝓘(ℝ) 𝓘(ℝ) Φ x v) =
          mfderiv 𝓘(ℝ) 𝓘(ℝ) WithMetric.ofWithMetric x v := by
        have hcomp := mfderiv_comp_apply x
          ((WithMetric.contMDiff_ofWithMetric (g := g₂) (k := 1)).mdifferentiableAt one_ne_zero)
          ((Φ.contMDiff.mdifferentiable (by simp)).mdifferentiableAt) v
        rw [← hcomp]
        have hfun : (WithMetric.ofWithMetric : WithMetric g₂ → AddCircle (1 : ℝ)) ∘ Φ =
            WithMetric.ofWithMetric := funext hΦq
        rw [hfun]
      rw [hmf, hΦq x, ContMDiffRiemannianMetric.rescale_inner]
      norm_num
    exact ⟨hnorm.ge, hnorm.le⟩
  have hne₁ := courantFischerSet_smooth_nonempty (I := 𝓘(ℝ)) (M := WithMetric g₁) hdim k
  obtain ⟨hlo, hhi⟩ := laplaceEigenvalue_bounds_of_diffeomorph Φ (c := 2) (C := 2)
    (by norm_num) (by norm_num) hbound k hne₁
  have hfin : Module.finrank ℝ ℝ = 1 := Module.finrank_self ℝ
  rw [hfin] at hlo hhi
  norm_num at hlo hhi
  exact le_antisymm hhi hlo

end Witness

end PaperLib.Riemannian

end
