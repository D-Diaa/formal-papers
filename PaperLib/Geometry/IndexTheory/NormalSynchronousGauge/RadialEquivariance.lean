/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.NormalSynchronousGauge.RadialTransport
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
import TauCeti.Geometry.Manifold.VectorBundle.Complexification
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace

/-!
# Equivariance and Compatibility of Radial Bundle Parallel Transport

Proves that `TauCeti.radialParallelBundle` agrees with `IsNormalDomain.radialParallelIsometry` for
`leviCivitaConnection`, intertwines smooth Clifford/tensor actions satisfying the covariant Leibniz
rule, and preserves `ℂ`-scalar multiplication for `ℂ`-linear metric-compatible connections, plus
a non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- `TauCeti.radialParallelBundle_leviCivita_eq_radialParallelIsometry`: compatibility with
  `IsNormalDomain.radialParallelIsometry`.
- `TauCeti.radialParallelBundle_intertwine_clifford`,
  `TauCeti.radialParallelBundle_symm_intertwine_clifford`: intertwining of smooth bundle actions
  satisfying the covariant Leibniz rule.
- `TauCeti.radialParallelBundle_smul_complex`: `ℂ`-linearity for `ℂ`-linear metric connections.
- `TauCeti.hasRadialFrameCover_euclideanSpace`, `TauCeti.radialParallelBundle_euclideanSpace`:
  non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`.
-/

@[expose] public section

noncomputable section

open Bundle CovariantDerivative Filter Finset Module Set TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold Topology

namespace TauCeti

private theorem eq_of_totalSpace_mk_eq {M F : Type*} {V : M → Type*} {α : Type*}
    (f : ∀ x, V x → α) {x₁ x₂ : M} {z₁ : V x₁} {z₂ : V x₂}
    (h : TotalSpace.mk' F x₁ z₁ = TotalSpace.mk' F x₂ z₂) : f x₁ z₁ = f x₂ z₂ := by
  obtain ⟨hx, h₂⟩ := Bundle.TotalSpace.ext_iff.mp h
  dsimp only at hx h₂; subst hx; rw [eq_of_heq h₂]

/-! ### 1. Compatibility with `IsNormalDomain.radialParallelIsometry` -/

section LeviCivitaCompat

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private theorem mul_mem_Icc_of_Icc {l r s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (h0 : (0 : ℝ) ∈ Set.Icc l r) (ht : t ∈ Set.Icc l r) : s * t ∈ Set.Icc l r :=
  ⟨by nlinarith [hs.1, hs.2, h0.1, ht.1], by nlinarith [hs.1, hs.2, h0.2, ht.2]⟩

omit [I.Boundaryless] [T2Space M] in
private theorem normal_reindexed_frame {d : ℕ} {ι : Type*} [Fintype ι] [LinearOrder ι]
    [LocallyFiniteOrderBot ι] {x₀ : M} {U : Set (TangentSpace I x₀)}
    (h : IsNormalDomain I M x₀ U) (b : OrthonormalBasis ι ℝ (TangentSpace I x₀)) (e : Fin d ≃ ι) :
    let W := riemannianExp I M x₀ '' U
    let u : Fin d → (x : M) → TangentSpace I x :=
      fun a q ↦ normalOrthonormalFrame I M x₀ U b (e a) q
    IsLocalFrameOn I E ∞ u W ∧ ∀ x ∈ W, Orthonormal ℝ (fun a ↦ u a x) := by
  have hloc := h.isLocalFrameOn_normalOrthonormalFrame b
  refine ⟨⟨fun hx ↦ (hloc.linearIndependent hx).comp e e.injective, fun {x} hx ↦ ?_,
      fun i ↦ hloc.contMDiffOn (e i)⟩,
    fun x hx ↦ (h.orthonormal_normalOrthonormalFrame b hx).comp e e.injective⟩
  change ⊤ ≤ Submodule.span ℝ (Set.range ((fun i ↦ normalOrthonormalFrame I M x₀ U b i x) ∘ e))
  rw [e.surjective.range_comp]; exact hloc.generating hx

private theorem radialParallelCoeff_hasDerivAt_frame {d : ℕ} {ι : Type*} [Fintype ι]
    [LinearOrder ι] [LocallyFiniteOrderBot ι] {x₀ : M} {U : Set (TangentSpace I x₀)}
    (h : IsNormalDomain I M x₀ U) (b : OrthonormalBasis ι ℝ (TangentSpace I x₀)) (e : Fin d ≃ ι)
    (v : TangentSpace I x₀) {l r : ℝ} (hlr : l < r) (hseg : ∀ t ∈ Set.Icc l r, t • v ∈ U)
    (h0 : 0 ∈ Set.Icc l r) {t : ℝ} (ht : t ∈ Set.Icc l r) (w : TangentSpace I x₀) :
    let u : Fin d → (x : M) → TangentSpace I x :=
      fun a q ↦ normalOrthonormalFrame I M x₀ U b (e a) q
    let bEuclid : OrthonormalBasis (Fin d) ℝ (TangentSpace I x₀) := b.reindex e.symm
    let y₂ := fun s ↦ bEuclid.repr (h.radialParallelCoefficients b v hlr.le hseg (s * t) w)
    ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt y₂ (-bundleFrameConnOp (leviCivitaConnection I M) u
        (riemannianExp I M x₀ (s • (t • v)))
        (mfderiv 𝓘(ℝ, TangentSpace I x₀) I (riemannianExp I M x₀) (s • (t • v)) (t • v))
        (y₂ s)) s := by
  intro u bEuclid y₂ s hs
  let P := leviCivitaConnection I M
  let γ : ℝ → M := fun r ↦ riemannianExp I M x₀ (r • (t • v))
  have hst := mul_mem_Icc_of_Icc hs h0 ht
  refine (bEuclid.repr.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s
    ((h.hasDerivAt_radialParallelCoefficients_apply b v hlr.le hseg w hst).scomp s
      (by simpa using (hasDerivAt_id s).mul_const t))).congr_deriv ?_
  have hvel : t • normalCoordinateField I M x₀ U v (γ s) =
      mfderiv 𝓘(ℝ, TangentSpace I x₀) I (riemannianExp I M x₀) (s • (t • v)) (t • v) := by
    have h1 := h.normalCoordinateField_riemannianExp (hseg (s * t) hst); rw [mul_smul s t v] at h1
    rw [show γ s = riemannianExp I M x₀ (s • (t • v)) from rfl, h1]
    exact ((mfderiv 𝓘(ℝ, TangentSpace I x₀) I (riemannianExp I M x₀)
      (s • (t • v))).map_smul t v).symm
  rw [PiLp.ext_iff]; intro a
  simp only [y₂, map_smul, map_neg, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul,
    bundleFrameConnOp_apply_coord]
  have hcoord_op : bEuclid.repr (b.normalFrameConnectionOperator (U := U) v (γ s)
        (h.radialParallelCoefficients b v hlr.le hseg (s * t) w)) a =
      ∑ k : Fin d, bundleFrameConnCoeff P u a k (γ s)
        (normalCoordinateField I M x₀ U v (γ s)) * y₂ s k := by
    rw [OrthonormalBasis.repr_apply_apply]; dsimp only [bEuclid]
    rw [OrthonormalBasis.coe_reindex, Equiv.symm_symm]
    change ⟪b (e a), _⟫_ℝ = _
    rw [b.inner_normalFrameConnectionOperator, ← e.sum_comp]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [bundleFrameConnCoeff_def, OrthonormalBasis.repr_apply_apply,
      OrthonormalBasis.coe_reindex, Equiv.symm_symm,
      OrthonormalBasis.normalFrameConnectionCoefficient_apply]
    rfl
  rw [show riemannianExp I M x₀ ((s * t) • v) = γ s by rw [mul_smul]]
  change t * -(bEuclid.repr (b.normalFrameConnectionOperator (U := U) v (γ s)
    (h.radialParallelCoefficients b v hlr.le hseg (s * t) w)) a) = _
  rw [hcoord_op, mul_neg, Finset.mul_sum, ← neg_eq_iff_eq_neg, neg_neg]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [← hvel, bundleFrameConnCoeff_smul_dir]; ring

private theorem leviCivita_frame_eq_radialParallelIsometry {d : ℕ}
    {ι : Type*} [Fintype ι] [LinearOrder ι] [LocallyFiniteOrderBot ι]
    {x₀ : M} {U : Set (TangentSpace I x₀)} (h : IsNormalDomain I M x₀ U)
    (b : OrthonormalBasis ι ℝ (TangentSpace I x₀)) (e : Fin d ≃ ι)
    (v : TangentSpace I x₀) {l r : ℝ} (hlr : l < r) (hseg : ∀ t ∈ Set.Icc l r, t • v ∈ U)
    (h0 : 0 ∈ Set.Icc l r) {t : ℝ} (ht : t ∈ Set.Icc l r) (w : TangentSpace I x₀) :
    radialParallelBundle (leviCivitaConnection I M) (isMetricCompatible_leviCivitaConnection I)
        x₀ (t • v) w = h.radialParallelIsometry b v hlr hseg h0 ht w := by
  let W : Set M := riemannianExp I M x₀ '' U
  let u : Fin d → (x : M) → TangentSpace I x := fun a q ↦ normalOrthonormalFrame I M x₀ U b (e a) q
  obtain ⟨hu, hu_orth⟩ := normal_reindexed_frame h b e
  have hray : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      s • (t • v) ∈ expDomain I M x₀ ∧ riemannianExp I M x₀ (s • (t • v)) ∈ W := fun s hs ↦ by
    have hm : s • (t • v) ∈ U := by
      rw [← mul_smul]; exact hseg (s * t) (mul_mem_Icc_of_Icc hs h0 ht)
    exact ⟨h.subset_expDomain hm, Set.mem_image_of_mem _ hm⟩
  let P := leviCivitaConnection I M; have hP := isMetricCompatible_leviCivitaConnection I (M := M)
  have hmk := totalSpace_mk_radialParallelBundle_eq_frameRadialParallel P hP h.isOpen_image hu
    hu_orth x₀ (t • v) hray w
  let b₀ := bundleFrameOrthonormalBasis hu hu_orth h.self_mem_image
  let bEuclid : OrthonormalBasis (Fin d) ℝ (TangentSpace I x₀) := b.reindex e.symm
  have hb₀_repr : b₀.repr w = bEuclid.repr w := by
    ext a; simp only [OrthonormalBasis.repr_apply_apply, b₀, bEuclid,
      bundleFrameOrthonormalBasis_apply, OrthonormalBasis.coe_reindex, Equiv.symm_symm,
      h.normalOrthonormalFrame_self]; rfl
  let y₁ := fun s ↦ frameRadialPropagator P h.isOpen_image hu x₀ (t • v) hray s (b₀.repr w)
  let y₂ := fun s ↦ bEuclid.repr (h.radialParallelCoefficients b v hlr.le hseg (s * t) w)
  have hy₁_d : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt y₁ (-bundleFrameConnOp (V := TangentSpace I) P u
      (riemannianExp I M x₀ (s • (t • v)))
      (mfderiv 𝓘(ℝ, TangentSpace I x₀) I (riemannianExp I M x₀) (s • (t • v)) (t • v))
      (y₁ s)) s := fun s hs ↦ by
    dsimp only [y₁]
    exact hasDerivAt_frameRadialPropagator_apply (V := TangentSpace I) P h.isOpen_image hu x₀
      (t • v) hray (b₀.repr w) hs
  have hy0 : y₁ 0 = y₂ 0 := by
    dsimp only [y₁, y₂]
    rw [frameRadialPropagator_zero, one_apply_eq_self, zero_mul,
      h.radialParallelCoefficients_zero, one_apply_eq_self, hb₀_repr]
  have hy1 : y₁ 1 = y₂ 1 := radialRay_ode_unique (V := TangentSpace I) P hP h.isOpen_image hu
    hu_orth x₀ (t • v) hray hy₁_d (radialParallelCoeff_hasDerivAt_frame h b e v hlr hseg h0 ht w)
    hy0 ⟨zero_le_one, le_rfl⟩
  have hmk_one : TotalSpace.mk' E (riemannianExp I M x₀ ((1 : ℝ) • (t • v)))
      (frameRadialParallel P hP h.isOpen_image hu hu_orth x₀ (t • v) hray 1
        ⟨zero_le_one, le_rfl⟩ w) = TotalSpace.mk' E (riemannianExp I M x₀ (t • v))
        (h.radialParallelIsometry b v hlr hseg h0 ht w) := by
    have hpar_eq : h.radialParallelIsometry b v hlr hseg h0 ht w =
        ∑ a : Fin d, y₂ 1 a • u a (riemannianExp I M x₀ (t • v)) := by
      rw [h.radialParallelIsometry_apply, IsNormalDomain.radialParallelLinearMap_apply,
        OrthonormalBasis.normalFrameExpansion_apply, ← e.sum_comp]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [y₂, bEuclid, u, one_mul, OrthonormalBasis.repr_apply_apply,
        OrthonormalBasis.coe_reindex, Equiv.symm_symm, Function.comp_apply]
    rw [eq_sum_frame_of_inner_eq hu hu_orth (hray 1 ⟨zero_le_one, le_rfl⟩).2 _ _
      (inner_frameRadialParallel_frame P hP h.isOpen_image hu hu_orth x₀ (t • v) hray 1
        ⟨zero_le_one, le_rfl⟩ w), hpar_eq]
    have hpt_eq : riemannianExp I M x₀ ((1 : ℝ) • (t • v)) = riemannianExp I M x₀ (t • v) := by
      rw [one_smul]
    have hprod : (riemannianExp I M x₀ ((1 : ℝ) • (t • v)),
          frameRadialPropagator (V := TangentSpace I) P h.isOpen_image hu x₀ (t • v) hray 1
            (b₀.repr w)) =
        (riemannianExp I M x₀ (t • v), y₂ 1) :=
      Prod.ext hpt_eq (by dsimp only [y₁] at hy1; exact hy1)
    exact congrArg (fun p : M × EuclideanSpace ℝ (Fin d) ↦
      TotalSpace.mk' E p.1 (∑ a : Fin d, p.2 a • u a p.1)) hprod
  exact eq_of_heq (Bundle.TotalSpace.ext_iff.mp (hmk.trans hmk_one)).2

/-- Compatibility of `radialParallelBundle` for `leviCivitaConnection` with `TauCeti`'s
`IsNormalDomain.radialParallelIsometry`. -/
theorem radialParallelBundle_leviCivita_eq_radialParallelIsometry
    {ι : Type*} [Fintype ι] [LinearOrder ι] [LocallyFiniteOrderBot ι]
    {x₀ : M} {U : Set (TangentSpace I x₀)} (h : IsNormalDomain I M x₀ U)
    (b : OrthonormalBasis ι ℝ (TangentSpace I x₀)) (v : TangentSpace I x₀)
    {l r : ℝ} (hlr : l < r) (hseg : ∀ t ∈ Set.Icc l r, t • v ∈ U) (h0 : 0 ∈ Set.Icc l r)
    {t : ℝ} (ht : t ∈ Set.Icc l r) (w : TangentSpace I x₀) :
    radialParallelBundle (leviCivitaConnection I M) (isMetricCompatible_leviCivitaConnection I)
        x₀ (t • v) w = h.radialParallelIsometry b v hlr hseg h0 ht w := by
  classical
  exact leviCivita_frame_eq_radialParallelIsometry h b (Fintype.equivFin ι).symm v hlr hseg h0 ht w

end LeviCivitaCompat

/-! ### 2. Clifford and tensor intertwining -/

section CliffordIntertwine

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I] [IsContMDiffRiemannianBundle I ∞ F V]

private theorem clifford_sum_cancel {d₁ d₂ : ℕ}
    (A : Fin d₁ → Fin d₁ → ℝ) (B : Fin d₂ → Fin d₂ → ℝ) (φ : Fin d₁ → ℝ) (ψ : Fin d₂ → ℝ)
    (M₁ R C₁ C₂ : Fin d₁ → Fin d₂ → ℝ) (hC₁ : ∀ l b, C₁ l b = ∑ k : Fin d₁, A k l * M₁ k b)
    (hC₂ : ∀ k m, C₂ k m = ∑ b : Fin d₂, B b m * M₁ k b) :
    (∑ k : Fin d₁, ∑ b : Fin d₂,
        ((-(∑ l : Fin d₁, A k l * φ l) * ψ b + φ k * -(∑ m : Fin d₂, B b m * ψ m)) * M₁ k b +
          φ k * ψ b * (R k b + (C₁ k b + C₂ k b)))) =
      ∑ k : Fin d₁, ∑ b : Fin d₂, φ k * ψ b * R k b := by
  have h1 : (∑ k : Fin d₁, ∑ b : Fin d₂, -(∑ l : Fin d₁, A k l * φ l) * ψ b * M₁ k b) +
      (∑ k : Fin d₁, ∑ b : Fin d₂, φ k * ψ b * C₁ k b) = 0 := by
    calc _ = (∑ b : Fin d₂, ∑ k : Fin d₁, -(∑ l : Fin d₁, A k l * φ l) * ψ b * M₁ k b) +
          ∑ b : Fin d₂, ∑ l : Fin d₁, φ l * ψ b * C₁ l b :=
          congrArg₂ (· + ·) Finset.sum_comm Finset.sum_comm
      _ = ∑ b : Fin d₂, ψ b * ((∑ k : Fin d₁, -(∑ l : Fin d₁, A k l * φ l) * M₁ k b) +
          ∑ l : Fin d₁, φ l * C₁ l b) := by
          simp only [← Finset.sum_add_distrib, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = 0 := Finset.sum_eq_zero fun b _ ↦ mul_eq_zero_of_right _
          (sum_neg_conn_cancel A φ (fun k ↦ M₁ k b) (fun l ↦ C₁ l b) (fun l ↦ hC₁ l b))
  have h2 : (∑ k : Fin d₁, ∑ b : Fin d₂, φ k * -(∑ m : Fin d₂, B b m * ψ m) * M₁ k b) +
      (∑ k : Fin d₁, ∑ b : Fin d₂, φ k * ψ b * C₂ k b) = 0 := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hk : (∑ b : Fin d₂, φ k * -(∑ m : Fin d₂, B b m * ψ m) * M₁ k b) +
        ∑ m : Fin d₂, φ k * ψ m * C₂ k m = φ k * ((∑ b : Fin d₂,
          -(∑ m : Fin d₂, B b m * ψ m) * M₁ k b) + ∑ m : Fin d₂, ψ m * C₂ k m) := by
      simp only [← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hk, sum_neg_conn_cancel B ψ (fun b ↦ M₁ k b) (fun m ↦ C₂ k m) (fun m ↦ hC₂ k m), mul_zero]
  simp only [add_mul, mul_add, Finset.sum_add_distrib]; linarith [h1, h2]

private theorem clifford_coord_hasDerivAt {d₁ d₂ : ℕ} {W₁ W₂ : Set M}
    {e : Fin d₁ → (x : M) → TangentSpace I x} {u : Fin d₂ → (x : M) → V x}
    (cov : CovariantDerivative I F V) (hcov : cov.IsMetricCompatible)
    (hW₁ : IsOpen W₁) (he : IsLocalFrameOn I E ∞ e W₁)
    (he_orth : ∀ x ∈ W₁, Orthonormal ℝ (fun a ↦ e a x))
    (hW₂ : IsOpen W₂) (hu : IsLocalFrameOn I F ∞ u W₂)
    (hu_orth : ∀ x ∈ W₂, Orthonormal ℝ (fun a ↦ u a x))
    (c : ∀ x : M, TangentSpace I x →ₗ[ℝ] (V x →ₗ[ℝ] V x))
    (hc_smooth : ∀ (W : Set M), IsOpen W → ∀ (Y : Π x, TangentSpace I x) (σ : Π x, V x),
      CMDiff[W] ∞ (fun x ↦ (TotalSpace.mk' E x (Y x) : TangentBundle I M)) →
      CMDiff[W] ∞ (T% σ) → CMDiff[W] ∞ (T% (fun x ↦ c x (Y x) (σ x))))
    (hc_leibniz : ∀ (W : Set M), IsOpen W → ∀ (Y : Π x, TangentSpace I x) (σ : Π x, V x),
      CMDiff[W] ∞ (fun x ↦ (TotalSpace.mk' E x (Y x) : TangentBundle I M)) →
      CMDiff[W] ∞ (T% σ) → ∀ x ∈ W, ∀ X : TangentSpace I x,
        cov (fun y ↦ c y (Y y) (σ y)) x X =
          c x (leviCivitaConnection I M Y x X) (σ x) + c x (Y x) (cov σ x X))
    (x₀ : M) (v : TangentSpace I x₀)
    (hray₁ : ∀ t ∈ Set.Icc (0 : ℝ) 1, t • v ∈ expDomain I M x₀ ∧ riemannianExp I M x₀ (t • v) ∈ W₁)
    (hray₂ : ∀ t ∈ Set.Icc (0 : ℝ) 1, t • v ∈ expDomain I M x₀ ∧ riemannianExp I M x₀ (t • v) ∈ W₂)
    (φ : ℝ → EuclideanSpace ℝ (Fin d₁)) (ψ : ℝ → EuclideanSpace ℝ (Fin d₂))
    (hφ : ∀ r ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ
      (-bundleFrameConnOp (leviCivitaConnection I M) e (riemannianExp I M x₀ (r • v))
        (mfderiv 𝓘(ℝ, TangentSpace I x₀) I (riemannianExp I M x₀) (r • v) v) (φ r)) r)
    (hψ : ∀ r ∈ Set.Icc (0 : ℝ) 1, HasDerivAt ψ
      (-bundleFrameConnOp cov u (riemannianExp I M x₀ (r • v))
        (mfderiv 𝓘(ℝ, TangentSpace I x₀) I (riemannianExp I M x₀) (r • v) v) (ψ r)) r)
    (y : ℝ → EuclideanSpace ℝ (Fin d₂))
    (hy_def : ∀ r a, y r a = ∑ k : Fin d₁, ∑ b : Fin d₂, φ r k * ψ r b *
      ⟪u a (riemannianExp I M x₀ (r • v)),
        c (riemannianExp I M x₀ (r • v)) (e k (riemannianExp I M x₀ (r • v)))
          (u b (riemannianExp I M x₀ (r • v)))⟫_ℝ)
    (P₁ : ∀ r ∈ Set.Icc (0 : ℝ) 1, TangentSpace I (riemannianExp I M x₀ (r • v)))
    (P₂ : ∀ r ∈ Set.Icc (0 : ℝ) 1, V (riemannianExp I M x₀ (r • v)))
    (hP_sum : ∀ r (hr : r ∈ Set.Icc (0 : ℝ) 1),
      c (riemannianExp I M x₀ (r • v)) (P₁ r hr) (P₂ r hr) =
        ∑ k : Fin d₁, ∑ b : Fin d₂, (φ r k * ψ r b) •
          c (riemannianExp I M x₀ (r • v)) (e k (riemannianExp I M x₀ (r • v)))
            (u b (riemannianExp I M x₀ (r • v))))
    (hy_inner : ∀ r (hr : r ∈ Set.Icc (0 : ℝ) 1) (a : Fin d₂),
      y r a = ⟪u a (riemannianExp I M x₀ (r • v)),
        c (riemannianExp I M x₀ (r • v)) (P₁ r hr) (P₂ r hr)⟫_ℝ) :
    ∀ r ∈ Set.Icc (0 : ℝ) 1, HasDerivAt y
      (-bundleFrameConnOp cov u (riemannianExp I M x₀ (r • v))
        (mfderiv 𝓘(ℝ, TangentSpace I x₀) I (riemannianExp I M x₀) (r • v) v) (y r)) r := by
  let γ : ℝ → M := fun r ↦ riemannianExp I M x₀ (r • v)
  let γ' := fun r : ℝ ↦ mfderiv 𝓘(ℝ, TangentSpace I x₀) I (riemannianExp I M x₀) (r • v) v
  let W := W₁ ∩ W₂; have hW : IsOpen W := hW₁.inter hW₂
  intro r hr
  refine hasDerivAt_euclideanSpace fun a ↦ ?_
  have hrem : (∑ k : Fin d₁, ∑ b : Fin d₂,
      φ r k * ψ r b * ⟪cov (u a) (γ r) (γ' r), c (γ r) (e k (γ r)) (u b (γ r))⟫_ℝ) =
      -(∑ l : Fin d₂, bundleFrameConnCoeff cov u a l (γ r) (γ' r) * y r l) :=
    (by rw [hP_sum r hr, inner_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [inner_sum]; exact Finset.sum_congr rfl fun b _ ↦ (real_inner_smul_right _ _ _).symm :
      _ = ⟪cov (u a) (γ r) (γ' r), c (γ r) (P₁ r hr) (P₂ r hr)⟫_ℝ).trans
      (sum_conn_skew_rem hcov hW₂ hu hu_orth (hray₂ r hr).2 (γ' r) a _ (y r)
        (eq_sum_frame_of_inner_eq hu hu_orth (hray₂ r hr).2 _ (y r)
          fun l ↦ (hy_inner r hr l).symm))
  have hC1 (l : Fin d₁) (b : Fin d₂) :
      ⟪u a (γ r), c (γ r) (leviCivitaConnection I M (e l) (γ r) (γ' r)) (u b (γ r))⟫_ℝ =
        ∑ k : Fin d₁, bundleFrameConnCoeff (leviCivitaConnection I M) e k l (γ r) (γ' r) *
          ⟪u a (γ r), c (γ r) (e k (γ r)) (u b (γ r))⟫_ℝ := by
    rw [cov_frame_eq_sum (leviCivitaConnection I M) he he_orth (hray₁ r hr).2 (γ' r) l,
      map_sum, LinearMap.sum_apply, inner_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, LinearMap.smul_apply, real_inner_smul_right]
  have hC2 (k : Fin d₁) (m : Fin d₂) :
      ⟪u a (γ r), c (γ r) (e k (γ r)) (cov (u m) (γ r) (γ' r))⟫_ℝ =
        ∑ b : Fin d₂, bundleFrameConnCoeff cov u b m (γ r) (γ' r) *
          ⟪u a (γ r), c (γ r) (e k (γ r)) (u b (γ r))⟫_ℝ := by
    rw [cov_frame_eq_sum cov hu hu_orth (hray₂ r hr).2 (γ' r) m,
      map_sum, inner_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [map_smul, real_inner_smul_right]
  refine ((HasDerivAt.fun_sum (u := Finset.univ) fun k _ ↦
      HasDerivAt.fun_sum (u := Finset.univ) fun b _ ↦
        ((by
          simpa only [EuclideanSpace.basisFun_inner, inner_zero_left, add_zero] using
            (hasDerivAt_const r (EuclideanSpace.basisFun (Fin d₁) ℝ k)).inner ℝ (hφ r hr)
          : HasDerivAt (fun t ↦ φ t k) _ r).mul (by
          simpa only [EuclideanSpace.basisFun_inner, inner_zero_left, add_zero] using
            (hasDerivAt_const r (EuclideanSpace.basisFun (Fin d₂) ℝ b)).inner ℝ (hψ r hr)
          : HasDerivAt (fun t ↦ ψ t b) _ r)).mul (by
          have hd := hasDerivAt_inner_frame_comp cov hcov hW₂ hu x₀ v hray₂ hr
            (((hc_smooth W hW (e k) (u b) ((he.contMDiffOn k).mono Set.inter_subset_left)
              ((hu.contMDiffOn b).mono Set.inter_subset_right)).contMDiffAt
              (hW.mem_nhds ⟨(hray₁ r hr).2, (hray₂ r hr).2⟩)).mdifferentiableAt (by simp)) a
          have hleib := hc_leibniz W hW (e k) (u b) ((he.contMDiffOn k).mono Set.inter_subset_left)
            ((hu.contMDiffOn b).mono Set.inter_subset_right) (γ r)
            ⟨(hray₁ r hr).2, (hray₂ r hr).2⟩ (γ' r)
          rwa [hleib, inner_add_right] at hd)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t ↦ hy_def t a)).congr_deriv ?_
  dsimp only [γ, γ'] at hrem hC1 hC2
  simp only [PiLp.neg_apply, bundleFrameConnOp_apply_coord, Pi.mul_apply]
  exact (clifford_sum_cancel
    (fun k l ↦ bundleFrameConnCoeff (leviCivitaConnection I M) e k l
      (riemannianExp I M x₀ (r • v))
      (mfderiv 𝓘(ℝ, TangentSpace I x₀) I (riemannianExp I M x₀) (r • v) v))
    (fun b m ↦ bundleFrameConnCoeff cov u b m
      (riemannianExp I M x₀ (r • v))
      (mfderiv 𝓘(ℝ, TangentSpace I x₀) I (riemannianExp I M x₀) (r • v) v))
    (φ r) (ψ r)
    (fun k b ↦ ⟪u a (riemannianExp I M x₀ (r • v)), c (riemannianExp I M x₀ (r • v))
      (e k (riemannianExp I M x₀ (r • v))) (u b (riemannianExp I M x₀ (r • v)))⟫_ℝ)
    (fun k b ↦ ⟪cov (u a) (riemannianExp I M x₀ (r • v))
        (mfderiv 𝓘(ℝ, TangentSpace I x₀) I (riemannianExp I M x₀) (r • v) v),
      c (riemannianExp I M x₀ (r • v))
        (e k (riemannianExp I M x₀ (r • v))) (u b (riemannianExp I M x₀ (r • v)))⟫_ℝ)
    (fun l b ↦ ⟪u a (riemannianExp I M x₀ (r • v)), c (riemannianExp I M x₀ (r • v))
      (leviCivitaConnection I M (e l) (riemannianExp I M x₀ (r • v))
        (mfderiv 𝓘(ℝ, TangentSpace I x₀) I (riemannianExp I M x₀) (r • v) v))
      (u b (riemannianExp I M x₀ (r • v)))⟫_ℝ)
    (fun k m ↦ ⟪u a (riemannianExp I M x₀ (r • v)), c (riemannianExp I M x₀ (r • v))
      (e k (riemannianExp I M x₀ (r • v)))
      (cov (u m) (riemannianExp I M x₀ (r • v))
        (mfderiv 𝓘(ℝ, TangentSpace I x₀) I (riemannianExp I M x₀) (r • v) v))⟫_ℝ)
    hC1 hC2).trans hrem

private theorem clifford_intertwine_frame {d₁ d₂ : ℕ} {W₁ W₂ : Set M}
    {e : Fin d₁ → (x : M) → TangentSpace I x} {u : Fin d₂ → (x : M) → V x}
    (cov : CovariantDerivative I F V) [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hcov : cov.IsMetricCompatible) (c : ∀ x : M, TangentSpace I x →ₗ[ℝ] (V x →ₗ[ℝ] V x))
    (hc_smooth : ∀ (W : Set M), IsOpen W → ∀ (Y : Π x, TangentSpace I x) (σ : Π x, V x),
      CMDiff[W] ∞ (fun x ↦ (TotalSpace.mk' E x (Y x) : TangentBundle I M)) →
      CMDiff[W] ∞ (T% σ) → CMDiff[W] ∞ (T% (fun x ↦ c x (Y x) (σ x))))
    (hc_leibniz : ∀ (W : Set M), IsOpen W → ∀ (Y : Π x, TangentSpace I x) (σ : Π x, V x),
      CMDiff[W] ∞ (fun x ↦ (TotalSpace.mk' E x (Y x) : TangentBundle I M)) →
      CMDiff[W] ∞ (T% σ) → ∀ x ∈ W, ∀ X : TangentSpace I x,
        cov (fun y ↦ c y (Y y) (σ y)) x X =
          c x (leviCivitaConnection I M Y x X) (σ x) + c x (Y x) (cov σ x X))
    (hW₁ : IsOpen W₁) (he : IsLocalFrameOn I E ∞ e W₁)
    (he_orth : ∀ x ∈ W₁, Orthonormal ℝ (fun a ↦ e a x))
    (hW₂ : IsOpen W₂) (hu : IsLocalFrameOn I F ∞ u W₂)
    (hu_orth : ∀ x ∈ W₂, Orthonormal ℝ (fun a ↦ u a x))
    (x₀ : M) (v : TangentSpace I x₀)
    (hray₁ : ∀ t ∈ Set.Icc (0 : ℝ) 1, t • v ∈ expDomain I M x₀ ∧ riemannianExp I M x₀ (t • v) ∈ W₁)
    (hray₂ : ∀ t ∈ Set.Icc (0 : ℝ) 1, t • v ∈ expDomain I M x₀ ∧ riemannianExp I M x₀ (t • v) ∈ W₂)
    (w : TangentSpace I x₀) (s : V x₀) :
    radialParallelBundle cov hcov x₀ v (c x₀ w s) =
      c (riemannianExp I M x₀ v) (radialParallelBundle (leviCivitaConnection I M)
        (isMetricCompatible_leviCivitaConnection I) x₀ v w)
        (radialParallelBundle cov hcov x₀ v s) := by
  let e₀ := bundleFrameOrthonormalBasis he he_orth (mem_of_radialRay_zero hray₁)
  let u₀ := bundleFrameOrthonormalBasis hu hu_orth (mem_of_radialRay_zero hray₂)
  let γ : ℝ → M := fun r ↦ riemannianExp I M x₀ (r • v)
  let φ := fun r ↦ frameRadialPropagator (leviCivitaConnection I M) hW₁ he x₀ v hray₁ r (e₀.repr w)
  let ψ := fun r ↦ frameRadialPropagator cov hW₂ hu x₀ v hray₂ r (u₀.repr s)
  let P₁ : ∀ r ∈ Set.Icc (0 : ℝ) 1, TangentSpace I (γ r) := fun r hr ↦ frameRadialParallel
    (leviCivitaConnection I M) (isMetricCompatible_leviCivitaConnection I) hW₁ he he_orth x₀ v
    hray₁ r hr w
  let P₂ : ∀ r ∈ Set.Icc (0 : ℝ) 1, V (γ r) :=
    fun r hr ↦ frameRadialParallel cov hcov hW₂ hu hu_orth x₀ v hray₂ r hr s
  let y : ℝ → EuclideanSpace ℝ (Fin d₂) := fun r ↦ (WithLp.equiv 2 (Fin d₂ → ℝ)).symm (fun a ↦
    ∑ k : Fin d₁, ∑ b : Fin d₂, φ r k * ψ r b * ⟪u a (γ r), c (γ r) (e k (γ r)) (u b (γ r))⟫_ℝ)
  have hP_sum (r : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) 1) :
      c (γ r) (P₁ r hr) (P₂ r hr) =
        ∑ k : Fin d₁, ∑ b : Fin d₂, (φ r k * ψ r b) • c (γ r) (e k (γ r)) (u b (γ r)) := by
    dsimp only [P₁, P₂, φ, ψ]
    rw [eq_sum_frame_of_inner_eq he he_orth (hray₁ r hr).2 _ _
        (inner_frameRadialParallel_frame (leviCivitaConnection I M)
          (isMetricCompatible_leviCivitaConnection I) hW₁ he he_orth x₀ v hray₁ r hr w),
      eq_sum_frame_of_inner_eq hu hu_orth (hray₂ r hr).2 _ _
        (inner_frameRadialParallel_frame cov hcov hW₂ hu hu_orth x₀ v hray₂ r hr s)]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, Finset.smul_sum,
      smul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [mul_comm]
  have hy_inner (r : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) 1) (a : Fin d₂) :
      y r a = ⟪u a (γ r), c (γ r) (P₁ r hr) (P₂ r hr)⟫_ℝ := by
    change (∑ k : Fin d₁, ∑ b : Fin d₂,
      φ r k * ψ r b * ⟪u a (γ r), c (γ r) (e k (γ r)) (u b (γ r))⟫_ℝ) = _
    rw [hP_sum r hr, inner_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [inner_sum]; exact Finset.sum_congr rfl fun _ _ ↦ (real_inner_smul_right _ _ _).symm
  have hy_deriv := clifford_coord_hasDerivAt cov hcov hW₁ he he_orth hW₂ hu hu_orth c hc_smooth
    hc_leibniz x₀ v hray₁ hray₂ φ ψ
    (fun r hr ↦ hasDerivAt_frameRadialPropagator_apply (V := TangentSpace I)
      (leviCivitaConnection I M) hW₁ he x₀ v hray₁ (e₀.repr w) hr)
    (fun r hr ↦ hasDerivAt_frameRadialPropagator_apply (V := V) cov hW₂ hu x₀ v hray₂
      (u₀.repr s) hr)
    y (fun _ _ ↦ rfl) P₁ P₂ hP_sum hy_inner
  have hmk_c : ∀ {q₁ q₂ : M} (hq : q₁ = q₂) {z₁ : TangentSpace I q₁} {z₁' : TangentSpace I q₂}
      {z₂ : V q₁} {z₂' : V q₂}, TotalSpace.mk' E q₁ z₁ = TotalSpace.mk' E q₂ z₁' →
      TotalSpace.mk' F q₁ z₂ = TotalSpace.mk' F q₂ z₂' →
      TotalSpace.mk' F q₁ (c q₁ z₁ z₂) = TotalSpace.mk' F q₂ (c q₂ z₁' z₂') := by
    intro q₁ q₂ hq z₁ z₁' z₂ z₂' hz₁ hz₂; subst hq
    obtain ⟨_, h1⟩ := Bundle.TotalSpace.ext_iff.mp hz₁; dsimp only at h1
    obtain ⟨_, h2⟩ := Bundle.TotalSpace.ext_iff.mp hz₂; dsimp only at h2
    rw [eq_of_heq h1, eq_of_heq h2]
  have hfr_eq := frameRadialParallel_eq_of_frame_curve cov hcov hW₂ hu hu_orth x₀ v hray₂
    (fun r hr ↦ c (γ r) (P₁ r hr) (P₂ r hr)) y hy_inner hy_deriv (c x₀ w s) (fun a ↦ by
      refine (hy_inner 0 ⟨le_rfl, zero_le_one⟩ a).trans ?_
      have hmk0 := hmk_c (by simp only [zero_smul, riemannianExp_zero])
        (frameRadialParallel_zero_totalSpace (leviCivitaConnection I M)
          (isMetricCompatible_leviCivitaConnection I) hW₁ he he_orth x₀ v hray₁ w)
        (frameRadialParallel_zero_totalSpace cov hcov hW₂ hu hu_orth x₀ v hray₂ s)
      exact eq_of_totalSpace_mk_eq (fun q z ↦ ⟪u a q, z⟫_ℝ) hmk0) ⟨zero_le_one, le_rfl⟩
  have hmk_rhs := hmk_c (by simp only [one_smul])
    (totalSpace_mk_radialParallelBundle_eq_frameRadialParallel (leviCivitaConnection I M)
      (isMetricCompatible_leviCivitaConnection I) hW₁ he he_orth x₀ v hray₁ w)
    (totalSpace_mk_radialParallelBundle_eq_frameRadialParallel cov hcov hW₂ hu hu_orth x₀ v hray₂ s)
  exact eq_of_heq (Bundle.TotalSpace.ext_iff.mp
    ((totalSpace_mk_radialParallelBundle_eq_frameRadialParallel cov hcov hW₂ hu hu_orth x₀ v hray₂
      (c x₀ w s)).trans ((congrArg (TotalSpace.mk' F _) hfr_eq).trans hmk_rhs.symm))).2

/-- Parallel transport along a radial geodesic intertwines any smooth bundle action
`c : ∀ x, T_x M →ₗ[ℝ] (V x →ₗ[ℝ] V x)` satisfying the covariant Leibniz rule. -/
theorem radialParallelBundle_intertwine_clifford
    (cov : CovariantDerivative I F V) [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hcov : cov.IsMetricCompatible) (c : ∀ x : M, TangentSpace I x →ₗ[ℝ] (V x →ₗ[ℝ] V x))
    (hc_smooth : ∀ (W : Set M), IsOpen W → ∀ (Y : Π x, TangentSpace I x) (σ : Π x, V x),
      CMDiff[W] ∞ (fun x ↦ (TotalSpace.mk' E x (Y x) : TangentBundle I M)) →
      CMDiff[W] ∞ (T% σ) → CMDiff[W] ∞ (T% (fun x ↦ c x (Y x) (σ x))))
    (hc_leibniz : ∀ (W : Set M), IsOpen W → ∀ (Y : Π x, TangentSpace I x) (σ : Π x, V x),
      CMDiff[W] ∞ (fun x ↦ (TotalSpace.mk' E x (Y x) : TangentBundle I M)) →
      CMDiff[W] ∞ (T% σ) → ∀ x ∈ W, ∀ X : TangentSpace I x,
        cov (fun y ↦ c y (Y y) (σ y)) x X =
          c x (leviCivitaConnection I M Y x X) (σ x) + c x (Y x) (cov σ x X))
    (x₀ : M) (v : TangentSpace I x₀) (hcover_TM : HasRadialFrameCover I E (TangentSpace I) x₀ v)
    (hcover_V : HasRadialFrameCover I F V x₀ v) (w : TangentSpace I x₀) (s : V x₀) :
    radialParallelBundle cov hcov x₀ v (c x₀ w s) =
      c (riemannianExp I M x₀ v) (radialParallelBundle (leviCivitaConnection I M)
        (isMetricCompatible_leviCivitaConnection I) x₀ v w)
        (radialParallelBundle cov hcov x₀ v s) := by
  rw [hasRadialFrameCover_def] at hcover_TM hcover_V
  obtain ⟨W₁, e, hW₁, he, he_orth, hray₁⟩ := hcover_TM
  obtain ⟨W₂, u, hW₂, hu, hu_orth, hray₂⟩ := hcover_V
  exact clifford_intertwine_frame cov hcov c hc_smooth hc_leibniz hW₁ he he_orth hW₂ hu hu_orth
    x₀ v hray₁ hray₂ w s

/-- Inverse radial parallel transport intertwines any smooth bundle action `c` satisfying the
covariant Leibniz rule. -/
theorem radialParallelBundle_symm_intertwine_clifford
    (cov : CovariantDerivative I F V) [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hcov : cov.IsMetricCompatible) (c : ∀ x : M, TangentSpace I x →ₗ[ℝ] (V x →ₗ[ℝ] V x))
    (hc_smooth : ∀ (W : Set M), IsOpen W → ∀ (Y : Π x, TangentSpace I x) (σ : Π x, V x),
      CMDiff[W] ∞ (fun x ↦ (TotalSpace.mk' E x (Y x) : TangentBundle I M)) →
      CMDiff[W] ∞ (T% σ) → CMDiff[W] ∞ (T% (fun x ↦ c x (Y x) (σ x))))
    (hc_leibniz : ∀ (W : Set M), IsOpen W → ∀ (Y : Π x, TangentSpace I x) (σ : Π x, V x),
      CMDiff[W] ∞ (fun x ↦ (TotalSpace.mk' E x (Y x) : TangentBundle I M)) →
      CMDiff[W] ∞ (T% σ) → ∀ x ∈ W, ∀ X : TangentSpace I x,
        cov (fun y ↦ c y (Y y) (σ y)) x X =
          c x (leviCivitaConnection I M Y x X) (σ x) + c x (Y x) (cov σ x X))
    (x₀ : M) (v : TangentSpace I x₀) (hcover_TM : HasRadialFrameCover I E (TangentSpace I) x₀ v)
    (hcover_V : HasRadialFrameCover I F V x₀ v)
    (w : TangentSpace I (riemannianExp I M x₀ v)) (s : V (riemannianExp I M x₀ v)) :
    (radialParallelBundle cov hcov x₀ v).symm (c (riemannianExp I M x₀ v) w s) =
      c x₀ ((radialParallelBundle (leviCivitaConnection I M)
          (isMetricCompatible_leviCivitaConnection I) x₀ v).symm w)
        ((radialParallelBundle cov hcov x₀ v).symm s) := by
  have hint := radialParallelBundle_intertwine_clifford cov hcov c hc_smooth hc_leibniz x₀ v
    hcover_TM hcover_V ((radialParallelBundle (leviCivitaConnection I M)
      (isMetricCompatible_leviCivitaConnection I) x₀ v).symm w)
    ((radialParallelBundle cov hcov x₀ v).symm s)
  simp only [LinearIsometryEquiv.apply_symm_apply] at hint
  exact (radialParallelBundle cov hcov x₀ v).symm_apply_eq.mpr hint.symm

end CliffordIntertwine

/-! ### 3. Complex linearity -/

section ComplexLinearity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℂ (V x)]
  [FiberBundle F V] [VectorBundle ℂ F V]

/-- Real inner product space induced on the complex model fibre via `rclikeToReal`. -/
local instance instComplexRealInnerF : InnerProductSpace ℝ F :=
  InnerProductSpace.rclikeToReal ℂ F

/-- Real inner product space induced on each complex bundle fibre via `rclikeToReal`. -/
local instance instComplexRealInnerV (x : M) : InnerProductSpace ℝ (V x) :=
  InnerProductSpace.rclikeToReal ℂ (V x)

/-- Real vector bundle structure restricted from a complex vector bundle. -/
local instance instComplexRealVectorBundleV : VectorBundle ℝ F V :=
  VectorBundle.restrictScalars ℝ ℂ F V

/-- Real finite-dimensionality of a finite-dimensional complex model fibre. -/
local instance instComplexRealFiniteDimensionalF : FiniteDimensional ℝ F :=
  Module.Finite.trans ℂ F

/-- A `ℂ`-linear metric-compatible smooth covariant derivative induces `ℂ`-linear radial
parallel transport on a complex inner product bundle viewed as a real Riemannian bundle via
`InnerProductSpace.rclikeToReal ℂ`. -/
theorem radialParallelBundle_smul_complex
    [ContMDiffVectorBundle ∞ F V I] [IsContMDiffRiemannianBundle I ∞ F V]
    (cov : CovariantDerivative I F V) [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hcov : cov.IsMetricCompatible)
    (hcov_I : ∀ (σ : Π x, V x) (x : M),
      MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (T% σ) x → ∀ X : TangentSpace I x,
        cov (fun y ↦ Complex.I • σ y) x X = Complex.I • cov σ x X)
    (x₀ : M) (v : TangentSpace I x₀) (hcover : HasRadialFrameCover I F V x₀ v)
    (c : ℂ) (w : V x₀) :
    radialParallelBundle cov hcov x₀ v (c • w) = c • radialParallelBundle cov hcov x₀ v w := by
  have hI : radialParallelBundle cov hcov x₀ v (Complex.I • w) =
      Complex.I • radialParallelBundle cov hcov x₀ v w := by
    rw [hasRadialFrameCover_def] at hcover
    obtain ⟨W, u, hW, hu, hu_orth, hray⟩ := hcover
    let b₀ := bundleFrameOrthonormalBasis hu hu_orth (mem_of_radialRay_zero hray)
    let d := Module.finrank ℝ F; let γ : ℝ → M := fun s ↦ riemannianExp I M x₀ (s • v)
    let ψ_w := fun s ↦ frameRadialPropagator cov hW hu x₀ v hray s (b₀.repr w)
    let P_w := fun s hs ↦ frameRadialParallel cov hcov hW hu hu_orth x₀ v hray s hs w
    let y : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ (WithLp.equiv 2 (Fin d → ℝ)).symm
      (fun a ↦ ∑ b : Fin d, ψ_w s b * ⟪u a (γ s), Complex.I • u b (γ s)⟫_ℝ)
    have hP_sum (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
        Complex.I • P_w s hs = ∑ b : Fin d, ψ_w s b • (Complex.I • u b (γ s)) := by
      dsimp only [P_w]
      rw [eq_sum_frame_of_inner_eq hu hu_orth (hray s hs).2 _ _
          (inner_frameRadialParallel_frame cov hcov hW hu hu_orth x₀ v hray s hs w),
        Finset.smul_sum]; exact Finset.sum_congr rfl fun b _ ↦ smul_comm Complex.I _ (u b (γ s))
    have hy_inner (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) (a : Fin d) :
        y s a = ⟪u a (γ s), Complex.I • P_w s hs⟫_ℝ := by
      change (∑ b : Fin d, ψ_w s b * ⟪u a (γ s), Complex.I • u b (γ s)⟫_ℝ) = _
      rw [hP_sum s hs, inner_sum]
      exact Finset.sum_congr rfl fun b _ ↦ (real_inner_smul_right _ _ _).symm
    have hI_diff : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
        (fun z : M ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z : M ↦ V z →L[ℝ] V z) z
          (Complex.smulIEquiv (V z) : V z →L[ℝ] V z)) := contMDiff_smulIEquiv_bundle
    have hy_deriv := frame_linear_comb_hasDerivAt cov hcov hW hu hu_orth x₀ v hray ψ_w
      (fun s b k ↦ bundleFrameConnCoeff cov u b k (γ s)
        (mfderiv 𝓘(ℝ, TangentSpace I x₀) I (riemannianExp I M x₀) (s • v) v))
      (fun s hs b ↦ by
        simpa only [neg_apply, PiLp.neg_apply, bundleFrameConnOp_apply_coord,
          EuclideanSpace.basisFun_inner, inner_zero_left, add_zero] using
          (hasDerivAt_const s (EuclideanSpace.basisFun (Fin d) ℝ b)).inner ℝ
            (hasDerivAt_frameRadialPropagator_apply cov hW hu x₀ v hray (b₀.repr w) hs))
      (fun s hs b ↦ by
        change MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (T% (fun x ↦ Complex.I • u b x)) (γ s)
        simpa only [ContinuousLinearEquiv.coe_coe, Complex.smulIEquiv_apply] using
          ((hI_diff (γ s)).mdifferentiableAt (by simp)).clm_bundle_apply
            ((hu.contMDiffAt hW (hray s hs).2 b).mdifferentiableAt (by simp)))
      (fun s hs k ↦ by
        rw [hcov_I (u k) (γ s) ((hu.contMDiffAt hW (hray s hs).2 k).mdifferentiableAt (by simp)),
          cov_frame_eq_sum cov hu hu_orth (hray s hs).2 _ k, Finset.smul_sum]
        exact Finset.sum_congr rfl fun b _ ↦ smul_comm Complex.I _ (u b (γ s)))
      y (fun _ _ ↦ rfl) (fun s hs ↦ Complex.I • P_w s hs)
      (fun s hs ↦ eq_sum_frame_of_inner_eq hu hu_orth (hray s hs).2 _ _
        fun l ↦ (hy_inner s hs l).symm) hP_sum
    have hfr_eq := frameRadialParallel_eq_of_frame_curve cov hcov hW hu hu_orth x₀ v hray
      (fun s hs ↦ Complex.I • P_w s hs) y hy_inner hy_deriv (Complex.I • w) (fun a ↦ by
        refine (hy_inner 0 ⟨le_rfl, zero_le_one⟩ a).trans ?_
        have hmkI : TotalSpace.mk' F (γ 0) (Complex.I • P_w 0 ⟨le_rfl, zero_le_one⟩) =
            TotalSpace.mk' F x₀ (Complex.I • w) := by
          have hP0 := frameRadialParallel_zero_totalSpace cov hcov hW hu hu_orth x₀ v hray w
          have h_smul : ∀ {q₁ q₂ : M} {z₁ : V q₁} {z₂ : V q₂},
              TotalSpace.mk' F q₁ z₁ = TotalSpace.mk' F q₂ z₂ →
              TotalSpace.mk' F q₁ (Complex.I • z₁) = TotalSpace.mk' F q₂ (Complex.I • z₂) := by
            intro q₁ q₂ z₁ z₂ hmk
            obtain ⟨hq, hz⟩ := Bundle.TotalSpace.ext_iff.mp hmk; dsimp only at hq hz
            subst hq; rw [eq_of_heq hz]
          exact h_smul hP0
        exact eq_of_totalSpace_mk_eq (fun q z ↦ ⟪u a q, z⟫_ℝ) hmkI) ⟨zero_le_one, le_rfl⟩
    have hmk_rhs := totalSpace_mk_radialParallelBundle_eq_frameRadialParallel cov hcov hW hu hu_orth
      x₀ v hray w
    have hmk_lhs := totalSpace_mk_radialParallelBundle_eq_frameRadialParallel cov hcov hW hu hu_orth
      x₀ v hray (Complex.I • w)
    have hmk_I : TotalSpace.mk' F (riemannianExp I M x₀ v)
          (Complex.I • radialParallelBundle cov hcov x₀ v w) =
        TotalSpace.mk' F (γ 1) (Complex.I • P_w 1 ⟨zero_le_one, le_rfl⟩) := by
      have h_smul : ∀ {q₁ q₂ : M} {z₁ : V q₁} {z₂ : V q₂},
          TotalSpace.mk' F q₁ z₁ = TotalSpace.mk' F q₂ z₂ →
          TotalSpace.mk' F q₁ (Complex.I • z₁) = TotalSpace.mk' F q₂ (Complex.I • z₂) := by
        intro q₁ q₂ z₁ z₂ hmk
        obtain ⟨hq, hz⟩ := Bundle.TotalSpace.ext_iff.mp hmk; dsimp only at hq hz
        subst hq; rw [eq_of_heq hz]
      exact h_smul hmk_rhs
    exact eq_of_heq (Bundle.TotalSpace.ext_iff.mp
      (hmk_lhs.trans ((congrArg (TotalSpace.mk' F _) hfr_eq).trans hmk_I.symm))).2
  rw [← Complex.re_add_im c, add_smul, map_add, Complex.coe_smul, mul_smul, Complex.coe_smul,
    map_smul, map_smul, hI, add_smul, Complex.coe_smul, mul_smul, Complex.coe_smul]

end ComplexLinearity

/-! ### 4. Non-vacuity witness on Euclidean space -/

section EuclideanWitness

private theorem isLocalFrameOn_euclidean2 :
    let I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)); let M := EuclideanSpace ℝ (Fin 2)
    let b := EuclideanSpace.basisFun (Fin 2) ℝ
    let u : Fin 2 → (x : M) → TangentSpace I x := fun a _ ↦ b a
    IsLocalFrameOn I M ∞ u Set.univ ∧ ∀ x ∈ (Set.univ : Set M), Orthonormal ℝ (fun a ↦ u a x) := by
  let I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)); let M := EuclideanSpace ℝ (Fin 2)
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  refine ⟨⟨fun _ ↦ b.toBasis.linearIndependent, fun _ ↦ by
      change ⊤ ≤ Submodule.span ℝ (Set.range (b : Fin 2 → EuclideanSpace ℝ (Fin 2)))
      rw [← b.coe_toBasis, b.toBasis.span_eq],
    fun _ ↦ (contMDiff_vectorSpace_iff_contDiff.2 contDiff_const).contMDiffOn⟩, fun x _ ↦ ?_⟩
  refine orthonormal_iff_ite.mpr fun i j ↦ ?_
  change ⟪b i, b j⟫_ℝ = if i = j then 1 else 0
  exact orthonormal_iff_ite.mp b.orthonormal i j

/-- Constant orthonormal frame on `EuclideanSpace ℝ (Fin 2)` provides a radial frame cover. -/
theorem hasRadialFrameCover_euclideanSpace (x₀ : EuclideanSpace ℝ (Fin 2))
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x₀) :
    HasRadialFrameCover 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
      (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) x₀ v := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let e := finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))
  obtain ⟨hu, hu_orth⟩ := isLocalFrameOn_euclidean2
  rw [hasRadialFrameCover_def]
  refine ⟨Set.univ, fun a _ ↦ b (e a), isOpen_univ,
    ⟨fun _ ↦ (hu.linearIndependent (Set.mem_univ _)).comp _ e.injective, fun _ ↦ by
        change ⊤ ≤ Submodule.span ℝ (Set.range ((b : Fin 2 → _) ∘ e))
        rw [e.surjective.range_comp, ← b.coe_toBasis, b.toBasis.span_eq],
      fun i ↦ hu.contMDiffOn (e i)⟩,
    fun x hx ↦ (hu_orth x hx).comp _ e.injective,
    fun _ _ ↦ ⟨by rw [expDomain_model_space]; exact Set.mem_univ _, Set.mem_univ _⟩⟩

/-- On `EuclideanSpace ℝ (Fin 2)` with its standard Levi-Civita connection, radial parallel
transport is the identity. -/
theorem radialParallelBundle_euclideanSpace (x₀ : EuclideanSpace ℝ (Fin 2))
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x₀)
    (w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x₀) :
    radialParallelBundle
        (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)))
        (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) x₀ v w = w := by
  let I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)); let M := EuclideanSpace ℝ (Fin 2)
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let u : Fin 2 → (x : M) → TangentSpace I x := fun a _ ↦ b a
  obtain ⟨hu, hu_orth⟩ := isLocalFrameOn_euclidean2
  have hray : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      t • v ∈ expDomain I M x₀ ∧ riemannianExp I M x₀ (t • v) ∈ (Set.univ : Set M) :=
    fun _ _ ↦ ⟨by rw [expDomain_model_space]; exact Set.mem_univ _, Set.mem_univ _⟩
  let b₀ := bundleFrameOrthonormalBasis hu hu_orth (Set.mem_univ x₀)
  have hzero_op (q : M) (X : TangentSpace I q) :
      bundleFrameConnOp (leviCivitaConnection I M) u q X = 0 := by
    refine bundleFrameConnOp_eq_zero_of_coeffs (leviCivitaConnection I M) u q X fun a b' ↦ ?_
    rw [bundleFrameConnCoeff_def]
    have hcov0 : leviCivitaConnection I M (u b') q X = (0 : TangentSpace I q) := by
      change leviCivitaConnection 𝓘(ℝ, M) M (fun _ : M ↦ (b b' : M)) q X = 0
      rw [leviCivitaConnection_const_model_space]
      rfl
    rw [hcov0, inner_zero_left]
  have hconst_deriv : ∀ r ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun _ : ℝ ↦ b₀.repr w) (-bundleFrameConnOp (V := TangentSpace I)
        (leviCivitaConnection I M) u (riemannianExp I M x₀ (r • v))
        (mfderiv 𝓘(ℝ, TangentSpace I x₀) I (riemannianExp I M x₀) (r • v) v) (b₀.repr w)) r :=
    fun r _ ↦ by
      rw [hzero_op]
      change HasDerivAt (fun _ : ℝ ↦ b₀.repr w) (-(0 : _ →L[ℝ] _) (b₀.repr w)) r
      simp only [zero_apply, neg_zero]
      exact hasDerivAt_const r (b₀.repr w)
  have h0_eq : (frameRadialPropagator (V := TangentSpace I) (leviCivitaConnection I M)
      isOpen_univ hu x₀ v hray 0) (b₀.repr w) = b₀.repr w := by
    have h0 := frameRadialPropagator_zero (V := TangentSpace I) (leviCivitaConnection I M)
      isOpen_univ hu x₀ v hray
    exact (congrArg (fun f ↦ f (b₀.repr w)) h0).trans (one_apply_eq_self _)
  have hprop : frameRadialPropagator (V := TangentSpace I) (leviCivitaConnection I M)
      isOpen_univ hu x₀ v hray 1 (b₀.repr w) = b₀.repr w :=
    radialRay_ode_unique (V := TangentSpace I) (u := u) (cov := leviCivitaConnection I M)
      (hcov := isMetricCompatible_leviCivitaConnection I) (hW := isOpen_univ) (hu := hu)
      (hu_orth := hu_orth) (x₀ := x₀) (v := v) (hray := hray)
      (y := fun r ↦ frameRadialPropagator (V := TangentSpace I) (leviCivitaConnection I M)
        isOpen_univ hu x₀ v hray r (b₀.repr w))
      (z := fun _ ↦ b₀.repr w)
      (fun r hr ↦ hasDerivAt_frameRadialPropagator_apply (V := TangentSpace I)
        (leviCivitaConnection I M) isOpen_univ hu x₀ v hray (b₀.repr w) hr)
      hconst_deriv h0_eq ⟨zero_le_one, le_rfl⟩
  have hfr : frameRadialParallel (leviCivitaConnection I M)
      (isMetricCompatible_leviCivitaConnection I) isOpen_univ hu hu_orth x₀ v hray 1
      ⟨zero_le_one, le_rfl⟩ w = w := by
    rw [frameRadialParallel_apply (leviCivitaConnection I M)
      (isMetricCompatible_leviCivitaConnection I) isOpen_univ hu hu_orth x₀ v hray 1
      ⟨zero_le_one, le_rfl⟩ w, hprop]
    let b₁ := bundleFrameOrthonormalBasis hu hu_orth (hray 1 ⟨zero_le_one, le_rfl⟩).2
    let w' : TangentSpace I (riemannianExp I M x₀ ((1 : ℝ) • v)) := w
    change b₁.repr.symm (b₀.repr w) = w'
    rw [b₁.repr.symm_apply_eq]; ext i
    rw [b₀.repr_apply_apply, b₁.repr_apply_apply]
    have hb0i : b₀ i = (b i : TangentSpace I x₀) :=
      bundleFrameOrthonormalBasis_apply hu hu_orth (Set.mem_univ x₀) i
    have hb1i : b₁ i = (b i : TangentSpace I (riemannianExp I M x₀ ((1 : ℝ) • v))) :=
      bundleFrameOrthonormalBasis_apply hu hu_orth (hray 1 ⟨zero_le_one, le_rfl⟩).2 i
    rw [hb0i, hb1i]
    rfl
  exact eq_of_heq ((Bundle.TotalSpace.ext_iff.mp
    (totalSpace_mk_radialParallelBundle_eq_frameRadialParallel (leviCivitaConnection I M)
      (isMetricCompatible_leviCivitaConnection I) isOpen_univ hu hu_orth x₀ v hray w)).2.trans
    (heq_of_eq hfr))

end EuclideanWitness

end TauCeti

end
