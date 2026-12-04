/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.SlopeStability.HermitianEinstein

import TauCeti.Geometry.Manifold.Riemannian.Harmonic
import TauCeti.Geometry.Manifold.Riemannian.MaximumPrinciple
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Kähler Bochner Identity and Kobayashi Vanishing for Hermitian–Einstein Bundles

standard Lean axioms Kähler Bochner–Laplacian inequalities for smooth holomorphic and
anti-holomorphic sections
of Hermitian–Einstein holomorphic vector bundles over compact Kähler manifolds, yielding the
three-way Kobayashi vanishing trichotomy (`γ < 0`, `γ = 0`, `γ > 0`).

## Main declarations

- `TauCeti.holomorphic_section_eq_zero_of_isHermitianEinstein_neg`: Kobayashi vanishing for global
  holomorphic sections of a Hermitian–Einstein bundle with negative Einstein factor `γ < 0`.
- `TauCeti.norm_sq_holomorphic_section_const_of_isHermitianEinstein_zero`: Bochner constancy of
  the pointwise norm squared of global holomorphic sections when `γ = 0`.
- `TauCeti.antiholomorphic_section_eq_zero_of_isHermitianEinstein_pos`: dual Kobayashi vanishing
  for smooth anti-holomorphic sections (`∇_{J v} ξ = -i • ∇_v ξ`) when `γ > 0`.
-/

@[expose] public section

open Bundle ContinuousLinearMap CovariantDerivative FiberBundle MeasureTheory Set VectorField
open scoped ContDiff InnerProductSpace Manifold Topology TauCeti.ComplexManifold

noncomputable section

namespace TauCeti

section KahlerBochner

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {σ : SmoothTwoForm 𝓘(ℝ, E) M}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [∀ x, ContinuousSMul ℂ (V x)] [VectorBundle ℂ F V]
  [T2Space M] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)]

private abbrev kahlerTangentRiemannian (hσ : σ.IsKahler E) :
    RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
  ⟨hσ.toContMDiffRiemannianMetric.toRiemannianMetric⟩

omit [T2Space M] in
private theorem isKahlerStructure_ofComplexManifold_of_isKahler (hσ : σ.IsKahler E) :
    let _ := kahlerTangentRiemannian hσ
    let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
      Bundle.instIsContMDiffRiemannianBundle hσ.toContMDiffRiemannianMetric
    (SmoothAlmostComplexStructure.ofComplexManifold E M).IsKahlerStructure := by
  let _ := kahlerTangentRiemannian hσ
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    Bundle.instIsContMDiffRiemannianBundle hσ.toContMDiffRiemannianMetric
  dsimp only
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  have hHerm : (SmoothAlmostComplexStructure.ofComplexManifold E M).IsRiemannianHermitian :=
    fun x u v ↦ by
      change hσ.toContMDiffRiemannianMetric.inner x _ _ = hσ.toContMDiffRiemannianMetric.inner x u v
      simp only [SmoothTwoForm.IsKahler.toContMDiffRiemannianMetric_inner]
      exact SmoothTwoForm.invariant_iff.mp hσ.invariant x u _
  rw [SmoothAlmostComplexStructure.isKahlerStructure_ofComplexManifold_iff hHerm]
  have hfund : (SmoothAlmostComplexStructure.ofComplexManifold E M).fundamentalTwoForm = σ :=
    SmoothBundleForm.ext_eval₂ fun x u v ↦ by
      rw [hHerm.fundamentalTwoForm_eval₂_eq]
      change hσ.toContMDiffRiemannianMetric.inner x _ v = σ.eval₂ x u v
      rw [SmoothTwoForm.IsKahler.toContMDiffRiemannianMetric_inner]
      exact SmoothTwoForm.invariant_iff.mp hσ.invariant x u v
  rwa [hfund]

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M] [FiniteDimensional ℂ F]
  [∀ x, Module ℂ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, ContinuousSMul ℂ (V x)]
  [VectorBundle ℂ F V] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)] in
private theorem contMDiff_inner_self_of_section
    {h : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V} {s : Π y : M, V y}
    (hs : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) ∞ (T% s)) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (fun y ↦ h.inner y (s y) (s y)) := by
  let _ : RiemannianBundle V := ⟨h.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ F V := Bundle.instIsContMDiffRiemannianBundle h
  have hsq : (fun y ↦ h.inner y (s y) (s y)) = fun y ↦ ‖s y‖ ^ 2 := funext fun y ↦ by
    rw [← Bundle.ContMDiffRiemannianMetric.inner_eq, real_inner_self_eq_norm_sq]
  rw [hsq]; simpa [real_inner_self_eq_norm_sq] using hs.inner_bundle hs

omit [T2Space M] in
private theorem kahler_laplaceBeltrami_eq_sum_pairs (hσ : σ.IsKahler E) (f : M → ℝ) (x : M) :
    let _ := kahlerTangentRiemannian hσ;
    let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
      Bundle.instIsContMDiffRiemannianBundle hσ.toContMDiffRiemannianMetric;
    have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E;
    have : IsManifold 𝓘(ℝ, E) 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp);
    let _ : InnerProductSpace ℂ (TangentSpace 𝓘(ℝ, E) x) := kahlerTangentInnerProductSpace hσ x;
    let _ : FiniteDimensional ℂ (TangentSpace 𝓘(ℝ, E) x) := kahlerTangent_finiteDimensional hσ x;
    let b := stdOrthonormalBasis ℂ (TangentSpace 𝓘(ℝ, E) x);
    let J := SmoothAlmostComplexStructure.ofComplexManifold E M;
    TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E) f x =
      ∑ α, (TauCeti.Manifold.hessian 𝓘(ℝ, E) f x (b α) (b α) +
        TauCeti.Manifold.hessian 𝓘(ℝ, E) f x (J x (b α)) (J x (b α))) := by
  let _ := kahlerTangentRiemannian hσ
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    Bundle.instIsContMDiffRiemannianBundle hσ.toContMDiffRiemannianMetric
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  have : IsManifold 𝓘(ℝ, E) 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  let _ : InnerProductSpace ℂ (TangentSpace 𝓘(ℝ, E) x) := kahlerTangentInnerProductSpace hσ x
  let _ : FiniteDimensional ℂ (TangentSpace 𝓘(ℝ, E) x) := kahlerTangent_finiteDimensional hσ x
  dsimp only
  have : IsScalarTower ℝ ℂ (TangentSpace 𝓘(ℝ, E) x) :=
    AlmostComplexStructure.complexInnerProductSpace_isScalarTower _ _
  let b := stdOrthonormalBasis ℂ (TangentSpace 𝓘(ℝ, E) x)
  let J := SmoothAlmostComplexStructure.ofComplexManifold E M
  let ι := Fin (Module.finrank ℂ (TangentSpace 𝓘(ℝ, E) x))
  have h2 : Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) x) =
      2 * Module.finrank ℂ (TangentSpace 𝓘(ℝ, E) x) := by
    simpa [Complex.finrank_real_complex] using
      (Module.finrank_mul_finrank ℝ ℂ (TangentSpace 𝓘(ℝ, E) x)).symm
  by_cases hι : IsEmpty ι
  · have h0 : Module.finrank ℂ (TangentSpace 𝓘(ℝ, E) x) = 0 :=
      Nat.eq_zero_of_le_zero (by by_contra hp; exact hι.false ⟨0, Nat.pos_of_ne_zero (by omega)⟩)
    rw [TauCeti.Manifold.laplaceBeltrami_eq_sum_hessian 𝓘(ℝ, E) f x
      (stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, E) x))]; simp [h2, h0]
  · have : Nonempty (ι ⊕ ι) := ⟨Sum.inl (not_isEmpty_iff.mp hι).some⟩
    have hK := isKahlerStructure_ofComplexManifold_of_isKahler hσ
    let vR : ι ⊕ ι → TangentSpace 𝓘(ℝ, E) x := Sum.elim b (fun α ↦ J x (b α))
    have hb_re (α β : ι) : (inner ℂ (b α) (b β)).re = if α = β then 1 else 0 := by
      by_cases h : α = β
      · subst h; rw [ite_eq_left rfl, inner_self_eq_norm_sq_to_K, b.orthonormal.1 α]; norm_num
      · rw [ite_eq_right h, b.orthonormal.2 h]; simp
    have hb_im (α β : ι) : (inner ℂ (b α) (Complex.I • b β)).re = 0 := by
      rw [inner_smul_right]; by_cases h : α = β
      · subst h; rw [inner_self_eq_norm_sq_to_K, b.orthonormal.1 α]; norm_num
      · rw [b.orthonormal.2 h]; simp
    have horth : Orthonormal ℝ vR := by
      rw [orthonormal_iff_ite]; rintro (α | α) (β | β)
      · change hσ.toContMDiffRiemannianMetric.inner x (b α) (b β) = _
        rw [← kahlerTangentInnerProductSpace_re_inner hσ x, hb_re]; simp
      · change hσ.toContMDiffRiemannianMetric.inner x (b α) (J x (b β)) = _
        rw [← kahlerTangentInnerProductSpace_re_inner hσ x,
          ← kahlerTangentInnerProductSpace_I_smul hσ x, hb_im]; simp
      · change hσ.toContMDiffRiemannianMetric.inner x (J x (b α)) (b β) = _
        rw [← kahlerTangentInnerProductSpace_re_inner hσ x,
          ← kahlerTangentInnerProductSpace_I_smul hσ x, ← inner_conj_symm, Complex.conj_re, hb_im]
        simp
      · change hσ.toContMDiffRiemannianMetric.inner x (J x (b α)) (J x (b β)) = _
        rw [show hσ.toContMDiffRiemannianMetric.inner x (J x (b α)) (J x (b β)) =
          hσ.toContMDiffRiemannianMetric.inner x (b α) (b β) from hK.1 x (b α) (b β),
          ← kahlerTangentInnerProductSpace_re_inner hσ x, hb_re]; simp
    let bR : OrthonormalBasis (ι ⊕ ι) ℝ (TangentSpace 𝓘(ℝ, E) x) :=
      (basisOfOrthonormalOfCardEqFinrank horth (by simp [ι, h2, two_mul])).toOrthonormalBasis
        (by rwa [coe_basisOfOrthonormalOfCardEqFinrank])
    have hbR (k : ι ⊕ ι) : bR k = vR k := by
      dsimp only [bR]
      rw [Module.Basis.coe_toOrthonormalBasis, coe_basisOfOrthonormalOfCardEqFinrank]
    rw [TauCeti.Manifold.laplaceBeltrami_eq_sum_hessian 𝓘(ℝ, E) f x bR, Fintype.sum_sum_type,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun α _ ↦ by simp only [hbR, vR, Sum.elim_inl, Sum.elim_inr]; rfl

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] [T2Space M]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)] in
private theorem mvfderiv_real_inner_of_isBundleChernConnection
    {h : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V}
    {hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w}
    {cov : CovariantDerivative 𝓘(ℝ, E) F V}
    (hC : IsBundleChernConnection E F V h hI cov) {y : M} {a b : Π z : M, V z}
    (ha : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (T% a) y)
    (hb : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (T% b) y)
    (v : TangentSpace 𝓘(ℝ, E) y) :
    mvfderiv 𝓘(ℝ, E) (fun z ↦ h.inner z (a z) (b z)) y v =
      h.inner y (cov a y v) (b y) + h.inner y (a y) (cov b y v) := by
  let _ : RiemannianBundle V := ⟨h.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ F V := Bundle.instIsContMDiffRiemannianBundle h
  have hre : (fun z ↦ h.inner z (a z) (b z)) = Complex.reCLM ∘ fun z ↦
      (let _ := h.complexInnerProductSpace hI z; inner ℂ (a z) (b z)) :=
    funext fun z ↦ by simp [Bundle.ContMDiffRiemannianMetric.inner_eq]
  have h1 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) (fun z ↦ h.inner z (a z) (b z)) y := by
    simpa [Bundle.ContMDiffRiemannianMetric.inner_eq] using
      MDifferentiableAt.inner_bundle (IB := 𝓘(ℝ, E)) (IM := 𝓘(ℝ, E)) (F := F) (E := V) ha hb
  have h2 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) (fun z ↦ h.inner z ((Complex.I • a) z) (b z)) y := by
    simpa [Bundle.ContMDiffRiemannianMetric.inner_eq] using
      MDifferentiableAt.inner_bundle (IB := 𝓘(ℝ, E)) (IM := 𝓘(ℝ, E)) (F := F) (E := V)
        (ha.const_smul_section Complex.I) hb
  have hmd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) (fun z ↦
      let _ := h.complexInnerProductSpace hI z; inner ℂ (a z) (b z)) y := by
    convert (Complex.ofRealCLM.mdifferentiableAt.comp y h1).add
      ((Complex.I • Complex.ofRealCLM).mdifferentiableAt.comp y h2) using 1
    ext z; change (let _ := h.complexInnerProductSpace hI z; inner ℂ (a z) (b z)) = _
    rw [h.complexInnerProductSpace_inner hI z]; simp [smul_eq_mul]
  rw [hre, Complex.reCLM.mvfderiv_comp_apply hmd v, (isBundleChernConnection_iff.mp hC).2.1 ha hb v]
  simp [h.complexInnerProductSpace_inner hI y]

private theorem kahler_signed_bochner_pair (hσ : σ.IsKahler E)
    {h : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V}
    {hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w}
    {cov : CovariantDerivative 𝓘(ℝ, E) F V} [ContMDiffCovariantDerivative cov ∞]
    (hC : IsBundleChernConnection E F V h hI cov) {ε : ℝ} (hε : ε ^ 2 = 1) {s : Π y : M, V y}
    (hs : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) ∞ (T% s))
    (hJcov : ∀ y (v : TangentSpace 𝓘(ℝ, E) y),
      cov s y (SmoothAlmostComplexStructure.ofComplexManifold E M y v) =
        ((ε : ℂ) * Complex.I) • cov s y v) (x : M) (u : TangentSpace 𝓘(ℝ, E) x) :
    let _ := kahlerTangentRiemannian hσ;
    let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
      Bundle.instIsContMDiffRiemannianBundle hσ.toContMDiffRiemannianMetric;
    have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E;
    have : FiniteDimensional ℝ F := FiniteDimensional.trans ℝ ℂ F;
    have : IsManifold 𝓘(ℝ, E) 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp);
    let J := SmoothAlmostComplexStructure.ofComplexManifold E M;
    let f : M → ℝ := fun y ↦ h.inner y (s y) (s y);
    (-2 * ε * h.inner x (Complex.I • cov.curvatureTensor x u (J x u) (s x)) (s x)) ≤
      TauCeti.Manifold.hessian 𝓘(ℝ, E) f x u u +
        TauCeti.Manifold.hessian 𝓘(ℝ, E) f x (J x u) (J x u) := by
  let _ := kahlerTangentRiemannian hσ
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    Bundle.instIsContMDiffRiemannianBundle hσ.toContMDiffRiemannianMetric
  let _ : RiemannianBundle V := ⟨h.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ F V := Bundle.instIsContMDiffRiemannianBundle h
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  have : FiniteDimensional ℝ F := FiniteDimensional.trans ℝ ℂ F
  have : IsManifold 𝓘(ℝ, E) 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  dsimp only
  have hK := isKahlerStructure_ofComplexManifold_of_isKahler hσ
  let J := SmoothAlmostComplexStructure.ofComplexManifold E M
  let f : M → ℝ := fun y ↦ h.inner y (s y) (s y)
  have hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f := contMDiff_inner_self_of_section hs
  have hcoe (y : M) (r : ℝ) (w : V y) : (r : ℂ) • w = r • w := by
    rw [← Complex.coe_algebraMap, algebraMap_smul]
  have hdf (y : M) (v : TangentSpace 𝓘(ℝ, E) y) :
      mvfderiv 𝓘(ℝ, E) f y v = 2 * h.inner y (cov s y v) (s y) := by
    have := mvfderiv_real_inner_of_isBundleChernConnection hC
      (hs.mdifferentiable (by simp) y) (hs.mdifferentiable (by simp) y) v
    have hsym : h.inner y (s y) (cov s y v) = h.inner y (cov s y v) (s y) := by
      simp only [← Bundle.ContMDiffRiemannianMetric.inner_eq]; exact real_inner_comm _ _
    linarith
  have hdZ (Z : Π y : M, TangentSpace 𝓘(ℝ, E) y) (hZ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (T% Z))
      (v : TangentSpace 𝓘(ℝ, E) x) (hZx : Z x = v) :
      mvfderiv 𝓘(ℝ, E) (fun y ↦ mvfderiv 𝓘(ℝ, E) f y (Z y)) x v =
        2 * (h.inner x (cov (fun y ↦ cov s y (Z y)) x v) (s x) +
          h.inner x (cov s x v) (cov s x v)) := by
    let sZ : Π y : M, V y := fun y ↦ cov s y (Z y)
    have hsZ : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) ∞ (T% sZ) := cov.contMDiff_apply hZ hs
    have hmdZ : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) (fun y ↦ h.inner y (sZ y) (s y)) x := by
      simpa [Bundle.ContMDiffRiemannianMetric.inner_eq] using
        (hsZ.inner_bundle hs).mdifferentiable (by simp) x
    rw [show (fun y ↦ mvfderiv 𝓘(ℝ, E) f y (Z y)) = fun y ↦ (2 : ℝ) • h.inner y (sZ y) (s y) from
      funext fun y ↦ hdf y (Z y), mvfderiv_const_smul hmdZ, smul_apply, smul_eq_mul,
      mvfderiv_real_inner_of_isBundleChernConnection hC
        (hsZ.mdifferentiable (by simp) x) (hs.mdifferentiable (by simp) x) v,
      show sZ x = cov s x v by simp [sZ, hZx]]
  have hcov_rsmul (c : ℝ) (a : Π y : M, V y)
      (ha : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (T% a) x)
      (v : TangentSpace 𝓘(ℝ, E) x) : cov (c • a) x v = c • cov a x v := by
    change cov ((fun _ : M ↦ c) • a) x v = _
    simpa [mvfderiv_const] using
      cov.covariantDerivative_smul_section_apply (mdifferentiableAt_const (c := c)) ha v
  obtain ⟨X, hX, hXx⟩ := exists_contMDiff_section_eq 𝓘(ℝ, E) E ∞ u
  let Y : Π y : M, TangentSpace 𝓘(ℝ, E) y := fun y ↦ J y (X y)
  have hY : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (T% Y) := J.contMDiff_apply (b := _root_.id) hX
  have hYx : Y x = J x u := by simp [Y, hXx]
  have hXmd := hX.mdifferentiable (by simp) x; have hYmd := hY.mdifferentiable (by simp) x
  have hH1 := TauCeti.Manifold.hessian_apply_eq_mvfderiv_sub (I := 𝓘(ℝ, E)) x
    (hf.of_le (by simp)).contMDiffAt X X hXmd
  have hH2 := TauCeti.Manifold.hessian_apply_eq_mvfderiv_sub (I := 𝓘(ℝ, E)) x
    (hf.of_le (by simp)).contMDiffAt Y Y hYmd
  rw [hXx] at hH1; rw [hYx] at hH2
  have hLC_J (v : TangentSpace 𝓘(ℝ, E) x) :
      (leviCivitaConnection 𝓘(ℝ, E) M) Y x v = J x ((leviCivitaConnection 𝓘(ℝ, E) M) X x v) := by
    have h0 := hK.leviCivita_hom_eq_zero x v (X x)
    rw [CovariantDerivative.hom_apply _ _ (J.toEndomorphism.contMDiff.mdifferentiableAt (by simp))
      hXmd v] at h0; exact sub_eq_zero.mp h0
  have htor : (leviCivitaConnection 𝓘(ℝ, E) M) Y x (X x) -
      (leviCivitaConnection 𝓘(ℝ, E) M) X x (Y x) = mlieBracket 𝓘(ℝ, E) X Y x := by
    have ht := CovariantDerivative.torsion_apply (leviCivitaConnection 𝓘(ℝ, E) M) hXmd hYmd
    rw [CovariantDerivative.torsion_leviCivitaConnection_eq_zero 𝓘(ℝ, E)] at ht
    exact sub_eq_zero.mp ht.symm
  have hdiv_lc : (leviCivitaConnection 𝓘(ℝ, E) M) X x u +
      (leviCivitaConnection 𝓘(ℝ, E) M) Y x (J x u) = -J x (mlieBracket 𝓘(ℝ, E) X Y x) := by
    have hJt := congrArg (J.toEndomorphism x) htor
    rw [map_sub] at hJt
    change J x ((leviCivitaConnection 𝓘(ℝ, E) M) Y x (X x)) -
      J x ((leviCivitaConnection 𝓘(ℝ, E) M) X x (Y x)) = J x (mlieBracket 𝓘(ℝ, E) X Y x) at hJt
    rw [hLC_J, J.apply_apply, ← hLC_J, hXx, hYx] at hJt; rw [← hJt]; abel
  let sX : Π y : M, V y := fun y ↦ cov s y (X y); let sY : Π y : M, V y := fun y ↦ cov s y (Y y)
  have hsX := cov.contMDiff_apply hX hs; have hsY := cov.contMDiff_apply hY hs
  have hsY_eq : sY = (ε : ℝ) • (Complex.I • sX) := funext fun y ↦ by
    change cov s y (J y (X y)) = ε • (Complex.I • cov s y (X y)); rw [hJcov, mul_smul, hcoe]
  have hsX_eq : sX = (-ε : ℝ) • (Complex.I • sY) := funext fun y ↦ by
    rw [hsY_eq]; change sX y = (-ε) • (Complex.I • (ε • (Complex.I • sX y)))
    rw [smul_comm Complex.I ε, smul_smul, smul_smul, Complex.I_mul_I, neg_one_smul, smul_neg,
      ← neg_smul, neg_mul, neg_neg, show ε * ε = 1 by nlinarith, one_smul]
  have hcov_sX : cov sX x u = (-ε) • (Complex.I • cov sY x u) := by
    rw [hsX_eq, hcov_rsmul (-ε) (Complex.I • sY)
      ((hsY.mdifferentiable (by simp) x).const_smul_section Complex.I) u,
      hC.isComplexConnection.complex_I_smul (hsY.mdifferentiable (by simp) x)]; rfl
  have hcov_sY : cov sY x (J x u) = ε • (Complex.I • cov sX x (J x u)) := by
    rw [hsY_eq, hcov_rsmul ε (Complex.I • sX)
      ((hsX.mdifferentiable (by simp) x).const_smul_section Complex.I) (J x u),
      hC.isComplexConnection.complex_I_smul (hsX.mdifferentiable (by simp) x)]; rfl
  have hcurv := cov.curvatureTensor_apply x hX hY hs
  rw [hXx, hYx, curvatureOperator_apply] at hcurv
  have hsum_cov : cov sX x u + cov sY x (J x u) -
      cov s x ((leviCivitaConnection 𝓘(ℝ, E) M) X x u +
        (leviCivitaConnection 𝓘(ℝ, E) M) Y x (J x u)) =
      (-ε) • (Complex.I • cov.curvatureTensor x u (J x u) (s x)) := by
    rw [hcov_sX, hcov_sY, hcurv, hdiv_lc, map_neg, hJcov x, hXx, hYx]
    simp only [sX, sY, mul_smul, hcoe, smul_sub, neg_smul]; abel
  have hcomb : TauCeti.Manifold.hessian 𝓘(ℝ, E) f x u u +
        TauCeti.Manifold.hessian 𝓘(ℝ, E) f x (J x u) (J x u) =
      2 * (h.inner x (cov s x u) (cov s x u) + h.inner x (cov s x (J x u)) (cov s x (J x u))) -
        2 * ε * h.inner x (Complex.I • cov.curvatureTensor x u (J x u) (s x)) (s x) := by
    rw [hH1, hH2, hdZ X hX u hXx, hdZ Y hY (J x u) hYx, hdf x, hdf x]
    let φ : V x →ₗ[ℝ] ℝ := (h.inner x).flip (s x)
    have hlin : h.inner x (cov sX x u) (s x) + h.inner x (cov sY x (J x u)) (s x) -
        h.inner x (cov s x ((leviCivitaConnection 𝓘(ℝ, E) M) X x u)) (s x) -
        h.inner x (cov s x ((leviCivitaConnection 𝓘(ℝ, E) M) Y x (J x u))) (s x) =
        (-ε) * h.inner x (Complex.I • cov.curvatureTensor x u (J x u) (s x)) (s x) := by
      simpa [φ, map_add, map_sub, map_smul, smul_eq_mul, sub_sub] using congrArg φ hsum_cov
    linarith
  have hnn (v : TangentSpace 𝓘(ℝ, E) x) : 0 ≤ h.inner x (cov s x v) (cov s x v) := by
    rw [← Bundle.ContMDiffRiemannianMetric.inner_eq]; exact real_inner_self_nonneg
  rw [hcomb]; linarith [hnn u, hnn (J x u)]

private theorem kahler_signed_bochner_ineq (hσ : σ.IsKahler E)
    {h : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V}
    {hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w}
    {cov : CovariantDerivative 𝓘(ℝ, E) F V} [ContMDiffCovariantDerivative cov ∞]
    (hC : IsBundleChernConnection E F V h hI cov) {γ : ℝ}
    (hHE : ∀ x : M, kahlerCurvatureEnd hσ cov x = (γ : ℂ) • LinearMap.id)
    {ε : ℝ} (hε : ε ^ 2 = 1) {s : Π y : M, V y}
    (hs : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) ∞ (T% s))
    (hJcov : ∀ y (v : TangentSpace 𝓘(ℝ, E) y),
      cov s y (SmoothAlmostComplexStructure.ofComplexManifold E M y v) =
        ((ε : ℂ) * Complex.I) • cov s y v) (x : M) :
    let _ := kahlerTangentRiemannian hσ;
    let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
      Bundle.instIsContMDiffRiemannianBundle hσ.toContMDiffRiemannianMetric;
    have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E;
    have : IsManifold 𝓘(ℝ, E) 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp);
    (-2 * ε * γ * h.inner x (s x) (s x)) ≤
      TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E) (fun y ↦ h.inner y (s y) (s y)) x := by
  let _ := kahlerTangentRiemannian hσ
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    Bundle.instIsContMDiffRiemannianBundle hσ.toContMDiffRiemannianMetric
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  have : FiniteDimensional ℝ F := FiniteDimensional.trans ℝ ℂ F
  have : IsManifold 𝓘(ℝ, E) 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  let _ : InnerProductSpace ℂ (TangentSpace 𝓘(ℝ, E) x) := kahlerTangentInnerProductSpace hσ x
  let _ : FiniteDimensional ℂ (TangentSpace 𝓘(ℝ, E) x) := kahlerTangent_finiteDimensional hσ x
  dsimp only
  let b := stdOrthonormalBasis ℂ (TangentSpace 𝓘(ℝ, E) x)
  let J := SmoothAlmostComplexStructure.ofComplexManifold E M
  have hcontr : (∑ α, h.inner x (Complex.I • cov.curvatureTensor x (b α) (J x (b α)) (s x))
      (s x)) = γ * h.inner x (s x) (s x) := by
    let _ : RiemannianBundle V := ⟨h.toRiemannianMetric⟩
    have hke := LinearMap.congr_fun (hHE x) (s x)
    rw [kahlerCurvatureEnd_def, LinearMap.kahlerContraction_apply, LinearMap.smul_apply,
      LinearMap.id_apply] at hke
    have hke' : (∑ α, Complex.I • cov.curvatureTensor x (b α) (J x (b α)) (s x)) = γ • s x := by
      rw [show γ • s x = (γ : ℂ) • s x by rw [← Complex.coe_algebraMap, algebraMap_smul], ← hke]
      exact Finset.sum_congr rfl fun α _ ↦ by
        rw [curvatureComplexOp_apply_of_isComplexConnection hC.isComplexConnection]; rfl
    let φ : V x →ₗ[ℝ] ℝ := (h.inner x).flip (s x)
    simpa [φ, map_sum, map_smul, smul_eq_mul] using congrArg φ hke'
  rw [kahler_laplaceBeltrami_eq_sum_pairs hσ _ x, mul_assoc (-2 * ε), ← hcontr, Finset.mul_sum]
  exact Finset.sum_le_sum fun α _ ↦ kahler_signed_bochner_pair hσ hC hε hs hJcov x (b α)

omit [FiniteDimensional ℂ E] [T2Space M] [FiniteDimensional ℂ F]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)] in
private theorem holomorphic_jcov_of_chern
    {h : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V}
    {hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w}
    {cov : CovariantDerivative 𝓘(ℝ, E) F V} (hC : IsBundleChernConnection E F V h hI cov)
    {s : Π y : M, V y} (hs : ContMDiff 𝓘(ℂ, E) (𝓘(ℂ, E).prod 𝓘(ℂ, F)) ∞ (T% s)) :
    ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) ∞ (T% s) ∧
      ∀ y (v : TangentSpace 𝓘(ℝ, E) y),
        cov s y (SmoothAlmostComplexStructure.ofComplexManifold E M y v) =
          ((1 : ℂ) * Complex.I) • cov s y v := by
  have hsℝ : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) ∞ (T% s) := fun y ↦ by
    simpa using (hs y).restrictScalars ℝ
  refine ⟨hsℝ, fun y v ↦ ?_⟩
  have h0 := hC.zeroOnePart_eq_holomorphicDbar (hsℝ.mdifferentiable (by simp) y)
  rw [holomorphicDbar_eq_zero_of_contMDiff E F V hs y] at h0
  simpa using (SmoothAlmostComplexStructure.isOneZeroForm_iff.mp
    ((SmoothAlmostComplexStructure.ofComplexManifold E M).isOneZeroForm_iff_zeroOnePart_eq_zero.mpr
      h0)) v

private theorem section_eq_zero_of_bochner_neg [CompactSpace M] {hσ : σ.IsKahler E}
    {h : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V}
    {hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w}
    {cov : CovariantDerivative 𝓘(ℝ, E) F V} [ContMDiffCovariantDerivative cov ∞]
    (hC : IsBundleChernConnection E F V h hI cov) {γ ε : ℝ} (hε : ε ^ 2 = 1) (hεγ : ε * γ < 0)
    (hHE : ∀ x : M, kahlerCurvatureEnd hσ cov x = (γ : ℂ) • LinearMap.id)
    {s : Π y : M, V y} (hs : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) ∞ (T% s))
    (hJcov : ∀ y (v : TangentSpace 𝓘(ℝ, E) y),
      cov s y (SmoothAlmostComplexStructure.ofComplexManifold E M y v) =
        ((ε : ℂ) * Complex.I) • cov s y v) (x : M) : s x = 0 := by
  let _ := kahlerTangentRiemannian hσ
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    Bundle.instIsContMDiffRiemannianBundle hσ.toContMDiffRiemannianMetric
  let _ : RiemannianBundle V := ⟨h.toRiemannianMetric⟩
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  have : IsManifold 𝓘(ℝ, E) 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  let f : M → ℝ := fun y ↦ h.inner y (s y) (s y)
  have hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f := contMDiff_inner_self_of_section hs
  obtain ⟨x₀, -, hx₀⟩ := isCompact_univ.exists_isMaxOn ⟨x, mem_univ x⟩ hf.continuous.continuousOn
  have hle0 := (kahler_signed_bochner_ineq hσ hC hHE hε hs hJcov x₀).trans
    (TauCeti.Manifold.laplaceBeltrami_nonpos_of_isLocalMax (hf.of_le (by simp)).contMDiffAt
      (hx₀.isLocalMax Filter.univ_mem))
  have hnn (y : M) : 0 ≤ f y := by
    change 0 ≤ h.inner y (s y) (s y)
    rw [← Bundle.ContMDiffRiemannianMetric.inner_eq]; exact real_inner_self_nonneg
  have hf0 : f x₀ = 0 := by nlinarith [hnn x₀]
  have hfx : h.inner x (s x) (s x) = 0 := le_antisymm ((hx₀ (mem_univ x)).trans hf0.le) (hnn x)
  rwa [← Bundle.ContMDiffRiemannianMetric.inner_eq, inner_self_eq_zero] at hfx

/-- **standard Lean axioms Kobayashi vanishing (`γ < 0`)**: on a compact Kähler manifold `(M,
σ)`, a
Hermitian–Einstein holomorphic vector bundle with negative factor `γ < 0` admits no nonzero
global holomorphic sections. -/
theorem holomorphic_section_eq_zero_of_isHermitianEinstein_neg [CompactSpace M]
    {hσ : σ.IsKahler E} {h : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V}
    {hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w}
    {cov : CovariantDerivative 𝓘(ℝ, E) F V} [ContMDiffCovariantDerivative cov ∞]
    (hC : IsBundleChernConnection E F V h hI cov) {γ : ℝ} (hγ : γ < 0)
    (hHE : ∀ x : M, kahlerCurvatureEnd hσ cov x = (γ : ℂ) • LinearMap.id)
    {s : Π y : M, V y} (hs : ContMDiff 𝓘(ℂ, E) (𝓘(ℂ, E).prod 𝓘(ℂ, F)) ∞ (T% s)) (x : M) :
    s x = 0 := by
  obtain ⟨hsℝ, hJcov⟩ := holomorphic_jcov_of_chern hC hs
  exact section_eq_zero_of_bochner_neg hC (ε := 1) (by norm_num) (by linarith) hHE hsℝ hJcov x

/-- **standard Lean axioms Bochner constancy (`γ = 0`)**: on a compact connected Kähler
manifold `(M, σ)`,
every global holomorphic section of a Hermitian–Einstein bundle with factor `γ = 0` has constant
pointwise norm. -/
theorem norm_sq_holomorphic_section_const_of_isHermitianEinstein_zero [CompactSpace M]
    [PreconnectedSpace M] {hσ : σ.IsKahler E} {h : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V}
    {hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w}
    {cov : CovariantDerivative 𝓘(ℝ, E) F V} [ContMDiffCovariantDerivative cov ∞]
    (hC : IsBundleChernConnection E F V h hI cov)
    (hHE : ∀ x : M, kahlerCurvatureEnd hσ cov x = ((0 : ℝ) : ℂ) • LinearMap.id)
    {s : Π y : M, V y} (hs : ContMDiff 𝓘(ℂ, E) (𝓘(ℂ, E).prod 𝓘(ℂ, F)) ∞ (T% s)) (x y : M) :
    h.inner x (s x) (s x) = h.inner y (s y) (s y) := by
  let _ : RiemannianBundle (fun z : M ↦ TangentSpace 𝓘(ℝ, E) z) :=
    ⟨hσ.toContMDiffRiemannianMetric.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun z : M ↦ TangentSpace 𝓘(ℝ, E) z) :=
    Bundle.instIsContMDiffRiemannianBundle hσ.toContMDiffRiemannianMetric
  have : IsContinuousRiemannianBundle E (fun z : M ↦ TangentSpace 𝓘(ℝ, E) z) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, E)) (n := ∞)
  let _ : MeasurableSpace M := borel M; have : BorelSpace M := ⟨rfl⟩
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  have : IsManifold 𝓘(ℝ, E) 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  obtain ⟨hsℝ, hJcov⟩ := holomorphic_jcov_of_chern hC hs
  let f : M → ℝ := fun z ↦ h.inner z (s z) (s z)
  have hf := (contMDiff_inner_self_of_section (h := h) hsℝ).of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)
  have hnn (z : M) : 0 ≤ TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E) f z := by
    simpa using kahler_signed_bochner_ineq hσ hC hHE (ε := 1) (by norm_num) hsℝ hJcov z
  have hcont : Continuous (TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E) f) :=
    (TauCeti.Manifold.contMDiff_laplaceBeltrami (n := 0) (m := ∞) (k := ∞) (by simp) (by simp)
      hf).continuous
  have hae := (integral_eq_zero_iff_of_nonneg hnn
    (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mp
    (TauCeti.Manifold.integral_laplaceBeltrami_eq_zero hf (HasCompactSupport.of_compactSpace _))
  exact TauCeti.Manifold.apply_eq_of_laplaceBeltrami_eq_zero hf
    (congrFun ((hcont.ae_eq_iff_eq _ continuous_zero).mp hae)) x y

/-- **Under standard Lean axioms, dual Kobayashi vanishing (`γ > 0`)**: on a compact Kähler
manifold `(M, σ)`, a
Hermitian–Einstein holomorphic vector bundle with positive factor `γ > 0` admits no nonzero
smooth anti-holomorphic section (`∇_{J v} ξ = -i • ∇_v ξ`). -/
theorem antiholomorphic_section_eq_zero_of_isHermitianEinstein_pos [CompactSpace M]
    {hσ : σ.IsKahler E} {h : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V}
    {hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w}
    {cov : CovariantDerivative 𝓘(ℝ, E) F V} [ContMDiffCovariantDerivative cov ∞]
    (hC : IsBundleChernConnection E F V h hI cov) {γ : ℝ} (hγ : 0 < γ)
    (hHE : ∀ x : M, kahlerCurvatureEnd hσ cov x = (γ : ℂ) • LinearMap.id)
    {ξ : Π y : M, V y} (hξ : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) ∞ (T% ξ))
    (hanti : ∀ y (v : TangentSpace 𝓘(ℝ, E) y),
      cov ξ y (SmoothAlmostComplexStructure.ofComplexManifold E M y v) =
        (-Complex.I) • cov ξ y v) (x : M) : ξ x = 0 :=
  section_eq_zero_of_bochner_neg hC (ε := -1) (by norm_num) (by linarith) hHE hξ
    (fun y v ↦ by simpa using hanti y v) x

end KahlerBochner

end TauCeti
end
