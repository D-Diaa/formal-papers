/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.EllipticRegularity
public import PaperLib.Geometry.Riemannian.StokesGreenPohozaev
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Topology.MetricSpace.Holder
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Pairing
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian

import PaperLib.Geometry.IndexTheory.OddResolventIndex
import Mathlib.Geometry.Manifold.PartitionOfUnity
import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule
import TauCeti.Geometry.Manifold.Riemannian.MetricBridge
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.GramSchmidt
import TauCeti.MeasureTheory.Integral.ContinuousMap

/-!
# Manifold Bundle Sobolev/Hölder Sections, Connection/Magnetic Operators & Elliptic Fredholm Theory

Foundational global analysis of smooth vector bundles over compact Riemannian manifolds (both with
and without boundary) under standard Lean axioms, building on `Mathlib` and `TauCeti`:

## Main definitions

* `PaperLib.Analysis.Microlocal.sectionLpENorm` and
  `PaperLib.Analysis.Microlocal.covariantW1pENorm`: intrinsic `L^p` and covariant `W^{1,p}`
  extended seminorms of bundle sections with respect to `riemannianVolume`.
* `PaperLib.Analysis.Microlocal.PreCovariantSectionL2`,
  `PaperLib.Analysis.Microlocal.CovariantSectionL2`,
  `PaperLib.Analysis.Microlocal.PreCovariantH1`,
  `PaperLib.Analysis.Microlocal.CovariantSobolevH1`: pre-completion spaces and Hilbert completions
  `L^2(M, V)` and `H^1_∇(M, V)` reusing `CovariantDerivative.innerCovariantDerivative`, with
  value contraction `PaperLib.Analysis.Microlocal.covariantH1ToL2` and Dirichlet form
  `PaperLib.Analysis.Microlocal.covariantDirichletForm`.
* `PaperLib.Analysis.Microlocal.IsRiemannianHolderMap` and
  `PaperLib.Analysis.Microlocal.IsBundleHolderSection`: intrinsic geodesic-distance Hölder maps
  into extended metric spaces and local trivialization `C^{0,\alpha}(M, V)` bundle sections.
* `PaperLib.Analysis.Microlocal.connectionSchrodinger`: connection (Bochner) Schrödinger operator
  `(∇^*∇ + q)σ`.
* `PaperLib.Analysis.Microlocal.magneticGradRe`,
  `PaperLib.Analysis.Microlocal.magneticGradIm`,
  `PaperLib.Analysis.Microlocal.magneticEnergyDensity`,
  `PaperLib.Analysis.Microlocal.magneticEnergy`: real/imaginary magnetic covariant gradients,
  pointwise magnetic Schrödinger energy density, and integrated energy functional.

## Main results

* `PaperLib.Analysis.Microlocal.covariantW1pENorm_const_smul`,
  `PaperLib.Analysis.Microlocal.inner_ofSmoothSectionL2`,
  `PaperLib.Analysis.Microlocal.inner_ofSmoothCovariantH1`,
  `PaperLib.Analysis.Microlocal.norm_covariantH1ToL2_le`, and
  `PaperLib.Analysis.Microlocal.covariantDirichletForm_properties`: scalar homogeneity, smooth
  density, contraction bound, and Dirichlet energy splitting on `H^1(M, V)`.
* `PaperLib.Analysis.Microlocal.isRiemannianHolderMap_iff_holderWith`,
  `PaperLib.Analysis.Microlocal.IsRiemannianHolderMap.le_of_exponent_le`,
  `PaperLib.Analysis.Microlocal.IsBundleHolderSection.add`, and
  `PaperLib.Analysis.Microlocal.IsBundleHolderSection.const_smul`: equivalence with `HolderWith` on
  `IsRiemannianManifold`, exponent monotonicity on bounded sets, and vector-space closure.
* `PaperLib.Analysis.Microlocal.bundleSobolev_rellich_and_density`,
  `PaperLib.Analysis.Microlocal.elliptic_formalAdjoint_and_laplacianPos`,
  `PaperLib.Analysis.Microlocal.elliptic_apriori_and_unique_smooth_regularity`, and
  `PaperLib.Analysis.Microlocal.elliptic_fredholm_index_and_solvability`: bundle Rellich–Kondrachov
  compactness, formal-adjoint ellipticity, global elliptic Sobolev a priori estimates and unique
  `C^\infty` regularity bootstrap, Fredholmness, odd-dimensional index vanishing, and orthogonal
  solvability `g ∈ im D_ℂ ↔ g ⊥ ker D^*_ℂ`.
* `PaperLib.Analysis.Microlocal.connectionSchrodinger_leibniz`,
  `PaperLib.Analysis.Microlocal.magneticEnergyDensity_gauge_invariant`,
  `PaperLib.Analysis.Microlocal.magneticEnergy_gauge_invariant`, and
  `PaperLib.Analysis.Microlocal.diamagnetic_pointwise_sq_le`: Bochner Schrödinger scalar Leibniz
  identity, exact `U(1)` gauge invariance, and Kato's pointwise diamagnetic inequality.
* `PaperLib.Analysis.Microlocal.circle_and_flatClosedBall_elliptic_checks`: concrete `S^1` and
  flat closed `(n + 1)`-ball checks.

## References

* [J. Lee, *Introduction to Smooth Manifolds*][lee_2012_smooth_manifolds] (2012), 2nd ed. 2013,
  Springer New York, Ch. 1–13, DOI 10.1007/978-1-4419-9982-5.
* [M. E. Taylor, *Partial Differential Equations I. Basic Theory*][taylor_2011_pde_1] (2011), 2nd
  ed., Applied Mathematical Sciences 115, Springer, New York, Ch. 4–5, ISBN 978-1-4419-7054-1,
  MR2744150, DOI 10.1007/978-1-4419-7055-8.
* H. B. Lawson, Jr. and M.-L. Michelsohn, *Spin Geometry*, Princeton University Press, 1989,
  Ch. III, §§1–5.
* E. Hebey, *Nonlinear Analysis on Manifolds: Sobolev Spaces and Inequalities*, Courant Institute of
  Mathematical Sciences / American Mathematical Society, 1999, Ch. 2–3.
* H. L. Cycon, R. G. Froese, W. Kirsch, and B. Simon, *Schrödinger Operators with Application to
  Quantum Mechanics and Global Geometry*, Springer-Verlag, Berlin, 1987, Ch. 1 and Ch. 6.

## Tags

Sobolev spaces, vector bundles, covariant derivative, Hölder continuity, elliptic operator,
Rellich compactness, Fredholm alternative, magnetic Schrödinger operator, diamagnetic inequality
-/

public section

noncomputable section

namespace PaperLib.Analysis.Microlocal

open Bundle FiberBundle Filter Function Manifold MeasureTheory Metric Module Set
  TauCeti TauCeti.Manifold Topology
open scoped Bundle ContDiff ENNReal InnerProductSpace Manifold NNReal RealInnerProductSpace Topology

/-! ### 1. Covariant `L^p`, `W^{1,p}`, and Hilbert `H^1(M, V)` bundle section spaces -/

section CovariantBundleSobolev

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [RiemannianBundle V]

/-- Intrinsic `L^p` (`p : ℝ≥0∞`) extended seminorm of a section `s : (x : M) → V x` on a Riemannian
manifold `(M, g)` (with or without boundary) with respect to `riemannianVolume I M`. -/
def sectionLpENorm (p : ℝ≥0∞) (s : (x : M) → V x) : ℝ≥0∞ :=
  eLpNorm (fun x ↦ ‖s x‖) p (riemannianVolume I M)

/-- Definitional unfolding of `sectionLpENorm`. -/
theorem sectionLpENorm_def (p : ℝ≥0∞) (s : (x : M) → V x) :
    sectionLpENorm I p s = eLpNorm (fun x ↦ ‖s x‖) p (riemannianVolume I M) := by rfl

/-- The `L^p` section seminorm of the zero section vanishes. -/
@[simp, grind =]
theorem sectionLpENorm_zero (p : ℝ≥0∞) :
    sectionLpENorm I p (0 : (x : M) → V x) = 0 := by
  simp [sectionLpENorm]

/-- Negating a section preserves `sectionLpENorm`. -/
@[simp, grind =]
theorem sectionLpENorm_neg (p : ℝ≥0∞) (s : (x : M) → V x) :
    sectionLpENorm I p (-s) = sectionLpENorm I p s := by
  simp [sectionLpENorm]

/-- Scalar homogeneity of `sectionLpENorm`. -/
theorem sectionLpENorm_smul (p : ℝ≥0∞) (c : ℝ) (s : (x : M) → V x) :
    sectionLpENorm I p (c • s) = ‖c‖ₑ * sectionLpENorm I p s := by
  rw [sectionLpENorm_def, sectionLpENorm_def]
  have habs : (fun x ↦ ‖(c • s) x‖) = |c| • (fun x ↦ ‖s x‖) := by
    ext x; simp [Pi.smul_apply, norm_smul]
  rw [habs, eLpNorm_const_smul, Real.eNorm_abs]

variable {I}

/-- Intrinsic covariant `W^{1,p}` (`p : ℝ≥0∞`) extended seminorm of a section `s : (x : M) → V x`
with respect to a bundle connection `cov : CovariantDerivative I F V` on `(M, g)` (with or without
boundary). -/
def covariantW1pENorm (cov : CovariantDerivative I F V) (p : ℝ≥0∞)
    (s : (x : M) → V x) : ℝ≥0∞ :=
  sectionLpENorm I p s + eLpNorm (fun x ↦ ‖cov s x‖) p (riemannianVolume I M)

/-- Definitional unfolding of `covariantW1pENorm`. -/
theorem covariantW1pENorm_def (cov : CovariantDerivative I F V) (p : ℝ≥0∞)
    (s : (x : M) → V x) :
    covariantW1pENorm cov p s =
      sectionLpENorm I p s + eLpNorm (fun x ↦ ‖cov s x‖) p (riemannianVolume I M) := by rfl

/-- `covariantW1pENorm` dominates `sectionLpENorm`. -/
theorem sectionLpENorm_le_covariantW1pENorm (cov : CovariantDerivative I F V) (p : ℝ≥0∞)
    (s : (x : M) → V x) :
    sectionLpENorm I p s ≤ covariantW1pENorm cov p s :=
  le_self_add

/-- `covariantW1pENorm` vanishes on the zero section. -/
@[simp]
theorem covariantW1pENorm_zero [VectorBundle ℝ F V] (cov : CovariantDerivative I F V)
    (p : ℝ≥0∞) :
    covariantW1pENorm cov p (0 : (x : M) → V x) = 0 := by
  have h0 : (fun x ↦ ‖cov (0 : (y : M) → V y) x‖) = 0 := by
    ext x
    rw [cov.isCovariantDerivativeOnUniv.zero (mem_univ x), norm_zero]
    rfl
  rw [covariantW1pENorm_def, sectionLpENorm_zero, zero_add, h0, eLpNorm_zero]

/-- Scalar homogeneity of `covariantW1pENorm` on differentiable sections. -/
theorem covariantW1pENorm_const_smul (cov : CovariantDerivative I F V)
    (p : ℝ≥0∞) (c : ℝ) {s : (x : M) → V x} (hs : MDiff (T% s)) :
    covariantW1pENorm cov p (c • s) = ‖c‖ₑ * covariantW1pENorm cov p s := by
  have hcov : (fun x ↦ ‖cov (c • s) x‖) = |c| • (fun x ↦ ‖cov s x‖) := by
    ext x
    have hcx : cov (c • s) x = c • cov s x := by
      ext v
      have h1 := cov.covariantDerivative_smul_section_apply
        (f := fun _ : M ↦ c) mdifferentiableAt_const (hs x) v
      have hfun : (fun _ : M ↦ c) • s = c • s := rfl
      simpa [hfun, mvfderiv_const] using h1
    rw [hcx, norm_smul, Real.norm_eq_abs, Pi.smul_apply, smul_eq_mul]
  rw [covariantW1pENorm_def, covariantW1pENorm_def, sectionLpENorm_smul, hcov,
    eLpNorm_const_smul, Real.eNorm_abs, mul_add]

end CovariantBundleSobolev

section CovariantHilbertSpaces

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  [RiemannianBundle V] [IsContinuousRiemannianBundle F V]

omit [MeasurableSpace M] [BorelSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
private theorem continuous_innerCovariantDerivative_sections [IsManifold I ∞ M]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (cov : CovariantDerivative I F V) [cov.ContMDiffCovariantDerivative ∞]
    (s t : Cₛ^∞⟮I; F, V⟯) :
    Continuous fun x ↦ cov.innerCovariantDerivative s t x := by
  classical
  rw [continuous_iff_continuousAt]
  intro x₀
  -- Step 1: Build a smooth local orthonormal frame near `x₀` and cut it off smoothly to `w i`.
  obtain ⟨U, hU_open, hx₀U, u, hu_frame, hu_ortho⟩ :=
    TauCeti.exists_isLocalFrameOn_orthonormal (I := I) (F := E)
      (V := fun x : M ↦ TangentSpace I x) (n := ∞) x₀
  obtain ⟨χ, hχ0, hχ1, _⟩ :=
    exists_contMDiffMap_zero_one_nhds_of_isClosed I hU_open.isClosed_compl isClosed_singleton
      (Set.disjoint_compl_left_iff_subset.2 (Set.singleton_subset_iff.2 hx₀U)) (n := (⊤ : ℕ∞))
  let w : Fin (Module.finrank ℝ E) → (x : M) → TangentSpace I x :=
    fun i x ↦ χ x • u i x
  have hw_smooth : ∀ i, CMDiff ∞ (T% (w i)) := fun i y ↦ by
    by_cases hyU : y ∈ U
    · exact (χ.contMDiff.contMDiffAt).smul_section
        ((hu_frame.contMDiffOn i).contMDiffAt (hU_open.mem_nhds hyU))
    · have hzero : ∀ᶠ z in 𝓝 y, (fun z ↦ (⟨z, w i z⟩ : TangentBundle I M)) z =
          (fun z ↦ (⟨z, (0 : TangentSpace I z)⟩ : TangentBundle I M)) z := by
        filter_upwards [hχ0.filter_mono (nhds_le_nhdsSet hyU)] with z hχz
        simp [w, hχz]
      exact (contMDiffAt_zeroSection ℝ (TangentSpace I)).congr_of_eventuallyEq hzero
  -- Step 2: Establish continuity of the global frame pairing sum and match it near `x₀`.
  have hcont_sum : Continuous fun x ↦ ∑ i, ⟪cov s x (w i x), cov t x (w i x)⟫_ℝ := by
    refine Finset.induction_on Finset.univ continuous_const fun i S _ ih ↦ ?_
    simp_rw [Finset.sum_insert ‹i ∉ S›]
    have hs_i : CMDiff ∞ (T% (fun x ↦ cov s x (w i x))) :=
      cov.contMDiff_apply (hw_smooth i) (s.contMDiff.of_le (by simp))
    have ht_i : CMDiff ∞ (T% (fun x ↦ cov t x (w i x))) :=
      cov.contMDiff_apply (hw_smooth i) (t.contMDiff.of_le (by simp))
    exact (hs_i.continuous.inner_bundle ht_i.continuous).add ih
  refine hcont_sum.continuousAt.congr_of_eventuallyEq ?_
  have hχ_nhds : ∀ᶠ y in 𝓝 x₀, χ y = 1 :=
    hχ1.filter_mono (nhds_le_nhdsSet (Set.mem_singleton x₀))
  filter_upwards [Filter.inter_mem (hU_open.mem_nhds hx₀U) hχ_nhds] with y ⟨hyU, hχy⟩
  have hfin_eq : Module.finrank ℝ (TangentSpace I y) = Module.finrank ℝ E :=
    ((trivializationAt E (TangentSpace I) y).linearEquivAt ℝ y
      (mem_baseSet_trivializationAt E (TangentSpace I) y)).finrank_eq
  rcases Nat.eq_zero_or_pos (Module.finrank ℝ E) with hdim0 | hdim_pos
  · have he1 : IsEmpty (Fin (Module.finrank ℝ E)) := by rw [hdim0]; infer_instance
    have he2 : IsEmpty (Fin (Module.finrank ℝ (TangentSpace I y))) := by
      rw [hfin_eq, hdim0]; infer_instance
    rw [cov.innerCovariantDerivative_eq_sum s t y (stdOrthonormalBasis ℝ (TangentSpace I y)),
      @Finset.univ_eq_empty _ _ he1, @Finset.univ_eq_empty _ _ he2,
      Finset.sum_empty, Finset.sum_empty]
  · let _ : Nonempty (Fin (Module.finrank ℝ E)) := Fin.pos_iff_nonempty.1 hdim_pos
    have hχy' : χ y = 1 := hχy
    have hon : Orthonormal ℝ (fun i ↦ w i y) := by
      have hfun : (fun i ↦ w i y) = (fun i ↦ u i y) := by ext i; simp [w, hχy']
      rw [hfun]
      exact hu_ortho y hyU
    let b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I y) :=
      (basisOfOrthonormalOfCardEqFinrank hon (by
        rw [Fintype.card_fin, hfin_eq])).toOrthonormalBasis
        (by rwa [coe_basisOfOrthonormalOfCardEqFinrank])
    have hb_apply : ∀ i, b i = w i y := fun i ↦ by
      change b.toBasis i = w i y
      dsimp only [b]
      rw [OrthonormalBasis.coe_toBasis, Module.Basis.coe_toOrthonormalBasis,
        coe_basisOfOrthonormalOfCardEqFinrank]
    rw [cov.innerCovariantDerivative_eq_sum s t y b]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hb_apply]

variable (I F V) in
/-- Pre-completion copy of smooth vector bundle sections carrying the `L^2(M, V)` inner product. -/
def PreCovariantSectionL2 : Type _ := Cₛ^∞⟮I; F, V⟯

instance instAddCommGroupPreCovariantSectionL2 : AddCommGroup (PreCovariantSectionL2 I F V) :=
  inferInstanceAs (AddCommGroup Cₛ^∞⟮I; F, V⟯)

instance instModuleRealPreCovariantSectionL2 : Module ℝ (PreCovariantSectionL2 I F V) :=
  inferInstanceAs (Module ℝ Cₛ^∞⟮I; F, V⟯)

/-- Linear equivalence identifying `Cₛ^∞⟮I; F, V⟯` with `PreCovariantSectionL2 I F V`. -/
def toPreL2 : Cₛ^∞⟮I; F, V⟯ ≃ₗ[ℝ] PreCovariantSectionL2 I F V := LinearEquiv.refl ℝ _

omit [T2Space M] in
/-- Definitional unfolding of `toPreL2` inner evaluation (helper for `preSectionL2Core`). -/
private lemma integral_section_inner_add_left (s₁ s₂ t : Cₛ^∞⟮I; F, V⟯) :
    ∫ x, ⟪(s₁ + s₂) x, t x⟫_ℝ ∂riemannianVolume I M =
      ∫ x, ⟪s₁ x, t x⟫_ℝ ∂riemannianVolume I M +
        ∫ x, ⟪s₂ x, t x⟫_ℝ ∂riemannianVolume I M := by
  simp only [ContMDiffSection.coe_add, Pi.add_apply, inner_add_left]
  exact integral_add
    (s₁.contMDiff.continuous.inner_bundle t.contMDiff.continuous |>.integrable_of_compactSpace)
    (s₂.contMDiff.continuous.inner_bundle t.contMDiff.continuous |>.integrable_of_compactSpace)

/-- Pre-inner-product core on `PreCovariantSectionL2 I F V`. -/
@[instance_reducible]
def preSectionL2Core : PreInnerProductSpace.Core ℝ (PreCovariantSectionL2 I F V) where
  inner s t := ∫ x, ⟪(toPreL2.symm s) x, (toPreL2.symm t) x⟫_ℝ ∂riemannianVolume I M
  conj_inner_symm s t := by
    simp only [conj_trivial]
    exact integral_congr_ae (ae_of_all _ fun x ↦ real_inner_comm _ _)
  re_inner_nonneg s := by
    simp only [RCLike.re_to_real]
    exact integral_nonneg fun x ↦ real_inner_self_nonneg
  add_left s₁ s₂ t := by
    simp only [map_add]
    exact integral_section_inner_add_left (toPreL2.symm s₁) (toPreL2.symm s₂) (toPreL2.symm t)
  smul_left s t r := by
    simp only [map_smul, ContMDiffSection.coe_smul, Pi.smul_apply, real_inner_smul_left,
      conj_trivial, integral_const_mul]

instance instSeminormedAddCommGroupPreCovariantSectionL2 :
    SeminormedAddCommGroup (PreCovariantSectionL2 I F V) :=
  InnerProductSpace.Core.toSeminormedAddCommGroup (c := preSectionL2Core)

instance instInnerProductSpaceRealPreCovariantSectionL2 :
    InnerProductSpace ℝ (PreCovariantSectionL2 I F V) :=
  InnerProductSpace.ofCore preSectionL2Core

omit [T2Space M] in
/-- Pre-completion `L^2` inner product of smooth sections via `toPreL2`. -/
theorem inner_toPreL2 (s t : Cₛ^∞⟮I; F, V⟯) :
    ⟪toPreL2 s, toPreL2 t⟫_ℝ = ∫ x, ⟪s x, t x⟫_ℝ ∂riemannianVolume I M := by
  change preSectionL2Core.inner (toPreL2 s) (toPreL2 t) = _
  rfl

variable (I F V) in
/-- Intrinsic `L^2(M, V)` Hilbert completion of smooth bundle sections on a compact Riemannian
manifold `(M, g)` (with or without boundary). -/
abbrev CovariantSectionL2 : Type _ := UniformSpace.Completion (PreCovariantSectionL2 I F V)

/-- Canonical linear embedding of smooth sections `Cₛ^∞⟮I; F, V⟯` into
`CovariantSectionL2 I F V`. -/
def ofSmoothSectionL2 : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] CovariantSectionL2 I F V :=
  UniformSpace.Completion.toComplL.toLinearMap ∘ₗ (toPreL2 (I := I) (F := F) (V := V)).toLinearMap

omit [T2Space M] in
/-- Unfolding of `ofSmoothSectionL2` as the completion coercion of `toPreL2`. -/
theorem ofSmoothSectionL2_eq_coe (s : Cₛ^∞⟮I; F, V⟯) :
    ofSmoothSectionL2 s = (toPreL2 s : CovariantSectionL2 I F V) := by rfl

omit [T2Space M] in
/-- `L^2` inner product of two smooth sections in `CovariantSectionL2`. -/
@[simp, grind =]
theorem inner_ofSmoothSectionL2 (s t : Cₛ^∞⟮I; F, V⟯) :
    ⟪ofSmoothSectionL2 s, ofSmoothSectionL2 t⟫_ℝ =
      ∫ x, ⟪s x, t x⟫_ℝ ∂riemannianVolume I M := by
  rw [ofSmoothSectionL2_eq_coe, ofSmoothSectionL2_eq_coe, UniformSpace.Completion.inner_coe]
  exact inner_toPreL2 s t

omit [T2Space M] in
/-- Smooth sections are dense in `CovariantSectionL2`. -/
theorem denseRange_ofSmoothSectionL2 :
    DenseRange (ofSmoothSectionL2 (I := I) (F := F) (V := V)) :=
  UniformSpace.Completion.denseRange_coe.comp toPreL2.surjective.denseRange
    (UniformSpace.Completion.continuous_coe _)

omit [T2Space M] in
/-- Density induction principle for closed predicates on `CovariantSectionL2 I F V`. -/
theorem CovariantSectionL2.induction_on {p : CovariantSectionL2 I F V → Prop}
    (w : CovariantSectionL2 I F V) (hp : IsClosed {u | p u})
    (hs : ∀ s : Cₛ^∞⟮I; F, V⟯, p (ofSmoothSectionL2 s)) : p w :=
  (denseRange_ofSmoothSectionL2 (I := I) (F := F) (V := V)).induction_on w hp hs

section ConnectionH1

/-- Pre-completion copy of smooth vector bundle sections carrying the covariant `H^1` inner
product `∫ ⟪s, t⟫ dV + ∫ ⟪∇s, ∇t⟫ dV`. -/
def PreCovariantH1 (_cov : CovariantDerivative I F V) : Type _ := Cₛ^∞⟮I; F, V⟯

variable [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  (cov : CovariantDerivative I F V) [cov.ContMDiffCovariantDerivative ∞]

instance instAddCommGroupPreCovariantH1 : AddCommGroup (PreCovariantH1 cov) :=
  inferInstanceAs (AddCommGroup Cₛ^∞⟮I; F, V⟯)

instance instModuleRealPreCovariantH1 : Module ℝ (PreCovariantH1 cov) :=
  inferInstanceAs (Module ℝ Cₛ^∞⟮I; F, V⟯)

/-- Linear equivalence identifying `Cₛ^∞⟮I; F, V⟯` with `PreCovariantH1 cov`. -/
def toPreH1 : Cₛ^∞⟮I; F, V⟯ ≃ₗ[ℝ] PreCovariantH1 cov := LinearEquiv.refl ℝ _

omit [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M] [IsManifold I 1 M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle F V] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [cov.ContMDiffCovariantDerivative ∞] in
private lemma innerCovariantDerivative_add_left (s₁ s₂ t : Cₛ^∞⟮I; F, V⟯) (x : M) :
    cov.innerCovariantDerivative (s₁ + s₂ : Cₛ^∞⟮I; F, V⟯) t x =
      cov.innerCovariantDerivative s₁ t x + cov.innerCovariantDerivative s₂ t x := by
  have hadd : cov (s₁ + s₂ : Cₛ^∞⟮I; F, V⟯) x = cov s₁ x + cov s₂ x :=
    cov.isCovariantDerivativeOnUniv.add
      (s₁.contMDiff.mdifferentiable (by simp) x)
      (s₂.contMDiff.mdifferentiable (by simp) x) (mem_univ x)
  rw [cov.innerCovariantDerivative_def, cov.innerCovariantDerivative_def,
    cov.innerCovariantDerivative_def, hadd, ContinuousLinearMap.hilbertSchmidtInner_add_left]

omit [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M] [IsManifold I 1 M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle F V] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [cov.ContMDiffCovariantDerivative ∞] in
private lemma innerCovariantDerivative_smul_left (r : ℝ) (s t : Cₛ^∞⟮I; F, V⟯) (x : M) :
    cov.innerCovariantDerivative (r • s : Cₛ^∞⟮I; F, V⟯) t x =
      r * cov.innerCovariantDerivative s t x := by
  have hsmul : cov (r • s : Cₛ^∞⟮I; F, V⟯) x = r • cov s x := by
    ext v
    have h1 := cov.covariantDerivative_smul_section_apply
      (f := fun _ : M ↦ r) mdifferentiableAt_const (s.contMDiff.mdifferentiable (by simp) x) v
    have hfun : (fun _ : M ↦ r) • (s : (y : M) → V y) = r • (s : (y : M) → V y) := rfl
    simpa [hfun, mvfderiv_const] using h1
  rw [cov.innerCovariantDerivative_def, cov.innerCovariantDerivative_def, hsmul,
    ContinuousLinearMap.hilbertSchmidtInner_smul_left]

/-- Pre-inner-product core on `PreCovariantH1 cov`. -/
@[instance_reducible]
def preCovariantH1Core : PreInnerProductSpace.Core ℝ (PreCovariantH1 cov) where
  inner s t :=
    ∫ x, ⟪(toPreH1 cov).symm s x, (toPreH1 cov).symm t x⟫_ℝ ∂riemannianVolume I M +
      ∫ x, cov.innerCovariantDerivative ((toPreH1 cov).symm s) ((toPreH1 cov).symm t) x
        ∂riemannianVolume I M
  conj_inner_symm s t := by
    simp only [conj_trivial]
    congr 1
    · exact integral_congr_ae (ae_of_all _ fun x ↦ real_inner_comm _ _)
    · exact integral_congr_ae (ae_of_all _ fun x ↦ cov.innerCovariantDerivative_comm _ _ x)
  re_inner_nonneg s := by
    simp only [RCLike.re_to_real]
    exact add_nonneg (integral_nonneg fun _ ↦ real_inner_self_nonneg)
      (integral_nonneg fun x ↦ cov.innerCovariantDerivative_self_nonneg _ x)
  add_left s₁ s₂ t := by
    simp only [map_add]
    have hH1 :
        ∫ x, cov.innerCovariantDerivative
            ((toPreH1 cov).symm s₁ + (toPreH1 cov).symm s₂ : Cₛ^∞⟮I; F, V⟯)
            ((toPreH1 cov).symm t) x ∂riemannianVolume I M =
          ∫ x, cov.innerCovariantDerivative ((toPreH1 cov).symm s₁) ((toPreH1 cov).symm t) x
              ∂riemannianVolume I M +
            ∫ x, cov.innerCovariantDerivative ((toPreH1 cov).symm s₂) ((toPreH1 cov).symm t) x
              ∂riemannianVolume I M := by
      simp_rw [innerCovariantDerivative_add_left cov]
      exact integral_add
        ((continuous_innerCovariantDerivative_sections cov _ _).integrable_of_compactSpace)
        ((continuous_innerCovariantDerivative_sections cov _ _).integrable_of_compactSpace)
    rw [integral_section_inner_add_left, hH1]
    ring
  smul_left s t r := by
    simp only [map_smul, conj_trivial]
    have hL2 :
        ∫ x, ⟪(r • (toPreH1 cov).symm s) x, (toPreH1 cov).symm t x⟫_ℝ ∂riemannianVolume I M =
          r * ∫ x, ⟪(toPreH1 cov).symm s x, (toPreH1 cov).symm t x⟫_ℝ ∂riemannianVolume I M := by
      simp only [ContMDiffSection.coe_smul, Pi.smul_apply, real_inner_smul_left, integral_const_mul]
    have hH1 :
        ∫ x, cov.innerCovariantDerivative
            (r • (toPreH1 cov).symm s : Cₛ^∞⟮I; F, V⟯) ((toPreH1 cov).symm t) x
            ∂riemannianVolume I M =
          r * ∫ x, cov.innerCovariantDerivative ((toPreH1 cov).symm s) ((toPreH1 cov).symm t) x
            ∂riemannianVolume I M := by
      simp_rw [innerCovariantDerivative_smul_left cov]
      exact integral_const_mul r _
    rw [hL2, hH1]
    ring

instance instSeminormedAddCommGroupPreCovariantH1 : SeminormedAddCommGroup (PreCovariantH1 cov) :=
  InnerProductSpace.Core.toSeminormedAddCommGroup (c := preCovariantH1Core cov)

instance instInnerProductSpaceRealPreCovariantH1 : InnerProductSpace ℝ (PreCovariantH1 cov) :=
  InnerProductSpace.ofCore (preCovariantH1Core cov)

/-- Pre-completion covariant `H^1` inner product of smooth sections via `toPreH1`. -/
theorem inner_toPreH1 (s t : Cₛ^∞⟮I; F, V⟯) :
    ⟪toPreH1 cov s, toPreH1 cov t⟫_ℝ =
      ∫ x, ⟪s x, t x⟫_ℝ ∂riemannianVolume I M +
        ∫ x, cov.innerCovariantDerivative s t x ∂riemannianVolume I M := by
  change (preCovariantH1Core cov).inner (toPreH1 cov s) (toPreH1 cov t) = _
  rfl

/-- Intrinsic Hilbert–Sobolev space `H^1(M, V)` of a smooth Riemannian vector bundle with
connection `cov` over a compact Riemannian manifold `(M, g)` (with or without boundary). -/
abbrev CovariantSobolevH1 : Type _ := UniformSpace.Completion (PreCovariantH1 cov)

/-- Canonical linear embedding of smooth bundle sections into `CovariantSobolevH1 cov`. -/
def ofSmoothCovariantH1 : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] CovariantSobolevH1 cov :=
  UniformSpace.Completion.toComplL.toLinearMap ∘ₗ (toPreH1 cov).toLinearMap

/-- Unfolding of `ofSmoothCovariantH1` as the completion coercion of `toPreH1`. -/
theorem ofSmoothCovariantH1_eq_coe (s : Cₛ^∞⟮I; F, V⟯) :
    ofSmoothCovariantH1 cov s = (toPreH1 cov s : CovariantSobolevH1 cov) := by rfl

/-- Covariant `H^1` inner product of two smooth bundle sections. -/
@[simp, grind =]
theorem inner_ofSmoothCovariantH1 (s t : Cₛ^∞⟮I; F, V⟯) :
    ⟪ofSmoothCovariantH1 cov s, ofSmoothCovariantH1 cov t⟫_ℝ =
      ∫ x, ⟪s x, t x⟫_ℝ ∂riemannianVolume I M +
        ∫ x, cov.innerCovariantDerivative s t x ∂riemannianVolume I M := by
  rw [ofSmoothCovariantH1_eq_coe, ofSmoothCovariantH1_eq_coe, UniformSpace.Completion.inner_coe]
  exact inner_toPreH1 cov s t

/-- Smooth sections are dense in `CovariantSobolevH1 cov`. -/
theorem denseRange_ofSmoothCovariantH1 : DenseRange (ofSmoothCovariantH1 cov) :=
  UniformSpace.Completion.denseRange_coe.comp (toPreH1 cov).surjective.denseRange
    (UniformSpace.Completion.continuous_coe _)

/-- Density induction principle for closed predicates on `CovariantSobolevH1 cov`. -/
theorem CovariantSobolevH1.induction_on {p : CovariantSobolevH1 cov → Prop}
    (w : CovariantSobolevH1 cov) (hp : IsClosed {u | p u})
    (hs : ∀ s : Cₛ^∞⟮I; F, V⟯, p (ofSmoothCovariantH1 cov s)) : p w :=
  (denseRange_ofSmoothCovariantH1 cov).induction_on w hp hs

private def preH1ToL2 : PreCovariantH1 cov →L[ℝ] CovariantSectionL2 I F V :=
  LinearMap.mkContinuous
    (ofSmoothSectionL2 (I := I) (F := F) (V := V) ∘ₗ (toPreH1 cov).symm.toLinearMap)
    1 fun u ↦ by
      obtain ⟨s, rfl⟩ := (toPreH1 cov).surjective u
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
        ← real_inner_self_eq_norm_sq]
      simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
        LinearEquiv.symm_apply_apply, inner_ofSmoothSectionL2]
      rw [inner_toPreH1]
      exact le_add_of_nonneg_right
        (integral_nonneg fun x ↦ cov.innerCovariantDerivative_self_nonneg s x)

/-- Continuous contractive value map `CovariantSobolevH1 cov →L[ℝ] CovariantSectionL2 I F V`. -/
def covariantH1ToL2 : CovariantSobolevH1 cov →L[ℝ] CovariantSectionL2 I F V :=
  (preH1ToL2 cov).fromCompletion

/-- On smooth bundle sections, `covariantH1ToL2` agrees with `ofSmoothSectionL2`. -/
@[simp, grind =]
theorem covariantH1ToL2_ofSmooth (s : Cₛ^∞⟮I; F, V⟯) :
    covariantH1ToL2 cov (ofSmoothCovariantH1 cov s) = ofSmoothSectionL2 s := by
  change (preH1ToL2 cov).fromCompletion (toPreH1 cov s : CovariantSobolevH1 cov) = _
  rw [ContinuousLinearMap.fromCompletion_apply_coe]
  simp [preH1ToL2]

/-- `covariantH1ToL2` is norm-contractive (`‖covariantH1ToL2 cov w‖ ≤ ‖w‖`). -/
theorem norm_covariantH1ToL2_le (w : CovariantSobolevH1 cov) :
    ‖covariantH1ToL2 cov w‖ ≤ ‖w‖ := by
  refine (denseRange_ofSmoothCovariantH1 cov).induction_on w
    (isClosed_le (covariantH1ToL2 cov).continuous.norm continuous_norm) fun s ↦ ?_
  rw [covariantH1ToL2_ofSmooth, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_ofSmoothSectionL2,
    inner_ofSmoothCovariantH1]
  exact le_add_of_nonneg_right
    (integral_nonneg fun x ↦ cov.innerCovariantDerivative_self_nonneg s x)

/-- Continuous connection Dirichlet bilinear form on `CovariantSobolevH1 cov`. -/
def covariantDirichletForm : CovariantSobolevH1 cov →L[ℝ] CovariantSobolevH1 cov →L[ℝ] ℝ :=
  innerSL ℝ - (innerSL ℝ).bilinearComp (covariantH1ToL2 cov) (covariantH1ToL2 cov)

/-- Evaluation formula for `covariantDirichletForm`. -/
theorem covariantDirichletForm_apply (w v : CovariantSobolevH1 cov) :
    covariantDirichletForm cov w v =
      ⟪w, v⟫_ℝ - ⟪covariantH1ToL2 cov w, covariantH1ToL2 cov v⟫_ℝ := by rfl

/-- On smooth bundle sections, `covariantDirichletForm` equals `∫ ⟪∇s, ∇t⟫ dV`. -/
@[simp, grind =]
theorem covariantDirichletForm_ofSmooth (s t : Cₛ^∞⟮I; F, V⟯) :
    covariantDirichletForm cov (ofSmoothCovariantH1 cov s) (ofSmoothCovariantH1 cov t) =
      ∫ x, cov.innerCovariantDerivative s t x ∂riemannianVolume I M := by
  rw [covariantDirichletForm_apply, inner_ofSmoothCovariantH1, covariantH1ToL2_ofSmooth,
    covariantH1ToL2_ofSmooth, inner_ofSmoothSectionL2, add_sub_cancel_left]

/-- Symmetry and diagonal nonnegativity of `covariantDirichletForm`, plus norm decomposition. -/
theorem covariantDirichletForm_properties (w v : CovariantSobolevH1 cov) :
    covariantDirichletForm cov w v = covariantDirichletForm cov v w ∧
      0 ≤ covariantDirichletForm cov w w ∧
      ‖w‖ ^ 2 = covariantDirichletForm cov w w + ‖covariantH1ToL2 cov w‖ ^ 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [covariantDirichletForm_apply, covariantDirichletForm_apply, real_inner_comm,
      real_inner_comm (covariantH1ToL2 cov w)]
  · refine (denseRange_ofSmoothCovariantH1 cov).induction_on w
      (isClosed_le continuous_const (by fun_prop)) fun s ↦ ?_
    rw [covariantDirichletForm_ofSmooth]
    exact integral_nonneg fun x ↦ cov.innerCovariantDerivative_self_nonneg s x
  · rw [covariantDirichletForm_apply, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      sub_add_cancel]

end ConnectionH1

end CovariantHilbertSpaces

/-! ### 2. Intrinsic Riemannian Hölder maps and `C^{0,\alpha}(M, V)` bundle sections -/

section RiemannianHolder

section MapHolder

variable {E H M Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [EMetricSpace Y]

/-- Intrinsic Riemannian `α`-Hölder continuity with constant `C : ℝ≥0` of a map `f : M → Y` into an
extended metric space `Y` with respect to `riemannianEDist I` (on manifolds with or without
boundary). -/
def IsRiemannianHolderMap (C α : ℝ≥0) (f : M → Y) : Prop :=
  ∀ x y : M, edist (f x) (f y) ≤ (C : ℝ≥0∞) * riemannianEDist I x y ^ (α : ℝ)

/-- Definitional unfolding of `IsRiemannianHolderMap`. -/
theorem isRiemannianHolderMap_def (C α : ℝ≥0) (f : M → Y) :
    IsRiemannianHolderMap I C α f =
      (∀ x y : M, edist (f x) (f y) ≤ (C : ℝ≥0∞) * riemannianEDist I x y ^ (α : ℝ)) := by rfl

/-- Characterization of `IsRiemannianHolderMap`. -/
theorem isRiemannianHolderMap_iff {C α : ℝ≥0} {f : M → Y} :
    IsRiemannianHolderMap I C α f ↔
      ∀ x y : M, edist (f x) (f y) ≤ (C : ℝ≥0∞) * riemannianEDist I x y ^ (α : ℝ) := by rfl

/-- On a manifold equipped with its Riemannian metric (`IsRiemannianManifold I M`),
`IsRiemannianHolderMap` coincides with Mathlib's `HolderWith`. -/
theorem isRiemannianHolderMap_iff_holderWith [PseudoEMetricSpace M] [IsRiemannianManifold I M]
    {C α : ℝ≥0} {f : M → Y} :
    IsRiemannianHolderMap I C α f ↔ HolderWith C α f := by
  have hout : ∀ x y : M, edist x y = riemannianEDist I x y := IsRiemannianManifold.out
  simp only [isRiemannianHolderMap_iff, HolderWith, hout]

/-- The identity map on a Riemannian manifold (`IsRiemannianManifold I M`) is `(1, 1)`-Hölder. -/
theorem isRiemannianHolderMap_id [EMetricSpace M] [IsRiemannianManifold I M] :
    IsRiemannianHolderMap I 1 1 (id : M → M) :=
  (isRiemannianHolderMap_iff_holderWith I).2 holderWith_id

/-- A `C^1` map into a normed space with uniformly bounded derivative is `(C, 1)`-Riemannian
Hölder even without an ambient `PseudoEMetricSpace` instance on `M`. -/
theorem isRiemannianHolderMap_of_contMDiff_bound {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : M → F} (hf : ContMDiff I 𝓘(ℝ, F) 1 f) {C : ℝ≥0} (hC0 : C ≠ 0)
    (hC : ∀ x (v : TangentSpace I x), ‖mvfderiv I f x v‖ₑ ≤ C * ‖v‖ₑ) :
    IsRiemannianHolderMap I C 1 f := by
  intro x y
  simpa using TauCeti.Manifold.edist_le_mul_riemannianEDist hf hC0 hC x y

/-- Constant maps are `α`-Hölder with constant `0` for every exponent `α`. -/
theorem isRiemannianHolderMap_const (α : ℝ≥0) (y₀ : Y) :
    IsRiemannianHolderMap I 0 α (fun _ : M ↦ y₀) := fun x _ ↦ by simp

/-- Exponent monotonicity of `IsRiemannianHolderMap` at finite Riemannian distance
`riemannianEDist I x y ≤ D` (`D ≠ ⊤`): if `β ≤ α`, any `(C, α)`-Hölder map satisfies the
exponent-`β` bound with constant `C * (max D 1) ^ (α - β)`. -/
theorem IsRiemannianHolderMap.le_of_exponent_le {C α β D : ℝ≥0} {f : M → Y}
    (hf : IsRiemannianHolderMap I C α f) (hβα : β ≤ α) {x y : M}
    (hD : riemannianEDist I x y ≤ (D : ℝ≥0∞)) :
    edist (f x) (f y) ≤
      (C * (max D 1) ^ (α - β : ℝ) : ℝ≥0) * riemannianEDist I x y ^ (β : ℝ) := by
  have h1 := hf x y
  rcases eq_or_ne α 0 with rfl | hα0
  · have hβ0 : β = 0 := le_antisymm hβα zero_le
    subst hβ0
    simpa using h1
  · rcases eq_or_ne (riemannianEDist I x y) 0 with h0 | hne0
    · rw [h0, ENNReal.zero_rpow_of_pos (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hα0)), mul_zero,
        nonpos_iff_eq_zero] at h1
      rw [h1]
      exact zero_le
    · have hlt_top : riemannianEDist I x y < ⊤ := lt_of_le_of_lt hD ENNReal.coe_lt_top
      have hle_max : riemannianEDist I x y ≤ (max D 1 : ℝ≥0) :=
        hD.trans (by exact_mod_cast le_max_left D 1)
      have hsub_nonneg : (0 : ℝ) ≤ (α : ℝ) - (β : ℝ) := sub_nonneg.2 (NNReal.coe_le_coe.2 hβα)
      have hrpow : riemannianEDist I x y ^ (α : ℝ) ≤
          ((max D 1 : ℝ≥0) : ℝ≥0∞) ^ ((α : ℝ) - (β : ℝ)) * riemannianEDist I x y ^ (β : ℝ) := by
        have hsplit : (α : ℝ) = ((α : ℝ) - (β : ℝ)) + (β : ℝ) := by ring
        conv_lhs => rw [hsplit]
        rw [ENNReal.rpow_add _ _ hne0 hlt_top.ne]
        exact mul_le_mul_of_nonneg_right (ENNReal.rpow_le_rpow hle_max hsub_nonneg) zero_le
      refine h1.trans ((mul_le_mul_of_nonneg_left hrpow zero_le).trans_eq ?_)
      rw [← mul_assoc]
      congr 1
      rw [ENNReal.coe_mul, ENNReal.coe_rpow_of_nonneg _ hsub_nonneg]

example : IsRiemannianHolderMap 𝓘(ℝ) 1 1 (id : ℝ → ℝ) := isRiemannianHolderMap_id 𝓘(ℝ)

end MapHolder

section BundleSectionHolder

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  (V : M → Type*) [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]

/-- Local trivialization `C^{0,\alpha}` Hölder regularity of a continuous bundle section
`s : (x : M) → V x` on `(M, g)` (with or without boundary): `s` is continuous as a map into
`TotalSpace F V` and near every point `p : M` its principal part in `trivializationAt F V p` is
Riemannian `α`-Hölder on a neighbourhood of `p`. -/
def IsBundleHolderSection (α : ℝ≥0) (s : (x : M) → V x) : Prop :=
  Continuous (T% s) ∧
    ∀ p : M, ∃ U ∈ 𝓝 p, U ⊆ (trivializationAt F V p).baseSet ∧
      ∃ C : ℝ≥0, ∀ x ∈ U, ∀ y ∈ U,
        edist ((trivializationAt F V p ⟨x, s x⟩).2) ((trivializationAt F V p ⟨y, s y⟩).2) ≤
          (C : ℝ≥0∞) * riemannianEDist I x y ^ (α : ℝ)

omit [NormedSpace ℝ F] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [VectorBundle ℝ F V] in
/-- Definitional unfolding of `IsBundleHolderSection`. -/
theorem isBundleHolderSection_def (α : ℝ≥0) (s : (x : M) → V x) :
    IsBundleHolderSection I F V α s =
      (Continuous (T% s) ∧
        ∀ p : M, ∃ U ∈ 𝓝 p, U ⊆ (trivializationAt F V p).baseSet ∧
          ∃ C : ℝ≥0, ∀ x ∈ U, ∀ y ∈ U,
            edist ((trivializationAt F V p ⟨x, s x⟩).2) ((trivializationAt F V p ⟨y, s y⟩).2) ≤
              (C : ℝ≥0∞) * riemannianEDist I x y ^ (α : ℝ)) := by rfl

variable {I F V}

omit [NormedSpace ℝ F] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [VectorBundle ℝ F V] in
/-- A `C^{0,\alpha}` bundle section is continuous as a map into the total space. -/
theorem IsBundleHolderSection.continuous {α : ℝ≥0} {s : (x : M) → V x}
    (hs : IsBundleHolderSection I F V α s) : Continuous (T% s) := hs.1

/-- The zero bundle section is `C^{0,\alpha}` Hölder for every `α`. -/
theorem isBundleHolderSection_zero (α : ℝ≥0) :
    IsBundleHolderSection I F V α (0 : (x : M) → V x) := by
  refine ⟨Bundle.Trivialization.continuous_zeroSection ℝ, fun p ↦ ?_⟩
  refine ⟨(trivializationAt F V p).baseSet,
    (trivializationAt F V p).open_baseSet.mem_nhds (mem_baseSet_trivializationAt F V p),
    Subset.rfl, 0, fun x hx y hy ↦ ?_⟩
  have hx0 : (trivializationAt F V p ⟨x, (0 : V x)⟩).2 = 0 :=
    congrArg Prod.snd ((trivializationAt F V p).zeroSection ℝ hx)
  have hy0 : (trivializationAt F V p ⟨y, (0 : V y)⟩).2 = 0 :=
    congrArg Prod.snd ((trivializationAt F V p).zeroSection ℝ hy)
  simp [hx0, hy0]

/-- Vector-space closure (`add`) of `IsBundleHolderSection`. -/
theorem IsBundleHolderSection.add
    {α : ℝ≥0} {s t : (x : M) → V x}
    (hs : IsBundleHolderSection I F V α s) (ht : IsBundleHolderSection I F V α t) :
    IsBundleHolderSection I F V α (s + t) := by
  refine ⟨?_, fun p ↦ ?_⟩
  · rw [continuous_iff_continuousAt]
    intro x₀
    rw [FiberBundle.continuousAt_section F x₀]
    have hs₀ := (FiberBundle.continuousAt_section F x₀).1 hs.1.continuousAt
    have ht₀ := (FiberBundle.continuousAt_section F x₀).1 ht.1.continuousAt
    refine (hs₀.add ht₀).congr ?_
    filter_upwards [(trivializationAt F V x₀).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt F V x₀)] with x hx
    exact (((trivializationAt F V x₀).linear ℝ hx).map_add (s x) (t x)).symm
  · obtain ⟨U₁, hU₁, hsub₁, C₁, hC₁⟩ := hs.2 p
    obtain ⟨U₂, hU₂, _, C₂, hC₂⟩ := ht.2 p
    refine ⟨U₁ ∩ U₂, Filter.inter_mem hU₁ hU₂, inter_subset_left.trans hsub₁, C₁ + C₂,
      fun x hx y hy ↦ ?_⟩
    have hlin_x : (trivializationAt F V p ⟨x, (s + t) x⟩).2 =
        (trivializationAt F V p ⟨x, s x⟩).2 + (trivializationAt F V p ⟨x, t x⟩).2 :=
      (trivializationAt F V p).linear ℝ (hsub₁ hx.1) |>.map_add (s x) (t x)
    have hlin_y : (trivializationAt F V p ⟨y, (s + t) y⟩).2 =
        (trivializationAt F V p ⟨y, s y⟩).2 + (trivializationAt F V p ⟨y, t y⟩).2 :=
      (trivializationAt F V p).linear ℝ (hsub₁ hy.1) |>.map_add (s y) (t y)
    rw [hlin_x, hlin_y, eDist_eq_eNorm_sub, add_sub_add_comm]
    calc ‖((trivializationAt F V p ⟨x, s x⟩).2 - (trivializationAt F V p ⟨y, s y⟩).2) +
            ((trivializationAt F V p ⟨x, t x⟩).2 - (trivializationAt F V p ⟨y, t y⟩).2)‖ₑ
        ≤ ‖(trivializationAt F V p ⟨x, s x⟩).2 - (trivializationAt F V p ⟨y, s y⟩).2‖ₑ +
            ‖(trivializationAt F V p ⟨x, t x⟩).2 - (trivializationAt F V p ⟨y, t y⟩).2‖ₑ :=
          eNorm_add_le _ _
      _ = edist ((trivializationAt F V p ⟨x, s x⟩).2) ((trivializationAt F V p ⟨y, s y⟩).2) +
            edist ((trivializationAt F V p ⟨x, t x⟩).2) ((trivializationAt F V p ⟨y, t y⟩).2) := by
          rw [eDist_eq_eNorm_sub, eDist_eq_eNorm_sub]
      _ ≤ (C₁ : ℝ≥0∞) * riemannianEDist I x y ^ (α : ℝ) +
            (C₂ : ℝ≥0∞) * riemannianEDist I x y ^ (α : ℝ) :=
          add_le_add (hC₁ x hx.1 y hy.1) (hC₂ x hx.2 y hy.2)
      _ = ((C₁ + C₂ : ℝ≥0) : ℝ≥0∞) * riemannianEDist I x y ^ (α : ℝ) := by
          rw [ENNReal.coe_add, add_mul]

/-- Scalar multiplication closure of `IsBundleHolderSection`. -/
theorem IsBundleHolderSection.const_smul
    {α : ℝ≥0} (c : ℝ) {s : (x : M) → V x} (hs : IsBundleHolderSection I F V α s) :
    IsBundleHolderSection I F V α (c • s) := by
  refine ⟨?_, fun p ↦ ?_⟩
  · rw [continuous_iff_continuousAt]
    intro x₀
    rw [FiberBundle.continuousAt_section F x₀]
    have hs₀ := (FiberBundle.continuousAt_section F x₀).1 hs.1.continuousAt
    refine ((continuousAt_const (y := c)).smul hs₀).congr ?_
    filter_upwards [(trivializationAt F V x₀).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt F V x₀)] with x hx
    exact (((trivializationAt F V x₀).linear ℝ hx).map_smul c (s x)).symm
  · obtain ⟨U, hU, hsub, C, hC⟩ := hs.2 p
    refine ⟨U, hU, hsub, ‖c‖₊ * C, fun x hx y hy ↦ ?_⟩
    have hlin_x : (trivializationAt F V p ⟨x, (c • s) x⟩).2 =
        c • (trivializationAt F V p ⟨x, s x⟩).2 :=
      (trivializationAt F V p).linear ℝ (hsub hx) |>.map_smul c (s x)
    have hlin_y : (trivializationAt F V p ⟨y, (c • s) y⟩).2 =
        c • (trivializationAt F V p ⟨y, s y⟩).2 :=
      (trivializationAt F V p).linear ℝ (hsub hy) |>.map_smul c (s y)
    rw [hlin_x, hlin_y, eDist_eq_eNorm_sub, ← smul_sub, eNorm_smul, ← eDist_eq_eNorm_sub,
      ENNReal.coe_mul]
    calc ‖c‖ₑ * edist ((trivializationAt F V p ⟨x, s x⟩).2) ((trivializationAt F V p ⟨y, s y⟩).2)
        ≤ ‖c‖ₑ * ((C : ℝ≥0∞) * riemannianEDist I x y ^ (α : ℝ)) :=
          mul_le_mul_of_nonneg_left (hC x hx y hy) zero_le
      _ = ((‖c‖₊ : ℝ≥0∞) * (C : ℝ≥0∞)) * riemannianEDist I x y ^ (α : ℝ) := by
          rw [mul_assoc, eNorm_eq_nnNorm]

/-- Negation closure of `IsBundleHolderSection`. -/
theorem IsBundleHolderSection.neg {α : ℝ≥0} {s : (x : M) → V x}
    (hs : IsBundleHolderSection I F V α s) : IsBundleHolderSection I F V α (-s) := by
  simpa using hs.const_smul (-1)

/-- Subtraction closure of `IsBundleHolderSection`. -/
theorem IsBundleHolderSection.sub {α : ℝ≥0} {s t : (x : M) → V x}
    (hs : IsBundleHolderSection I F V α s) (ht : IsBundleHolderSection I F V α t) :
    IsBundleHolderSection I F V α (s - t) := by
  simpa [sub_eq_add_neg] using hs.add ht.neg

end BundleSectionHolder

end RiemannianHolder

/-! ### 3. Elliptic differential operators, Rellich compactness, regularity & Fredholmness -/

section EllipticFredholmBundle

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [BoundarylessManifold I M]
  [T2Space M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
  [FiberBundle G W] [VectorBundle ℝ G W] [ContMDiffVectorBundle ∞ G W I]

omit [FiniteDimensional ℝ E] [CompactSpace M] [BoundarylessManifold I M]
  [IsManifold I ∞ M] [FiniteDimensional ℝ F] in
/-- **Bundle Rellich–Kondrachov compactness, injectivity, contractivity, and smooth density**:
for every ball-atlas framing `Frm` on a closed smooth manifold `M`, smooth complexified sections
embed densely and injectively into every `BundleSobolev Frm k`, and for `k₁ < k₂` the natural
inclusion `bundleInclusion Frm hk.le : BundleSobolev Frm k₂ →L[ℂ] BundleSobolev Frm k₁` is
injective, contractive, and a compact operator. -/
theorem bundleSobolev_rellich_and_density {n r : ℕ} {A : BallAtlas I M n}
    (Frm : BundleFraming A F V r) {k₁ k₂ : ℕ} (hk : k₁ < k₂) :
    DenseRange (toBundleSobolev Frm k₂) ∧
      Function.Injective (toBundleSobolev Frm k₂) ∧
      Function.Injective (bundleInclusion Frm hk.le) ∧
      (∀ u : BundleSobolev Frm k₂, ‖bundleInclusion Frm hk.le u‖ ≤ ‖u‖) ∧
      IsCompactOperator (bundleInclusion Frm hk.le) :=
  ⟨denseRange_toBundleSobolev Frm k₂,
    toBundleSobolev_injective Frm k₂,
    bundleInclusion_injective Frm hk.le,
    norm_bundleInclusion_apply_le Frm hk.le,
    isCompactOperator_bundleInclusion Frm hk⟩

omit [CompactSpace M] in
/-- **Formal adjoint involutivity and `D^\dagger D` ellipticity**: for an elliptic differential
operator `D` between smooth vector bundles over a closed smooth manifold `M`, its formal adjoint
`D^*` satisfies `(D^*)^* = D`, both `D^*` and the generalized Laplacian `D^* D` (`laplacianPos`)
are elliptic, and `D^* D` is formally self-adjoint on `ComplexSection I F V`. -/
theorem elliptic_formalAdjoint_and_laplacianPos {n rV rW d : ℕ} {A : BallAtlas I M n}
    (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW)
    {D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d}
    (hD : IsEllipticDifferentialOperator D) :
    (formalAdjoint FrmW FrmV (formalAdjoint FrmV FrmW D)).1 = D.1 ∧
      IsEllipticDifferentialOperator (formalAdjoint FrmV FrmW D) ∧
      IsEllipticDifferentialOperator (laplacianPos FrmV FrmW D) ∧
      (∀ s t : ComplexSection I F V,
        FrmV.complexInner (complexifyLinearMap (laplacianPos FrmV FrmW D).1 s) t =
          FrmV.complexInner s (complexifyLinearMap (laplacianPos FrmV FrmW D).1 t)) :=
  ⟨formalAdjoint_formalAdjoint FrmV FrmW D,
    isElliptic_formalAdjoint FrmV FrmW hD,
    isElliptic_laplacianPos FrmV FrmW hD,
    fun s t ↦ complexInner_laplacianPos_symm FrmV FrmW D s t⟩

omit [CompactSpace M] in
/-- **Global elliptic a priori estimate and unique `C^\infty` regularity bootstrap**:
for an elliptic differential operator `D` of order `d` on a closed smooth manifold `M`,
(1) `‖u‖_{H^{k+d}} ≤ C (‖D u‖_{H^k} + ‖u‖_{L^2})` on `BundleSobolev FrmV (k + d)`;
(2) every weak `L^2` solution of `D u = g` with smooth right-hand side `g : ComplexSection I G W`
    is the `L^2` class of a **unique** smooth section `s : ComplexSection I F V` solving
    `D_{\mathbb{C}} s = g`. -/
theorem elliptic_apriori_and_unique_smooth_regularity {n rV rW d : ℕ} {A : BallAtlas I M n}
    (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW)
    {D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d}
    (hD : IsEllipticDifferentialOperator D) (k : ℕ) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ u : BundleSobolev FrmV (k + d),
      ‖u‖ ≤ C * (‖diffOpSobolev FrmV FrmW D k u‖ +
        ‖bundleInclusion FrmV (Nat.zero_le (k + d)) u‖)) ∧
    (∀ (u : BundleL2 FrmV) (g : ComplexSection I G W),
      (∀ t : ComplexSection I G W,
        inner ℂ (toBundleL2 FrmV (complexifyLinearMap (formalAdjoint FrmV FrmW D).1 t)) u =
          inner ℂ (toBundleL2 FrmW t) (toBundleL2 FrmW g)) →
      ∃! s : ComplexSection I F V, toBundleL2 FrmV s = u ∧ complexifyLinearMap D.1 s = g) := by
  refine ⟨elliptic_apriori_estimate FrmV FrmW hD k, fun u g hweak ↦ ?_⟩
  obtain ⟨s, hsu, hDs⟩ := elliptic_smooth_regularity FrmV FrmW hD u g hweak
  refine ⟨s, ⟨hsu, hDs⟩, fun s' ⟨hs'u, _⟩ ↦ ?_⟩
  exact toBundleL2_injective FrmV (hs'u.trans hsu.symm)

/-- **Elliptic Fredholmness, index formula, odd-dimension index vanishing, and orthogonal
Fredholm solvability criterion**: for an elliptic differential operator `D` of order `d ≥ 1` on a
closed smooth manifold `M`, `D` has finite-dimensional real kernel and cokernel (with vanishing
index in odd dimension), its complexification has analytical index
`dim ker D_ℂ - dim ker D^*_ℂ`, and `D_ℂ s = g` is solvable if and only if `g` is `L^2`-orthogonal
to `ker D^*_ℂ`. -/
theorem elliptic_fredholm_index_and_solvability {n rV rW d : ℕ} {A : BallAtlas I M n}
    (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW) (hd : 1 ≤ d)
    {D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d}
    (hD : IsEllipticDifferentialOperator D) :
    FiniteDimensional ℝ (LinearMap.ker D.1) ∧
      FiniteDimensional ℝ (Cₛ^∞⟮I; G, W⟯ ⧸ LinearMap.range D.1) ∧
      (Odd (Module.finrank ℝ E) → LinearMap.index D.1 = 0) ∧
      LinearMap.index (complexifyLinearMap D.1) =
        (Module.finrank ℂ (LinearMap.ker (complexifyLinearMap D.1)) : ℤ) -
          (Module.finrank ℂ (LinearMap.ker
            (complexifyLinearMap (formalAdjoint FrmV FrmW D).1)) : ℤ) ∧
      (∀ g : ComplexSection I G W,
        (∃ s : ComplexSection I F V, complexifyLinearMap D.1 s = g) ↔
          ∀ ψ : ComplexSection I G W,
            complexifyLinearMap (formalAdjoint FrmV FrmW D).1 ψ = 0 →
              FrmW.complexInner g ψ = 0) := by
  obtain ⟨hker, hcoker, hodd⟩ := elliptic_isFredholm_and_odd_index_eq_zero_proof hD
  refine ⟨hker, hcoker, hodd, index_complexify_eq_sub_finrank FrmV FrmW hd hD, fun g ↦ ?_⟩
  constructor
  · rintro ⟨s, rfl⟩ ψ hψ
    rw [complexInner_apply_eq_formalAdjoint, hψ, ← inner_toBundleL2_eq_complexInner, map_zero,
      inner_zero_right]
  · intro horth
    obtain ⟨s, ψ, hψ_ker, hdecomp⟩ := exists_add_ker_formalAdjoint_eq FrmV FrmW hd hD g
    refine ⟨s, ?_⟩
    have hψ_zero : ψ = 0 := by
      have h0 : FrmW.complexInner g ψ = 0 := horth ψ hψ_ker
      rw [← hdecomp, ← inner_toBundleL2_eq_complexInner, map_add, inner_add_left,
        inner_toBundleL2_eq_complexInner, complexInner_apply_eq_formalAdjoint,
        (LinearMap.mem_ker.mp hψ_ker), ← inner_toBundleL2_eq_complexInner, map_zero,
        inner_zero_right, zero_add, inner_self_eq_zero] at h0
      exact toBundleL2_injective FrmW (h0.trans (map_zero _).symm)
    simpa [hψ_zero] using hdecomp

end EllipticFredholmBundle

/-! ### 4. Connection (Bochner) Schrödinger and magnetic Schrödinger operators -/

section ConnectionAndMagneticSchrodinger

section ConnectionOp

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]

/-- **Connection (Bochner) Schrödinger operator** `(\nabla^*\nabla + q)\sigma(x)` on sections of a
vector bundle `(V, cov)` over a Riemannian manifold `(M, g)` (with or without boundary). -/
def connectionSchrodinger (cov : CovariantDerivative I F V)
    [cov.ContMDiffCovariantDerivative ∞] (q : M → ℝ) (σ : (y : M) → V y) (x : M) : V x :=
  cov.roughLaplacian (CovariantDerivative.leviCivitaConnection I M) σ x + q x • σ x

/-- Definitional unfolding of `connectionSchrodinger`. -/
theorem connectionSchrodinger_def (cov : CovariantDerivative I F V)
    [cov.ContMDiffCovariantDerivative ∞] (q : M → ℝ) (σ : (y : M) → V y) (x : M) :
    connectionSchrodinger cov q σ x =
      cov.roughLaplacian (CovariantDerivative.leviCivitaConnection I M) σ x + q x • σ x := by rfl

/-- Scalar Leibniz rule for `connectionSchrodinger`:
`(\nabla^*\nabla + q)(f \sigma) = f (\nabla^*\nabla + q)\sigma - 2 \nabla_{\nabla f}\sigma`
`- (\Delta f)\sigma`. -/
theorem connectionSchrodinger_leibniz (cov : CovariantDerivative I F V)
    [cov.ContMDiffCovariantDerivative ∞] (q f : M → ℝ) {σ : (y : M) → V y}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hσ : CMDiff ∞ (T% σ)) (x : M) :
    connectionSchrodinger cov q (f • σ) x =
       f x • connectionSchrodinger cov q σ x -
        (2 : ℝ) • cov σ x (mgradient I f x) -
        laplaceBeltrami I f x • σ x := by
  rw [connectionSchrodinger_def, connectionSchrodinger_def, cov.roughLaplacian_smul hf hσ x]
  have hsmul : (f • σ) x = f x • σ x := rfl
  rw [hsmul, smul_add, smul_smul, mul_comm (q x) (f x), ← smul_smul]
  abel

end ConnectionOp

section MagneticOp

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- Real-component magnetic covariant gradient `h \nabla(\mathrm{Re}\,u) + (\mathrm{Im}\,u) A` of a
complex wavefunction `u : M → ℂ` with semiclassical parameter `h : ℝ` and magnetic vector potential
`A : (x : M) → TangentSpace I x`. -/
def magneticGradRe (h : ℝ) (A : (x : M) → TangentSpace I x) (u : M → ℂ) (x : M) :
    TangentSpace I x :=
  h • mgradient I (fun y ↦ (u y).re) x + (u x).im • A x

/-- Imaginary-component magnetic covariant gradient `h \nabla(\mathrm{Im}\,u) - (\mathrm{Re}\,u) A`
of `u : M → ℂ` (`(-i h \nabla - A) u = \mathrm{magneticGradIm} - i\,\mathrm{magneticGradRe}`). -/
def magneticGradIm (h : ℝ) (A : (x : M) → TangentSpace I x) (u : M → ℂ) (x : M) :
    TangentSpace I x :=
  h • mgradient I (fun y ↦ (u y).im) x - (u x).re • A x

/-- Pointwise magnetic Schrödinger energy density `|(-i h \nabla - A) u|_g^2 + V |u|^2`. -/
def magneticEnergyDensity (h : ℝ) (A : (x : M) → TangentSpace I x) (V : M → ℝ)
    (u : M → ℂ) (x : M) : ℝ :=
  ‖magneticGradRe I h A u x‖ ^ 2 + ‖magneticGradIm I h A u x‖ ^ 2 +
    V x * Complex.normSq (u x)

/-- Integrated magnetic Schrödinger quadratic energy functional on `(M, g)` (with or without
boundary). -/
def magneticEnergy [MeasurableSpace M] [BorelSpace M]
    [LindelofSpace M] [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (h : ℝ) (A : (x : M) → TangentSpace I x) (V : M → ℝ) (u : M → ℂ) : ℝ :=
  ∫ x, magneticEnergyDensity I h A V u x ∂riemannianVolume I M

variable {I}

/-- Definitional unfolding of `magneticGradRe`. -/
theorem magneticGradRe_def (h : ℝ) (A : (x : M) → TangentSpace I x) (u : M → ℂ) (x : M) :
    magneticGradRe I h A u x =
      h • mgradient I (fun y ↦ (u y).re) x + (u x).im • A x := by rfl

/-- Definitional unfolding of `magneticGradIm`. -/
theorem magneticGradIm_def (h : ℝ) (A : (x : M) → TangentSpace I x) (u : M → ℂ) (x : M) :
    magneticGradIm I h A u x =
      h • mgradient I (fun y ↦ (u y).im) x - (u x).re • A x := by rfl

/-- Definitional unfolding of `magneticEnergyDensity`. -/
theorem magneticEnergyDensity_def (h : ℝ) (A : (x : M) → TangentSpace I x) (V : M → ℝ)
    (u : M → ℂ) (x : M) :
    magneticEnergyDensity I h A V u x =
      ‖magneticGradRe I h A u x‖ ^ 2 + ‖magneticGradIm I h A u x‖ ^ 2 +
        V x * Complex.normSq (u x) := by rfl

/-- Definitional unfolding of `magneticEnergy`. -/
theorem magneticEnergy_def [MeasurableSpace M] [BorelSpace M]
    [LindelofSpace M] [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (h : ℝ) (A : (x : M) → TangentSpace I x) (V : M → ℝ) (u : M → ℂ) :
    magneticEnergy I h A V u =
      ∫ x, magneticEnergyDensity I h A V u x ∂riemannianVolume I M := by rfl

private lemma exp_mul_I_real_parts (θ : ℝ) :
    Complex.exp (Complex.I * θ) =
      Complex.ofReal (Real.cos θ) + Complex.ofReal (Real.sin θ) * Complex.I := by
  rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

omit [FiniteDimensional ℝ E] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] in
private lemma mdifferentiable_cos_comp {φ : M → ℝ} (hφ : MDifferentiable I 𝓘(ℝ) φ) :
    MDifferentiable I 𝓘(ℝ) (Real.cos ∘ φ) := fun y ↦
  ((Real.contDiff_cos (n := 1)).contMDiff.mdifferentiable one_ne_zero (φ y)).comp y (hφ y)

omit [FiniteDimensional ℝ E] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] in
private lemma mdifferentiable_sin_comp {φ : M → ℝ} (hφ : MDifferentiable I 𝓘(ℝ) φ) :
    MDifferentiable I 𝓘(ℝ) (Real.sin ∘ φ) := fun y ↦
  ((Real.contDiff_sin (n := 1)).contMDiff.mdifferentiable one_ne_zero (φ y)).comp y (hφ y)

private lemma mgradient_cos_comp {φ : M → ℝ} (hφ : MDifferentiable I 𝓘(ℝ) φ) (x : M) :
    mgradient I (Real.cos ∘ φ) x = (-Real.sin (φ x)) • mgradient I φ x :=
  mgradient_comp_hasDerivAt (Real.hasDerivAt_cos (φ x)) (hφ x)

private lemma mgradient_sin_comp {φ : M → ℝ} (hφ : MDifferentiable I 𝓘(ℝ) φ) (x : M) :
    mgradient I (Real.sin ∘ φ) x = Real.cos (φ x) • mgradient I φ x :=
  mgradient_comp_hasDerivAt (Real.hasDerivAt_sin (φ x)) (hφ x)

private lemma magneticGradRe_gauge (h : ℝ) (A : (x : M) → TangentSpace I x) (φ : M → ℝ)
    {u : M → ℂ} (hφ : MDifferentiable I 𝓘(ℝ) φ)
    (hre : MDifferentiable I 𝓘(ℝ) (fun y ↦ (u y).re))
    (him : MDifferentiable I 𝓘(ℝ) (fun y ↦ (u y).im)) (x : M) :
    magneticGradRe I h (fun y ↦ A y + h • mgradient I φ y)
        (fun y ↦ Complex.exp (Complex.I * φ y) * u y) x =
      Real.cos (φ x) • magneticGradRe I h A u x -
        Real.sin (φ x) • magneticGradIm I h A u x := by
  set u₁ : M → ℝ := fun y ↦ (u y).re
  set u₂ : M → ℝ := fun y ↦ (u y).im
  have h_re_fun : (fun y ↦ (Complex.exp (Complex.I * φ y) * u y).re) =
      (Real.cos ∘ φ) * u₁ + (-1 : ℝ) • ((Real.sin ∘ φ) * u₂) := by
    ext y
    rw [exp_mul_I_real_parts]
    simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, Function.comp_apply,
      Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, smul_eq_mul, u₁, u₂]
    ring
  have him_x : (Complex.exp (Complex.I * φ x) * u x).im =
      Real.sin (φ x) * u₁ x + Real.cos (φ x) * u₂ x := by
    rw [exp_mul_I_real_parts]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, u₁, u₂]
    ring
  have hmd_cos := mdifferentiable_cos_comp hφ
  have hmd_sin := mdifferentiable_sin_comp hφ
  rw [magneticGradRe_def, h_re_fun,
    mgradient_add (hmd_cos.mul hre) ((hmd_sin.mul him).const_smul (-1)),
    Pi.add_apply, mgradient_smul, Pi.smul_apply, mgradient_mul hmd_cos hre,
    mgradient_mul hmd_sin him]
  dsimp only
  rw [mgradient_cos_comp hφ x, mgradient_sin_comp hφ x, him_x,
    magneticGradRe_def, magneticGradIm_def]
  apply ext_inner_right ℝ
  intro z
  simp only [Function.comp_apply, inner_add_left, inner_sub_left, neg_smul, inner_neg_left,
    real_inner_smul_left, u₁, u₂]
  ring

private lemma magneticGradIm_gauge (h : ℝ) (A : (x : M) → TangentSpace I x) (φ : M → ℝ)
    {u : M → ℂ} (hφ : MDifferentiable I 𝓘(ℝ) φ)
    (hre : MDifferentiable I 𝓘(ℝ) (fun y ↦ (u y).re))
    (him : MDifferentiable I 𝓘(ℝ) (fun y ↦ (u y).im)) (x : M) :
    magneticGradIm I h (fun y ↦ A y + h • mgradient I φ y)
        (fun y ↦ Complex.exp (Complex.I * φ y) * u y) x =
      Real.sin (φ x) • magneticGradRe I h A u x +
        Real.cos (φ x) • magneticGradIm I h A u x := by
  set u₁ : M → ℝ := fun y ↦ (u y).re
  set u₂ : M → ℝ := fun y ↦ (u y).im
  have h_im_fun : (fun y ↦ (Complex.exp (Complex.I * φ y) * u y).im) =
      (Real.sin ∘ φ) * u₁ + (Real.cos ∘ φ) * u₂ := by
    ext y
    rw [exp_mul_I_real_parts]
    simp only [Pi.add_apply, Pi.mul_apply, Function.comp_apply,
      Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, u₁, u₂]
    ring
  have hre_x : (Complex.exp (Complex.I * φ x) * u x).re =
      Real.cos (φ x) * u₁ x - Real.sin (φ x) * u₂ x := by
    rw [exp_mul_I_real_parts]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, u₁, u₂]
    ring
  have hmd_cos := mdifferentiable_cos_comp hφ
  have hmd_sin := mdifferentiable_sin_comp hφ
  rw [magneticGradIm_def, h_im_fun, mgradient_add (hmd_sin.mul hre) (hmd_cos.mul him),
    Pi.add_apply, mgradient_mul hmd_sin hre, mgradient_mul hmd_cos him]
  dsimp only
  rw [mgradient_sin_comp hφ x, mgradient_cos_comp hφ x, hre_x,
    magneticGradRe_def, magneticGradIm_def]
  apply ext_inner_right ℝ
  intro z
  simp only [Function.comp_apply, inner_add_left, inner_sub_left, neg_smul, inner_neg_left,
    real_inner_smul_left, u₁, u₂]
  ring

private lemma norm_sq_rotation_add_sq {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (θ : ℝ) (v₁ v₂ : W) :
    ‖Real.cos θ • v₁ - Real.sin θ • v₂‖ ^ 2 + ‖Real.sin θ • v₁ + Real.cos θ • v₂‖ ^ 2 =
      ‖v₁‖ ^ 2 + ‖v₂‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq v₁, ← real_inner_self_eq_norm_sq v₂]
  simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm v₁ v₂]
  have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  calc Real.cos θ * (Real.cos θ * ⟪v₁, v₁⟫_ℝ) - Real.cos θ * (Real.sin θ * ⟪v₁, v₂⟫_ℝ) -
        (Real.sin θ * (Real.cos θ * ⟪v₁, v₂⟫_ℝ) - Real.sin θ * (Real.sin θ * ⟪v₂, v₂⟫_ℝ)) +
        (Real.sin θ * (Real.sin θ * ⟪v₁, v₁⟫_ℝ) + Real.sin θ * (Real.cos θ * ⟪v₁, v₂⟫_ℝ) +
          (Real.cos θ * (Real.sin θ * ⟪v₁, v₂⟫_ℝ) + Real.cos θ * (Real.cos θ * ⟪v₂, v₂⟫_ℝ)))
      = (Real.cos θ ^ 2 + Real.sin θ ^ 2) * (⟪v₁, v₁⟫_ℝ + ⟪v₂, v₂⟫_ℝ) := by ring
    _ = ⟪v₁, v₁⟫_ℝ + ⟪v₂, v₂⟫_ℝ := by rw [hcs, one_mul]

/-- **Exact `U(1)` gauge invariance of the magnetic Schrödinger energy density**:
under the gauge transformation `u'(y) = e^{i \varphi(y)} u(y)` and
`A'(y) = A(y) + h \nabla\varphi(y)` for any differentiable phase `φ : M → ℝ`, the magnetic covariant
gradient rotates orthogonally by `φ(x)` and `magneticEnergyDensity` is strictly invariant at every
point `x : M` (for all `h : ℝ`). -/
theorem magneticEnergyDensity_gauge_invariant (h : ℝ)
    (A : (x : M) → TangentSpace I x) (V φ : M → ℝ) {u : M → ℂ}
    (hφ : MDifferentiable I 𝓘(ℝ) φ)
    (hre : MDifferentiable I 𝓘(ℝ) (fun y ↦ (u y).re))
    (him : MDifferentiable I 𝓘(ℝ) (fun y ↦ (u y).im)) (x : M) :
    magneticEnergyDensity I h (fun y ↦ A y + h • mgradient I φ y) V
        (fun y ↦ Complex.exp (Complex.I * φ y) * u y) x =
      magneticEnergyDensity I h A V u x := by
  -- Step 1: Rotate `magneticGradRe` and `magneticGradIm` orthogonally by `φ x`.
  have hrot_re := magneticGradRe_gauge h A φ hφ hre him x
  have hrot_im := magneticGradIm_gauge h A φ hφ hre him x
  -- Step 2: Preserve the summed squared gradient norm and `|u(x)|^2`.
  have hnormSq_exp : Complex.normSq (Complex.exp (Complex.I * φ x) * u x) =
    Complex.normSq (u x) := by
    rw [map_mul, exp_mul_I_real_parts, Complex.normSq_add_mul_I, Real.cos_sq_add_sin_sq, one_mul]
  rw [magneticEnergyDensity_def, magneticEnergyDensity_def, hrot_re, hrot_im,
    norm_sq_rotation_add_sq, hnormSq_exp]

/-- **Exact `U(1)` gauge invariance of the integrated magnetic Schrödinger energy**. -/
theorem magneticEnergy_gauge_invariant [MeasurableSpace M] [BorelSpace M]
    [LindelofSpace M] [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (h : ℝ) (A : (x : M) → TangentSpace I x) (V φ : M → ℝ) {u : M → ℂ}
    (hφ : MDifferentiable I 𝓘(ℝ) φ)
    (hre : MDifferentiable I 𝓘(ℝ) (fun y ↦ (u y).re))
    (him : MDifferentiable I 𝓘(ℝ) (fun y ↦ (u y).im)) :
    magneticEnergy I h (fun y ↦ A y + h • mgradient I φ y) V
        (fun y ↦ Complex.exp (Complex.I * φ y) * u y) =
      magneticEnergy I h A V u := by
  rw [magneticEnergy_def, magneticEnergy_def]
  congr 1 with x
  exact magneticEnergyDensity_gauge_invariant h A V φ hφ hre him x

private lemma mgradient_norm_of_ne_zero {u : M → ℂ}
    (hre : MDifferentiable I 𝓘(ℝ) (fun y ↦ (u y).re))
    (him : MDifferentiable I 𝓘(ℝ) (fun y ↦ (u y).im))
    {x : M} (hux : u x ≠ 0) :
    mgradient I (fun y ↦ ‖u y‖) x =
      (‖u x‖⁻¹) • ((u x).re • mgradient I (fun y ↦ (u y).re) x +
        (u x).im • mgradient I (fun y ↦ (u y).im) x) := by
  set u₁ : M → ℝ := fun y ↦ (u y).re
  set u₂ : M → ℝ := fun y ↦ (u y).im
  set rSq : M → ℝ := u₁ * u₁ + u₂ * u₂
  have hrSq_pos : 0 < rSq x := by
    have hns : 0 < Complex.normSq (u x) := Complex.normSq_pos.2 hux
    simpa [rSq, u₁, u₂, Complex.normSq_apply] using hns
  have hnorm_eq : (fun y ↦ ‖u y‖) = Real.sqrt ∘ rSq := by
    ext y
    change ‖u y‖ = Real.sqrt ((u y).re * (u y).re + (u y).im * (u y).im)
    rw [← Complex.normSq_apply, Complex.norm_def]
  have hmd_rSq : MDifferentiableAt I 𝓘(ℝ) rSq x := ((hre.mul hre).add (him.mul him)) x
  rw [hnorm_eq, mgradient_comp_hasDerivAt (Real.hasDerivAt_sqrt hrSq_pos.ne') hmd_rSq]
  have hsqrt : Real.sqrt (rSq x) = ‖u x‖ := (congrFun hnorm_eq x).symm
  rw [hsqrt]
  dsimp only [rSq]
  rw [mgradient_add (hre.mul hre) (him.mul him), Pi.add_apply, mgradient_mul hre hre,
    mgradient_mul him him]
  have hpos_norm : 0 < ‖u x‖ := norm_pos_iff.2 hux
  change (1 / (2 * ‖u x‖)) • ((u₁ x • mgradient I u₁ x + u₁ x • mgradient I u₁ x) +
      (u₂ x • mgradient I u₂ x + u₂ x • mgradient I u₂ x)) =
    ‖u x‖⁻¹ • (u₁ x • mgradient I u₁ x + u₂ x • mgradient I u₂ x)
  rw [← two_smul ℝ (u₁ x • mgradient I u₁ x), ← two_smul ℝ (u₂ x • mgradient I u₂ x),
    ← smul_add, smul_smul]
  congr 1
  field_simp [hpos_norm.ne']

/-- **Kato's pointwise diamagnetic inequality on Riemannian manifolds**:
at every point `x : M` where `u x ≠ 0` and the real and imaginary parts of `u` are differentiable,
`h^2 ‖∇(|u|)(x)‖^2 ≤ ‖magneticGradRe I h A u x‖^2 + ‖magneticGradIm I h A u x‖^2`. -/
theorem diamagnetic_pointwise_sq_le (h : ℝ)
    (A : (x : M) → TangentSpace I x) {u : M → ℂ}
    (hre : MDifferentiable I 𝓘(ℝ) (fun y ↦ (u y).re))
    (him : MDifferentiable I 𝓘(ℝ) (fun y ↦ (u y).im))
    {x : M} (hux : u x ≠ 0) :
    h ^ 2 * ‖mgradient I (fun y ↦ ‖u y‖) x‖ ^ 2 ≤
      ‖magneticGradRe I h A u x‖ ^ 2 + ‖magneticGradIm I h A u x‖ ^ 2 := by
  -- Step 1: Express `∇(|u|)(x)` via `mgradient_norm_of_ne_zero` and cancel `A x` in `u₁ G_re + u₂
  -- G_im`.
  set u₁ : M → ℝ := fun y ↦ (u y).re
  set u₂ : M → ℝ := fun y ↦ (u y).im
  set v₁ := magneticGradRe I h A u x
  set v₂ := magneticGradIm I h A u x
  have hgrad_norm := mgradient_norm_of_ne_zero hre him hux
  have hcomb : u₁ x • v₁ + u₂ x • v₂ =
      h • (u₁ x • mgradient I u₁ x + u₂ x • mgradient I u₂ x) := by
    apply ext_inner_right ℝ
    intro z
    simp only [v₁, v₂, magneticGradRe_def, magneticGradIm_def, u₁, u₂,
      inner_add_left, inner_sub_left, real_inner_smul_left]
    ring
  -- Step 2: Apply the triangle inequality and Cauchy–Schwarz to `u₁ v₁ + u₂ v₂`.
  have hpos_norm : 0 < ‖u x‖ := norm_pos_iff.2 hux
  have hnorm_sq : u₁ x ^ 2 + u₂ x ^ 2 = ‖u x‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have hcs_vec : ‖u₁ x • v₁ + u₂ x • v₂‖ ^ 2 ≤ ‖u x‖ ^ 2 * (‖v₁‖ ^ 2 + ‖v₂‖ ^ 2) := by
    rw [← hnorm_sq]
    calc ‖u₁ x • v₁ + u₂ x • v₂‖ ^ 2
        ≤ (‖u₁ x • v₁‖ + ‖u₂ x • v₂‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
      _ = (|u₁ x| * ‖v₁‖ + |u₂ x| * ‖v₂‖) ^ 2 := by simp [norm_smul]
      _ ≤ (u₁ x ^ 2 + u₂ x ^ 2) * (‖v₁‖ ^ 2 + ‖v₂‖ ^ 2) := by
          nlinarith [sq_abs (u₁ x), sq_abs (u₂ x),
            sq_nonneg (|u₁ x| * ‖v₂‖ - |u₂ x| * ‖v₁‖)]
  -- Step 3: Divide through by `‖u x‖^2 > 0`.
  have hcomb_norm : ‖u₁ x • v₁ + u₂ x • v₂‖ ^ 2 =
      h ^ 2 * ‖u₁ x • mgradient I u₁ x + u₂ x • mgradient I u₂ x‖ ^ 2 := by
    rw [hcomb, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [hcomb_norm] at hcs_vec
  have hlhs : h ^ 2 * ‖mgradient I (fun y ↦ ‖u y‖) x‖ ^ 2 =
      (‖u x‖ ^ 2)⁻¹ * (h ^ 2 * ‖u₁ x • mgradient I u₁ x + u₂ x • mgradient I u₂ x‖ ^ 2) := by
    rw [hgrad_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, mul_pow, inv_pow]
    ring
  rw [hlhs]
  calc (‖u x‖ ^ 2)⁻¹ * (h ^ 2 * ‖u₁ x • mgradient I u₁ x + u₂ x • mgradient I u₂ x‖ ^ 2)
      ≤ (‖u x‖ ^ 2)⁻¹ * (‖u x‖ ^ 2 * (‖v₁‖ ^ 2 + ‖v₂‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hcs_vec (inv_nonneg.2 (sq_nonneg _))
    _ = ‖v₁‖ ^ 2 + ‖v₂‖ ^ 2 := inv_mul_cancel_left₀ (pow_ne_zero 2 hpos_norm.ne') _

end MagneticOp

end ConnectionAndMagneticSchrodinger

/-! ### 5. Concrete boundary and closed-manifold checks -/

section ConcreteChecks

/-- **Boundary and closed-manifold benchmark checks**:
(1) on `Circle` (`S^1`), the elliptic derivative operator `circleDerivOp` is elliptic with
    analytical index `0`, whereas the zero operator on `S^1` is non-elliptic and has
    infinite-dimensional kernel;
(2) on the flat closed unit `(n + 1)`-ball `FlatClosedBall n` (`n ≥ 0`, manifold with boundary
    `S^n`), the torsion function `flatClosedBallTorsion n` vanishes identically on `∂B` and
    satisfies `Δ u = -(n + 1)`. -/
theorem circle_and_flatClosedBall_elliptic_checks (n : ℕ) :
    (IsEllipticDifferentialOperator circleDerivOp ∧
      LinearMap.index circleDerivOp.1 = 0 ∧
      ¬ IsEllipticDifferentialOperator
        (0 : differentialOperators ℝ C^∞⟮𝓡 1, Circle; ℝ⟯
          Cₛ^∞⟮𝓡 1; ℝ, Bundle.Trivial Circle ℝ⟯
          Cₛ^∞⟮𝓡 1; ℝ, Bundle.Trivial Circle ℝ⟯ 1) ∧
      ¬ FiniteDimensional ℝ
        (LinearMap.ker (0 : differentialOperators ℝ C^∞⟮𝓡 1, Circle; ℝ⟯
          Cₛ^∞⟮𝓡 1; ℝ, Bundle.Trivial Circle ℝ⟯
          Cₛ^∞⟮𝓡 1; ℝ, Bundle.Trivial Circle ℝ⟯ 1).1)) ∧
    ((∀ x ∈ (𝓡∂ (n + 1)).boundary (FlatClosedBall n),
        RiemannianGeometry.flatClosedBallTorsion n x = 0) ∧
      (∀ x : FlatClosedBall n,
        laplaceBeltrami (𝓡∂ (n + 1)) (RiemannianGeometry.flatClosedBallTorsion n) x =
          -((n + 1 : ℕ) : ℝ))) :=
  ⟨⟨isEllipticDifferentialOperator_circleDerivOp,
    index_circleDerivOp_eq_zero,
    not_isEllipticDifferentialOperator_circle_zero,
    not_finiteDimensional_ker_circle_zero⟩,
   ⟨fun _ hx ↦ RiemannianGeometry.flatClosedBallTorsion_eq_zero_of_mem_boundary hx,
    RiemannianGeometry.laplaceBeltrami_flatClosedBallTorsion n⟩⟩

end ConcreteChecks

end PaperLib.Analysis.Microlocal
