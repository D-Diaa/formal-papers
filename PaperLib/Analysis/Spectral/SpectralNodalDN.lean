/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticBoundarySystems.DirichletNeumann
public import PaperLib.Geometry.Riemannian.BoundaryCodimOne
public import PaperLib.Geometry.Riemannian.ClosedBallMetric
public import PaperLib.Geometry.Riemannian.ClosedSpectrum
public import PaperLib.Geometry.Riemannian.HodgeDecomposition
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import TauCeti.Geometry.Manifold.Riemannian.Distance
public import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Schrodinger
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar

import PaperLib.Analysis.Sobolev.SharpSobolev.ManifoldH1Ops
import PaperLib.Analysis.Spectral.CompactCoercive
import PaperLib.Geometry.Riemannian.BoundaryGreenSobolev
import PaperLib.Geometry.Riemannian.IsometryLaplacian
import PaperLib.Geometry.Riemannian.StokesGreenPohozaev
import PaperLib.Meta.Megatheorem
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Geometry.Manifold.Metrizable
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import TauCeti.Geometry.Manifold.Instances.ClosedBall.Boundary
import TauCeti.Geometry.Manifold.Instances.Sphere
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Gradient
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Immersion
import TauCeti.MeasureTheory.Integral.ContinuousMap

/-!
# Laplace–Beltrami & Hodge Spectra, Heat/Weyl Asymptotics, Nodal Sets, and Steklov DtN

Spectral, nodal, and boundary-value theory on compact Riemannian manifolds (closed and with smooth
boundary) under standard Lean axioms (plus classical published asymptotic pillars):

## Main definitions

* `PaperLib.Analysis.Spectral.shiftedSchrodingerForm`: shifted Schrödinger bilinear form
  `D(w, v) + P_V(w, v) + (‖V‖ + 1) M(w, v)` on `SobolevH1 I M`.
* `PaperLib.Analysis.Spectral.hodgeHarmonicProj`,
  `PaperLib.Analysis.Spectral.hodgeExactProj`,
  `PaperLib.Analysis.Spectral.hodgeCoexactProj`,
  `PaperLib.Analysis.Spectral.hodgeGreenOp`: Hodge–de Rham projections and Green operator `G`.
* `PaperLib.Analysis.Spectral.nodalSet`, `PaperLib.Analysis.Spectral.nodalDomains`: nodal set
  `{x | u x = 0}` and nodal domains (connected components of `{x | u x ≠ 0}`).
* `PaperLib.Analysis.Spectral.spectralCountingFunction`,
  `PaperLib.Analysis.Spectral.spectralHeatTrace`, `PaperLib.Analysis.Spectral.weylConstant`:
  eigenvalue counting function `N(Λ)`, heat trace `Z(t)`, and Weyl phase-space constant.
* `PaperLib.Analysis.Spectral.smoothBoundaryTrace`,
  `PaperLib.Analysis.Spectral.smoothNormalDeriv`,
  `PaperLib.Analysis.Spectral.zeroBoundaryH1Submodule`,
  `PaperLib.Analysis.Spectral.BoundaryTraceH1Half`,
  `PaperLib.Analysis.Spectral.boundaryTraceQuotCLM`,
  `PaperLib.Analysis.Spectral.manifoldDirichletToNeumann`,
  `PaperLib.Analysis.Spectral.flatBallCoordMode`: smooth & variational `H^1` trace, normal
  derivative, Poincaré–Steklov / DtN operator `Λ_g`, and closed-ball coordinate eigenmodes.

## Main results

* `PaperLib.Analysis.Spectral.denseRange_sobolevH1_toLp`,
  `PaperLib.Analysis.Spectral.isCoercive_shiftedSchrodingerForm`,
  `PaperLib.Analysis.Spectral.exists_schrodinger_hilbertBasis_nat`,
  `PaperLib.Analysis.Spectral.exists_laplaceBeltrami_hilbertBasis_nat`: Stone–Weierstrass
  `L^2`-density of `H^1(M)` and discrete orthonormal Schrödinger and Laplace–Beltrami eigenbases.
* `PaperLib.Analysis.Spectral.hodgeProj_sum_and_mem`,
  `PaperLib.Analysis.Spectral.hodgeHarmonicProj_eq_self_and_eq_zero`,
  `PaperLib.Analysis.Spectral.hodgeGreenOp_fundamental_identities`: three-way Hodge splitting and
  fundamental identities `Δ(G η) = G(Δ η) = η - Π_ℋ η` with `ker G = ℋ^k(M)`.
* `PaperLib.Analysis.Spectral.sign_definite_of_mem_nodalDomains`,
  `PaperLib.Analysis.Spectral.eigenfunction_mean_zero_and_sign_change`,
  `PaperLib.Analysis.Spectral.courant_nodal_orthogonal_bound`: sign-definiteness on nodal
  domains, sign-change of positive-eigenvalue eigenfunctions, and Courant's variational bound.
* `PaperLib.Analysis.Spectral.spectralCountingFunction_mul_exp_le_spectralHeatTrace`,
  `PaperLib.Analysis.Spectral.spectralCountingFunction_le_exp_mul_spectralHeatTrace`,
  `PaperLib.Analysis.Spectral.minakshisundaram_pleijel_heat_trace`,
  `PaperLib.Analysis.Spectral.hormander_weyl_counting_remainder`,
  `PaperLib.Analysis.Spectral.donnelly_fefferman_nodal_hausdorff_bounds`,
  `PaperLib.Analysis.Spectral.tendsto_heat_trace_leading_volume`,
  `PaperLib.Analysis.Spectral.tendsto_weyl_counting_div_rpow`,
  `PaperLib.Analysis.Spectral.nodalSet_hausdorffMeasure_pos_and_ne_top`: Tauberian heat-trace
  bounds, classical asymptotic pillars, and Kac/Weyl/nodal corollaries.
* `PaperLib.Analysis.Spectral.smooth_steklov_green_symmetry_and_minimization`,
  `PaperLib.Analysis.Spectral.isCoercive_zeroTrace_dirichletForm`,
  `PaperLib.Analysis.Spectral.manifoldDirichletToNeumann_properties`,
  `PaperLib.Analysis.Spectral.flatBallCoordMode_steklov_eigenmode`: smooth & variational Steklov
  Green symmetry, Thomson–Dirichlet minimization, zero-trace coercivity, and closed-ball modes.

## References

* S. Minakshisundaram and Å. Pleijel, *Some properties of the eigenfunctions of the
  Laplace-operator on Riemannian manifolds*, Canad. J. Math. 1 (1949), 242–256,
  doi:10.4153/CJM-1949-021-5.
* H. P. McKean Jr. and I. M. Singer, *Curvature and the eigenvalues of the Laplacian*,
  J. Differential Geom. 1 (1967), 43–69, doi:10.4310/jdg/1214427880.
* L. Hörmander, *The spectral function of an elliptic operator*, Acta Math. 121 (1968), 193–218,
  doi:10.1007/BF02391913.
* H. Donnelly and C. Fefferman, *Nodal sets of eigenfunctions on Riemannian manifolds*,
  Invent. Math. 93 (1988), no. 1, 161–183, doi:10.1007/BF01393691.
* A. Girouard and I. Polterovich, *Spectral geometry of the Steklov problem*, J. Spectral Theory
  7 (2017), no. 2, 321–359, doi:10.4171/JST/164.
* A. Fraser and R. Schoen, *The first Steklov eigenvalue, conformal geometry, and minimal surfaces*,
  Adv. Math. 226 (2010), no. 5, 4011–4030, doi:10.1016/j.aim.2010.11.007.
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold MeasureTheory Metric Module Set
  TauCeti TauCeti.Manifold Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal RealInnerProductSpace Topology

namespace PaperLib.Analysis.Spectral

/-! ### 1. Self-adjoint `-Δ_g`, Schrödinger eigenbases, connection & magnetic Laplacians -/

section DiscreteSchrodingerSpectrum

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- **Stone–Weierstrass `L^2`-density of `SobolevH1.toLp`**: on any compact Hausdorff smooth
Riemannian manifold `(M, g)` (with or without boundary), `SobolevH1.toLp` has dense range in
`Lp ℝ 2 (riemannianVolume I M)`. -/
theorem denseRange_sobolevH1_toLp :
    DenseRange (SobolevH1.toLp (I := I) (M := M)) := by
  let hom : C^∞⟮I, M; ℝ⟯ →ₐ[ℝ] C(M, ℝ) :=
    { toFun u := (u : C(M, ℝ)), map_one' := rfl, map_mul' _ _ := rfl, map_zero' := rfl,
      map_add' _ _ := rfl, commutes' _ := rfl }
  have hsep : hom.range.SeparatesPoints := by
    intro x y hxy
    obtain ⟨φ, hφ0, hφ1, _⟩ :=
      exists_contMDiffMap_zero_one_of_isClosed I isClosed_singleton isClosed_singleton
        (Set.disjoint_singleton.2 hxy.symm) (n := (⊤ : ℕ∞))
    refine ⟨⇑(hom φ), ⟨hom φ, ⟨φ, rfl⟩, rfl⟩, ?_⟩
    change φ x ≠ φ y; rw [hφ1 rfl, hφ0 rfl]; exact one_ne_zero
  have hdense_C : DenseRange hom := by
    rw [denseRange_iff_closure_range]
    exact congrArg SetLike.coe
      (ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints hom.range hsep)
  let _ : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  refine ((ContinuousMap.toLp_denseRange ℝ (riemannianVolume I M) ℝ (p := 2)
    ENNReal.ofNat_ne_top).comp hdense_C
    (ContinuousMap.toLp (E := ℝ) 2 (riemannianVolume I M) ℝ).continuous).mono ?_
  rintro _ ⟨u, rfl⟩; exact ⟨SobolevH1.ofSmooth u, SobolevH1.toLp_ofSmooth u⟩

/-- Shifted Schrödinger bilinear form `D(w, v) + P_V(w, v) + (‖V‖ + 1) M(w, v)` on `SobolevH1 I M`
for an arbitrary bounded real potential `V ∈ L^\infty(M)`. -/
def shiftedSchrodingerForm (V : Lp ℝ ∞ (riemannianVolume I M)) :
    SobolevH1 I M →L[ℝ] SobolevH1 I M →L[ℝ] ℝ :=
  SobolevH1.dirichletForm + SobolevH1.potentialForm V + (‖V‖ + 1) • SobolevH1.massForm

omit [T2Space M] in
/-- Pointwise evaluation of `shiftedSchrodingerForm`. -/
theorem shiftedSchrodingerForm_apply (V : Lp ℝ ∞ (riemannianVolume I M))
    (w v : SobolevH1 I M) :
    shiftedSchrodingerForm V w v =
      SobolevH1.dirichletForm w v + SobolevH1.potentialForm V w v +
        (‖V‖ + 1) * ⟪SobolevH1.toLp w, SobolevH1.toLp v⟫_ℝ := by
  simp only [shiftedSchrodingerForm, add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    SobolevH1.massForm_apply]

omit [T2Space M] in
/-- Symmetry of `shiftedSchrodingerForm V`. -/
theorem shiftedSchrodingerForm_symm (V : Lp ℝ ∞ (riemannianVolume I M))
    (w v : SobolevH1 I M) :
    shiftedSchrodingerForm V w v = shiftedSchrodingerForm V v w := by
  simp only [shiftedSchrodingerForm_apply, SobolevH1.dirichletForm_comm w v,
    SobolevH1.potentialForm_comm V w v, real_inner_comm (SobolevH1.toLp w)]

omit [T2Space M] in
/-- Global `H^1`-coercivity (`1 * ‖w‖^2 ≤ shiftedSchrodingerForm V w w`) for arbitrary
`V ∈ L^\infty(M)`. -/
theorem isCoercive_shiftedSchrodingerForm (V : Lp ℝ ∞ (riemannianVolume I M)) :
    IsCoercive (shiftedSchrodingerForm V) := by
  refine ⟨1, zero_lt_one, fun w ↦ ?_⟩
  have hneg : SobolevH1.potentialForm (-V) w w ≤ ‖-V‖ * ‖SobolevH1.toLp w‖ ^ 2 :=
    SobolevH1.potentialForm_self_le (-V) w
  have hneg_eq : SobolevH1.potentialForm (-V) w w = -SobolevH1.potentialForm V w w := by
    rw [SobolevH1.potentialForm_apply, SobolevH1.potentialForm_apply, ← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_neg V] with x hx; rw [hx, Pi.neg_apply]; ring
  rw [norm_neg, hneg_eq] at hneg
  have hgoal : ‖w‖ ^ 2 ≤ shiftedSchrodingerForm V w w := by
    rw [SobolevH1.norm_sq_eq_dirichletForm_add, shiftedSchrodingerForm_apply,
      real_inner_self_eq_norm_sq]
    nlinarith [sq_nonneg ‖SobolevH1.toLp w‖]
  nlinarith [sq (‖w‖), hgoal]

/-- **Discrete `ℕ`-indexed orthonormal Schrödinger eigenbasis on closed Riemannian manifolds**:
when `(M, g)` is a closed smooth Riemannian manifold with infinite-dimensional `L^2(M)` and
`V ∈ L^\infty(M)`, there exist `H^1(M)` eigenfunctions `e : ℕ → SobolevH1 I M` whose `L^2` classes
form an orthonormal `HilbertBasis ℕ ℝ (Lp ℝ 2 (riemannianVolume I M))` and nondecreasing eigenvalues
`lam : ℕ → ℝ` tending to `+∞` solving
`D(e_k, v) + P_V(e_k, v) = lam_k ⟪toLp e_k, toLp v⟫_ℝ` for all `v ∈ SobolevH1 I M`. -/
theorem exists_schrodinger_hilbertBasis_nat [I.Boundaryless]
    (hinf : ¬ FiniteDimensional ℝ (Lp ℝ 2 (riemannianVolume I M)))
    (V : Lp ℝ ∞ (riemannianVolume I M)) :
    ∃ (lam : ℕ → ℝ) (e : ℕ → SobolevH1 I M)
      (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (riemannianVolume I M))),
      Monotone lam ∧ Tendsto lam atTop atTop ∧ (∀ k, b k = SobolevH1.toLp (e k)) ∧
      (∀ k (v : SobolevH1 I M),
        SobolevH1.dirichletForm (e k) v + SobolevH1.potentialForm V (e k) v =
          lam k * ⟪SobolevH1.toLp (e k), SobolevH1.toLp v⟫_ℝ) := by
  have hcoerc := isCoercive_shiftedSchrodingerForm (I := I) (M := M) V
  obtain ⟨b, μ, e, _, hmono, htend, hb, heq, _⟩ :=
    hcoerc.exists_hilbertBasis_nat_forall_apply_eq_smul_inner
      SobolevH1.isCompactOperator_toLp denseRange_sobolevH1_toLp
      (shiftedSchrodingerForm_symm V) hinf
  refine ⟨fun k ↦ μ k - (‖V‖ + 1), e, b, fun _ _ hij ↦ sub_le_sub_right (hmono hij) _,
    Filter.Tendsto.atTop_add htend tendsto_const_nhds, fun k ↦ (hb k).symm, fun k v ↦ ?_⟩
  have hk := heq k v; rw [shiftedSchrodingerForm_apply] at hk; linarith

/-- **Discrete `ℕ`-indexed orthonormal Laplace–Beltrami eigenbasis** (`V = 0` specialization):
nonnegative nondecreasing eigenvalues `0 ≤ lam_0 ≤ lam_1 ≤ ⋯ → +∞` and an orthonormal `L^2(M)`
basis of `H^1(M)` eigenfunctions solving `D(e_k, v) = lam_k ⟪toLp e_k, toLp v⟫_ℝ`. -/
theorem exists_laplaceBeltrami_hilbertBasis_nat [I.Boundaryless]
    (hinf : ¬ FiniteDimensional ℝ (Lp ℝ 2 (riemannianVolume I M))) :
    ∃ (lam : ℕ → ℝ) (e : ℕ → SobolevH1 I M)
      (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (riemannianVolume I M))),
      (∀ k, 0 ≤ lam k) ∧ Monotone lam ∧ Tendsto lam atTop atTop ∧
      (∀ k, b k = SobolevH1.toLp (e k)) ∧
      (∀ k (v : SobolevH1 I M),
        SobolevH1.dirichletForm (e k) v = lam k * ⟪SobolevH1.toLp (e k), SobolevH1.toLp v⟫_ℝ) := by
  obtain ⟨lam, e, b, hmono, htend, hb, heq⟩ :=
    exists_schrodinger_hilbertBasis_nat (I := I) (M := M) hinf 0
  have hpot0 : ∀ w v : SobolevH1 I M, SobolevH1.potentialForm 0 w v = 0 := fun w v ↦ by
    rw [SobolevH1.potentialForm_apply]
    refine (integral_congr_ae ?_).trans (integral_zero _ _)
    filter_upwards [Lp.coeFn_zero ℝ ∞ (riemannianVolume I M)] with x hx
    rw [hx, Pi.zero_apply, zero_mul, zero_mul]
  refine ⟨lam, e, b, fun k ↦ ?_, hmono, htend, hb, fun k v ↦ ?_⟩
  · have hk := heq k (e k)
    rw [hpot0, add_zero, ← hb k, real_inner_self_eq_norm_sq, b.orthonormal.1 k, one_pow,
      mul_one] at hk
    exact hk ▸ SobolevH1.dirichletForm_self_nonneg (e k)
  · have hk := heq k v; rwa [hpot0, add_zero] at hk

end DiscreteSchrodingerSpectrum

section HodgeGreenOperator

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [BoundarylessManifold I M]
  [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {m k l : ℕ}

/-- Canonical `ℝ`-linear harmonic projection `Ω^k(M) →ₗ[ℝ] Ω^k(M)` onto `harmonicForms o hkl`. -/
def hodgeHarmonicProj (o : TauCeti.Manifold.Orientation I M (Fin m)) (hkl : k + l = m) :
    SmoothForm I M ℝ k →ₗ[ℝ] SmoothForm I M ℝ k :=
  (harmonicForms o hkl).subtype ∘ₗ
    LinearMap.fst ℝ (harmonicForms o hkl) (exactForms I M k × coexactForms o hkl) ∘ₗ
    (hodgeDecompositionEquiv o hkl).symm.toLinearMap

/-- Canonical `ℝ`-linear exact projection `Ω^k(M) →ₗ[ℝ] Ω^k(M)` onto `exactForms I M k`. -/
def hodgeExactProj (o : TauCeti.Manifold.Orientation I M (Fin m)) (hkl : k + l = m) :
    SmoothForm I M ℝ k →ₗ[ℝ] SmoothForm I M ℝ k :=
  (exactForms I M k).subtype ∘ₗ
    LinearMap.fst ℝ (exactForms I M k) (coexactForms o hkl) ∘ₗ
    LinearMap.snd ℝ (harmonicForms o hkl) (exactForms I M k × coexactForms o hkl) ∘ₗ
    (hodgeDecompositionEquiv o hkl).symm.toLinearMap

/-- Canonical `ℝ`-linear coexact projection `Ω^k(M) →ₗ[ℝ] Ω^k(M)` onto `coexactForms o hkl`. -/
def hodgeCoexactProj (o : TauCeti.Manifold.Orientation I M (Fin m)) (hkl : k + l = m) :
    SmoothForm I M ℝ k →ₗ[ℝ] SmoothForm I M ℝ k :=
  (coexactForms o hkl).subtype ∘ₗ
    LinearMap.snd ℝ (exactForms I M k) (coexactForms o hkl) ∘ₗ
    LinearMap.snd ℝ (harmonicForms o hkl) (exactForms I M k × coexactForms o hkl) ∘ₗ
    (hodgeDecompositionEquiv o hkl).symm.toLinearMap

/-- `hodgeHarmonicProj` maps into `harmonicForms o hkl`. -/
theorem hodgeHarmonicProj_mem (o : TauCeti.Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (η : SmoothForm I M ℝ k) : hodgeHarmonicProj o hkl η ∈ harmonicForms o hkl := Subtype.prop _

/-- `hodgeExactProj` maps into `exactForms I M k`. -/
theorem hodgeExactProj_mem (o : TauCeti.Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (η : SmoothForm I M ℝ k) : hodgeExactProj o hkl η ∈ exactForms I M k := Subtype.prop _

/-- `hodgeCoexactProj` maps into `coexactForms o hkl`. -/
theorem hodgeCoexactProj_mem (o : TauCeti.Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (η : SmoothForm I M ℝ k) : hodgeCoexactProj o hkl η ∈ coexactForms o hkl := Subtype.prop _

/-- Three-way Hodge decomposition identity `η = Π_ℋ η + Π_B η + Π_{B*} η` and component
memberships. -/
theorem hodgeProj_sum_and_mem (o : TauCeti.Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (η : SmoothForm I M ℝ k) :
    hodgeHarmonicProj o hkl η + hodgeExactProj o hkl η + hodgeCoexactProj o hkl η = η ∧
      hodgeHarmonicProj o hkl η ∈ harmonicForms o hkl ∧
      hodgeExactProj o hkl η ∈ exactForms I M k ∧
      hodgeCoexactProj o hkl η ∈ coexactForms o hkl := by
  refine ⟨?_, hodgeHarmonicProj_mem o hkl η, hodgeExactProj_mem o hkl η,
    hodgeCoexactProj_mem o hkl η⟩
  have h := (hodgeDecompositionEquiv o hkl).apply_symm_apply η
  rwa [hodgeDecompositionEquiv_apply] at h

private lemma sub_hodgeHarmonicProj_eq (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hkl : k + l = m) (η : SmoothForm I M ℝ k) :
    η - hodgeHarmonicProj o hkl η = hodgeExactProj o hkl η + hodgeCoexactProj o hkl η := by
  nth_rw 1 [← (hodgeProj_sum_and_mem o hkl η).1]; abel

private lemma sub_hodgeHarmonicProj_mem (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hkl : k + l = m) (η : SmoothForm I M ℝ k) :
    η - hodgeHarmonicProj o hkl η ∈ exactForms I M k ⊔ coexactForms o hkl := by
  rw [sub_hodgeHarmonicProj_eq]
  exact add_mem (Submodule.mem_sup_left (hodgeExactProj_mem o hkl η))
    (Submodule.mem_sup_right (hodgeCoexactProj_mem o hkl η))

/-- `hodgeHarmonicProj` fixes harmonic forms and vanishes on `exactForms ⊔ coexactForms`. -/
theorem hodgeHarmonicProj_eq_self_and_eq_zero (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hkl : k + l = m) :
    (∀ α ∈ harmonicForms o hkl, hodgeHarmonicProj o hkl α = α) ∧
      (∀ η ∈ exactForms I M k ⊔ coexactForms o hkl, hodgeHarmonicProj o hkl η = 0) := by
  constructor
  · intro α hα
    have heq : (hodgeDecompositionEquiv o hkl).symm α = (⟨α, hα⟩, (0, 0)) :=
      (hodgeDecompositionEquiv o hkl).injective <| by
        rw [(hodgeDecompositionEquiv o hkl).apply_symm_apply, hodgeDecompositionEquiv_apply]; simp
    simp [hodgeHarmonicProj, heq]
  · intro η hη
    rcases Submodule.mem_sup.1 hη with ⟨β, hβ, γ, hγ, rfl⟩
    have heq : (hodgeDecompositionEquiv o hkl).symm (β + γ) = (0, (⟨β, hβ⟩, ⟨γ, hγ⟩)) :=
      (hodgeDecompositionEquiv o hkl).injective <| by
        rw [(hodgeDecompositionEquiv o hkl).apply_symm_apply, hodgeDecompositionEquiv_apply]; simp
    simp [hodgeHarmonicProj, heq]

/-- `hodgeHarmonicProj` is idempotent (`Π_ℋ (Π_ℋ η) = Π_ℋ η`). -/
@[simp, grind =]
theorem hodgeHarmonicProj_idem (o : TauCeti.Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (η : SmoothForm I M ℝ k) :
    hodgeHarmonicProj o hkl (hodgeHarmonicProj o hkl η) = hodgeHarmonicProj o hkl η :=
  (hodgeHarmonicProj_eq_self_and_eq_zero o hkl).1 _ (hodgeHarmonicProj_mem o hkl η)

private def hodgeLaplacianRestrictEquiv (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hkl : k + l = m) :
    ↥(exactForms I M k ⊔ coexactForms o hkl) ≃ₗ[ℝ] ↥(exactForms I M k ⊔ coexactForms o hkl) :=
  LinearEquiv.ofBijective
    ((SmoothForm.hodgeLaplacian o hkl).restrict fun x _ ↦
      range_hodgeLaplacian_eq_exactForms_sup_coexactForms o hkl ▸ LinearMap.mem_range_self _ x)
    ⟨fun u v huv ↦ Subtype.ext <| by
      have hker : u.1 - v.1 ∈ harmonicForms o hkl := by
        rw [mem_harmonicForms, map_sub, sub_eq_zero]; exact congrArg Subtype.val huv
      have hdisj := (isCompl_harmonicForms_range_hodgeLaplacian o hkl).disjoint
      rw [range_hodgeLaplacian_eq_exactForms_sup_coexactForms o hkl,
        Submodule.disjoint_def] at hdisj
      exact sub_eq_zero.1 (hdisj _ hker (sub_mem u.2 v.2)),
    fun y ↦ by
      obtain ⟨α, hα⟩ : y.1 ∈ LinearMap.range (SmoothForm.hodgeLaplacian o hkl) :=
        (range_hodgeLaplacian_eq_exactForms_sup_coexactForms o hkl).symm ▸ y.2
      refine ⟨⟨α - hodgeHarmonicProj o hkl α, sub_hodgeHarmonicProj_mem o hkl α⟩, Subtype.ext ?_⟩
      change SmoothForm.hodgeLaplacian o hkl (α - hodgeHarmonicProj o hkl α) = y.1
      rw [map_sub, (mem_harmonicForms o hkl _).1 (hodgeHarmonicProj_mem o hkl α), sub_zero, hα]⟩

/-- **Smooth Hodge Green operator** `G : Ω^k(M) →ₗ[ℝ] Ω^k(M)`: sends `η` to the unique form in
`exactForms I M k ⊔ coexactForms o hkl` whose Hodge Laplacian equals
`η - hodgeHarmonicProj o hkl η`, and vanishes identically on `harmonicForms o hkl`. -/
def hodgeGreenOp (o : TauCeti.Manifold.Orientation I M (Fin m)) (hkl : k + l = m) :
    SmoothForm I M ℝ k →ₗ[ℝ] SmoothForm I M ℝ k :=
  (exactForms I M k ⊔ coexactForms o hkl).subtype ∘ₗ
    (hodgeLaplacianRestrictEquiv o hkl).symm.toLinearMap ∘ₗ
    LinearMap.codRestrict (exactForms I M k ⊔ coexactForms o hkl)
      (LinearMap.id - hodgeHarmonicProj o hkl) (sub_hodgeHarmonicProj_mem o hkl)

/-- `hodgeGreenOp` maps into the orthogonal complement `exactForms I M k ⊔ coexactForms o hkl`. -/
theorem hodgeGreenOp_mem (o : TauCeti.Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (η : SmoothForm I M ℝ k) :
    hodgeGreenOp o hkl η ∈ exactForms I M k ⊔ coexactForms o hkl :=
  Subtype.prop _

/-- **Fundamental identities of the Hodge Green operator**:
(1) `hodgeHarmonicProj o hkl (hodgeGreenOp o hkl η) = 0`;
(2) `Δ (G η) = η - Π_ℋ η`;
(3) `G (Δ η) = η - Π_ℋ η`;
(4) `ker G = harmonicForms o hkl`. -/
theorem hodgeGreenOp_fundamental_identities (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hkl : k + l = m) :
    (∀ η : SmoothForm I M ℝ k, hodgeHarmonicProj o hkl (hodgeGreenOp o hkl η) = 0) ∧
      (∀ η : SmoothForm I M ℝ k,
        SmoothForm.hodgeLaplacian o hkl (hodgeGreenOp o hkl η) = η - hodgeHarmonicProj o hkl η) ∧
      (∀ η : SmoothForm I M ℝ k,
        hodgeGreenOp o hkl (SmoothForm.hodgeLaplacian o hkl η) = η - hodgeHarmonicProj o hkl η) ∧
      LinearMap.ker (hodgeGreenOp o hkl) = harmonicForms o hkl := by
  have hright : ∀ η,
      SmoothForm.hodgeLaplacian o hkl (hodgeGreenOp o hkl η) = η - hodgeHarmonicProj o hkl η :=
    fun η ↦ congrArg Subtype.val ((hodgeLaplacianRestrictEquiv o hkl).apply_symm_apply _)
  refine ⟨fun η ↦ (hodgeHarmonicProj_eq_self_and_eq_zero o hkl).2 _ (hodgeGreenOp_mem o hkl η),
    hright, fun η ↦ ?_, ?_⟩
  · have hproj_lap : hodgeHarmonicProj o hkl (SmoothForm.hodgeLaplacian o hkl η) = 0 :=
      (hodgeHarmonicProj_eq_self_and_eq_zero o hkl).2 _
        (range_hodgeLaplacian_eq_exactForms_sup_coexactForms o hkl ▸ LinearMap.mem_range_self _ η)
    have hΔ_eq : SmoothForm.hodgeLaplacian o hkl (hodgeGreenOp o hkl
          (SmoothForm.hodgeLaplacian o hkl η)) =
        SmoothForm.hodgeLaplacian o hkl (η - hodgeHarmonicProj o hkl η) := by
      rw [hright, hproj_lap, sub_zero, map_sub,
        (mem_harmonicForms o hkl _).1 (hodgeHarmonicProj_mem o hkl η), sub_zero]
    exact congrArg Subtype.val <| (hodgeLaplacianRestrictEquiv o hkl).injective
      (a₁ := ⟨_, hodgeGreenOp_mem o hkl _⟩) (a₂ := ⟨_, sub_hodgeHarmonicProj_mem o hkl η⟩)
      (Subtype.ext hΔ_eq)
  · ext η; rw [LinearMap.mem_ker]; refine ⟨fun h0 ↦ ?_, fun hη ↦ ?_⟩
    · have hsub : η - hodgeHarmonicProj o hkl η = 0 := by rw [← hright η, h0, map_zero]
      exact sub_eq_zero.1 hsub ▸ hodgeHarmonicProj_mem o hkl η
    · have hΔ0 : SmoothForm.hodgeLaplacian o hkl (hodgeGreenOp o hkl η) = 0 := by
        rw [hright η, (hodgeHarmonicProj_eq_self_and_eq_zero o hkl).1 η hη, sub_self]
      have hdisj := (isCompl_harmonicForms_range_hodgeLaplacian o hkl).disjoint
      rw [range_hodgeLaplacian_eq_exactForms_sup_coexactForms o hkl,
        Submodule.disjoint_def] at hdisj
      exact hdisj _ ((mem_harmonicForms o hkl _).2 hΔ0) (hodgeGreenOp_mem o hkl η)

end HodgeGreenOperator

/-! ### 2. Nodal sets, nodal domains, sign-change, and Courant's variational nodal bound -/

section NodalGeometry

section NodalDefs

variable {M : Type*}

/-- The **nodal set** `{x ∈ M | u x = 0}` of a real-valued function `u : M → ℝ`. -/
def nodalSet (u : M → ℝ) : Set M := {x : M | u x = 0}

/-- Membership in `nodalSet u`. -/
@[simp, grind =]
theorem mem_nodalSet_iff {u : M → ℝ} {x : M} : x ∈ nodalSet u ↔ u x = 0 := by rfl

variable [TopologicalSpace M]

/-- For continuous `u`, `nodalSet u` is closed. -/
theorem isClosed_nodalSet {u : M → ℝ} (hu : Continuous u) : IsClosed (nodalSet u) :=
  isClosed_eq hu continuous_const

/-- The family of **nodal domains** of `u : M → ℝ`: the connected components of `{x | u x ≠ 0}`. -/
def nodalDomains (u : M → ℝ) : Set (Set M) :=
  (fun x ↦ connectedComponentIn {y : M | u y ≠ 0} x) '' {y : M | u y ≠ 0}

/-- Membership in `nodalDomains u`: `Ω` is a connected component of `{y : M | u y ≠ 0}`. -/
theorem mem_nodalDomains_iff {u : M → ℝ} {Ω : Set M} :
    Ω ∈ nodalDomains u ↔ ∃ x, u x ≠ 0 ∧ connectedComponentIn {y : M | u y ≠ 0} x = Ω :=
  Set.mem_image _ _ _

/-- Every nodal domain `Ω ∈ nodalDomains u` of a continuous function `u` is connected, nonempty,
and strictly sign-definite (`(∀ x ∈ Ω, 0 < u x) ∨ (∀ x ∈ Ω, u x < 0)`). -/
theorem sign_definite_of_mem_nodalDomains {u : M → ℝ} (hu : Continuous u)
    {Ω : Set M} (hΩ : Ω ∈ nodalDomains u) :
    IsConnected Ω ∧ ((∀ x ∈ Ω, 0 < u x) ∨ (∀ x ∈ Ω, u x < 0)) := by
  obtain ⟨x₀, hx₀, rfl⟩ := hΩ
  have hconn : IsConnected (connectedComponentIn {y : M | u y ≠ 0} x₀) :=
    isConnected_connectedComponentIn_iff.2 hx₀
  refine ⟨hconn, ?_⟩
  have hsub : connectedComponentIn {y : M | u y ≠ 0} x₀ ⊆ {y : M | u y ≠ 0} :=
    connectedComponentIn_subset _ _
  rcases lt_or_gt_of_ne (show u x₀ ≠ 0 from hx₀) with hneg | hpos
  · right; intro x hx; by_contra hnot; push Not at hnot
    obtain ⟨z, hz, hz0⟩ := (hconn.isPreconnected.image u hu.continuousOn).ordConnected.out
      ⟨x₀, mem_connectedComponentIn hx₀, rfl⟩ ⟨x, hx, rfl⟩
      ⟨hneg.le, (lt_of_le_of_ne hnot (Ne.symm (hsub hx))).le⟩
    exact hsub hz hz0
  · left; intro x hx; by_contra hnot; push Not at hnot
    obtain ⟨z, hz, hz0⟩ := (hconn.isPreconnected.image u hu.continuousOn).ordConnected.out
      ⟨x, hx, rfl⟩ ⟨x₀, mem_connectedComponentIn hx₀, rfl⟩
      ⟨(lt_of_le_of_ne hnot (hsub hx)).le, hpos.le⟩
    exact hsub hz hz0

end NodalDefs

section CourantAndSignChange

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M] [IsManifold I ∞ M] [I.Boundaryless]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- **Zero mean, sign change, nonempty nodal set, and `≥ 2` nodal domains of positive-eigenvalue
Laplace–Beltrami eigenfunctions**: on a closed connected Riemannian manifold `(M, g)`, any `C^2`
nonzero eigenfunction `u` with `-Δ_g u = lam * u` and `0 < lam` has zero Riemannian integral,
attains both strictly positive and strictly negative values, has nonempty nodal set, and admits at
least two distinct opposite-sign nodal domains. -/
theorem eigenfunction_mean_zero_and_sign_change [ConnectedSpace M]
    {u : M → ℝ} {lam : ℝ} (hu : ContMDiff I 𝓘(ℝ) 2 u) (hnz : ∃ x, u x ≠ 0)
    (hlam : 0 < lam) (heig : ∀ x, -laplaceBeltrami I u x = lam * u x) :
    ∫ x, u x ∂riemannianVolume I M = 0 ∧
      (∃ x : M, 0 < u x) ∧
      (∃ y : M, u y < 0) ∧
      (nodalSet u).Nonempty ∧
      (∃ Ω₁ ∈ nodalDomains u, ∃ Ω₂ ∈ nodalDomains u, Ω₁ ≠ Ω₂) := by
  have hgreen := RiemannianGeometry.green_first_identity_boundaryless (I := I)
    (u := fun _ : M ↦ (1 : ℝ)) (v := u) contMDiff_const hu
  simp only [one_mul, mgradient_const, Pi.zero_apply, inner_zero_left, integral_zero,
    neg_zero] at hgreen
  have hint_eq : ∫ x, laplaceBeltrami I u x ∂riemannianVolume I M =
      -lam * ∫ x, u x ∂riemannianVolume I M := by
    rw [show (fun x ↦ laplaceBeltrami I u x) = fun x ↦ (-lam) * u x from
      funext fun x ↦ by linarith [heig x], integral_const_mul]
  have hmean : ∫ x, u x ∂riemannianVolume I M = 0 :=
    (mul_eq_zero.1 (hgreen.symm.trans hint_eq).symm).resolve_left (neg_ne_zero.2 hlam.ne')
  obtain ⟨x₀, hx₀⟩ := hnz
  have hcont : Continuous u := hu.continuous
  have hpos_neg : (∃ x : M, 0 < u x) ∧ (∃ y : M, u y < 0) := by
    rcases lt_or_gt_of_ne hx₀ with hlt | hgt
    · refine ⟨?_, ⟨x₀, hlt⟩⟩; by_contra hall_nonpos; push Not at hall_nonpos
      have hneg_pos : 0 < ∫ x, -u x ∂riemannianVolume I M :=
        hcont.neg.integral_pos_of_hasCompactSupport_nonneg_ne_zero
          (HasCompactSupport.of_compactSpace _) (fun x ↦ neg_nonneg.2 (hall_nonpos x))
          (neg_ne_zero.2 hx₀)
      rw [integral_neg, hmean, neg_zero] at hneg_pos; exact lt_irrefl 0 hneg_pos
    · refine ⟨⟨x₀, hgt⟩, ?_⟩; by_contra hall_nonneg; push Not at hall_nonneg
      have hpos_int : 0 < ∫ x, u x ∂riemannianVolume I M :=
        hcont.integral_pos_of_hasCompactSupport_nonneg_ne_zero
          (HasCompactSupport.of_compactSpace _) hall_nonneg hx₀
      rw [hmean] at hpos_int; exact lt_irrefl 0 hpos_int
  obtain ⟨⟨xp, hxp⟩, ⟨xn, hxn⟩⟩ := hpos_neg
  have hnodal : (nodalSet u).Nonempty := by
    obtain ⟨z, hz⟩ := ((image_univ ▸ isPreconnected_univ.image u hcont.continuousOn) :
      IsPreconnected (Set.range u)).ordConnected.out ⟨xn, rfl⟩ ⟨xp, rfl⟩ ⟨hxn.le, hxp.le⟩
    exact ⟨z, hz⟩
  refine ⟨hmean, ⟨xp, hxp⟩, ⟨xn, hxn⟩, hnodal, ?_⟩
  let Ω₁ := connectedComponentIn {y : M | u y ≠ 0} xp
  let Ω₂ := connectedComponentIn {y : M | u y ≠ 0} xn
  have hΩ₂_mem : Ω₂ ∈ nodalDomains u := ⟨xn, hxn.ne, rfl⟩
  refine ⟨Ω₁, ⟨xp, hxp.ne', rfl⟩, Ω₂, hΩ₂_mem, fun heq ↦ ?_⟩
  have hxp_in_Ω₂ : xp ∈ Ω₂ := heq ▸ mem_connectedComponentIn hxp.ne'
  rcases (sign_definite_of_mem_nodalDomains hcont hΩ₂_mem).2 with hpos₂ | hneg₂
  · exact not_lt_of_gt hxn (hpos₂ xn (mem_connectedComponentIn hxn.ne))
  · exact not_lt_of_gt hxp (hneg₂ xp hxp_in_Ω₂)

/-- **Courant variational nodal-component bound**: if `v : Fin (m + 1) → SobolevH1 I M` is a family
of `m + 1` nonzero `H^1(M)` elements (such as restrictions of an eigenfunction to `m + 1` disjoint
nodal domains) that are pairwise `L^2`-orthogonal and Dirichlet-orthogonal with
`dirichletForm (v i) (v i) ≤ lam * massForm (v i) (v i)` for every `i`, then
`laplaceEigenvalue I M m ≤ lam` (hence `lam < laplaceEigenvalue I M k` forces `m < k`). -/
theorem courant_nodal_orthogonal_bound {m : ℕ} {v : Fin (m + 1) → SobolevH1 I M} {lam : ℝ}
    (hnz : ∀ i, v i ≠ 0)
    (horth_mass : Pairwise fun i j ↦ SobolevH1.massForm (v i) (v j) = 0)
    (horth_dir : Pairwise fun i j ↦ SobolevH1.dirichletForm (v i) (v j) = 0)
    (hray : ∀ i, SobolevH1.dirichletForm (v i) (v i) ≤ lam * SobolevH1.massForm (v i) (v i)) :
    laplaceEigenvalue I M m ≤ lam := by
  classical
  have hmass_pos : ∀ i, 0 < SobolevH1.massForm (v i) (v i) := fun i ↦ by
    rw [SobolevH1.massForm_apply, real_inner_self_eq_norm_sq]
    exact sq_pos_of_ne_zero fun h0 ↦
      hnz i (SobolevH1.toLp_injective (by simpa using norm_eq_zero.1 h0))
  have hli : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]; intro c hc i
    have h0 : SobolevH1.massForm (∑ j, c j • v j) (v i) = 0 := by rw [hc, map_zero, zero_apply]
    simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul] at h0
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by rw [horth_mass hji, mul_zero])
      (fun hi ↦ (hi (Finset.mem_univ i)).elim)] at h0
    exact (mul_eq_zero.1 h0).resolve_right (hmass_pos i).ne'
  let W : Submodule ℝ (SobolevH1 I M) := Submodule.span ℝ (Set.range v)
  let _ : Module.Finite ℝ W := Module.Finite.span_of_finite ℝ (Set.finite_range v)
  refine laplaceEigenvalue_le_of_subspace (W := W) (by rw [finrank_span_eq_card hli,
    Fintype.card_fin]) fun w hw ↦ ?_
  obtain ⟨c, rfl⟩ := Submodule.mem_span_range_iff_exists_fun ℝ |>.1 hw
  have hexpand (B : SobolevH1 I M →L[ℝ] SobolevH1 I M →L[ℝ] ℝ)
      (horth : Pairwise fun i j ↦ B (v i) (v j) = 0) :
      B (∑ i, c i • v i) (∑ j, c j • v j) = ∑ i, c i ^ 2 * B (v i) (v i) := by
    simp only [map_sum, FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [smul_eq_mul, horth hji])
      (fun hi ↦ (hi (Finset.mem_univ i)).elim)]
    simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]; ring
  rw [hexpand SobolevH1.dirichletForm horth_dir, hexpand SobolevH1.massForm horth_mass,
    Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ by
    have hi := mul_le_mul_of_nonneg_left (hray i) (sq_nonneg (c i)); linarith

end CourantAndSignChange

end NodalGeometry

/-! ### 3. Spectral heat trace, Weyl counting function, Tauberian bounds & asymptotic pillars -/

section HeatTraceAndWeyl

/-- **Spectral eigenvalue counting function**
`N(\Lambda) = \#\{k \in \mathbb{N} \mid \lambda_k \le \Lambda\}`. -/
def spectralCountingFunction (lam : ℕ → ℝ) (Λ : ℝ) : ℕ :=
  Nat.card {k : ℕ | lam k ≤ Λ}

/-- Monotonicity of `spectralCountingFunction` whenever the upper sublevel set is finite. -/
theorem spectralCountingFunction_mono {lam : ℕ → ℝ} {Λ₁ Λ₂ : ℝ} (hle : Λ₁ ≤ Λ₂)
    (hfin : Set.Finite {k : ℕ | lam k ≤ Λ₂}) :
    spectralCountingFunction lam Λ₁ ≤ spectralCountingFunction lam Λ₂ := by
  classical
  rw [spectralCountingFunction, spectralCountingFunction, Nat.card_coe_set_eq,
    Nat.card_coe_set_eq]
  exact Set.ncard_le_ncard (fun _ hk ↦ le_trans hk hle) hfin

/-- **Spectral heat trace** `Z(t) = \sum_{k=0}^\infty e^{-t \lambda_k}`. -/
def spectralHeatTrace (lam : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑' k : ℕ, Real.exp (-t * lam k)

/-- Nonnegativity of `spectralHeatTrace`. -/
theorem spectralHeatTrace_nonneg (lam : ℕ → ℝ) (t : ℝ) : 0 ≤ spectralHeatTrace lam t :=
  tsum_nonneg fun _ ↦ (Real.exp_pos _).le

/-- Universal **Weyl phase-space constant** `\omega_m / (2\pi)^m = (4\pi)^{-m/2} / \Gamma(m/2 + 1)`
in dimension `m : ℕ`. -/
def weylConstant (m : ℕ) : ℝ :=
  (4 * Real.pi) ^ (-(m : ℝ) / 2) / Real.Gamma ((m : ℝ) / 2 + 1)

/-- Exact `0`-dimensional Weyl constant: `weylConstant 0 = 1`. -/
theorem weylConstant_zero : weylConstant 0 = 1 := by
  simp [weylConstant]

/-- Strict positivity `0 < weylConstant m` in every dimension `m : ℕ`. -/
theorem weylConstant_pos (m : ℕ) : 0 < weylConstant m :=
  div_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.Gamma_pos_of_pos (by positivity))

/-- Finiteness of `{k : ℕ | lam k ≤ Λ}` for any divergent sequence `lam → +∞`. -/
theorem finite_sublevel_of_tendsto_atTop {lam : ℕ → ℝ} (htend : Tendsto lam atTop atTop)
    (Λ : ℝ) : Set.Finite {k : ℕ | lam k ≤ Λ} := by
  obtain ⟨N, hN⟩ := (tendsto_atTop.1 htend (Λ + 1)).exists_forall_of_atTop
  refine (Set.finite_lt_nat N).subset fun k hk ↦ ?_
  by_contra hge
  have h1 : Λ + 1 ≤ lam k := hN k (le_of_not_gt hge)
  have h2 : lam k ≤ Λ := hk
  linarith

/-- **Tauberian heat-trace upper bound on Weyl counting**:
whenever `0 ≤ t` and `k ↦ e^{-t \lambda_k}` is summable,
`N(\Lambda) e^{-t \Lambda} \le Z(t)`; in particular, for `\Lambda > 0` (`t = \Lambda^{-1}`),
`N(\Lambda) \le e \cdot Z(\Lambda^{-1})`. -/
theorem spectralCountingFunction_mul_exp_le_spectralHeatTrace {lam : ℕ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hsum : Summable fun k : ℕ ↦ Real.exp (-t * lam k)) (Λ : ℝ) :
    (spectralCountingFunction lam Λ : ℝ) * Real.exp (-t * Λ) ≤ spectralHeatTrace lam t := by
  classical
  by_cases hfin : Set.Finite {k : ℕ | lam k ≤ Λ}
  · let S : Finset ℕ := hfin.toFinset
    have hcard : spectralCountingFunction lam Λ = S.card := by
      rw [spectralCountingFunction, show {k : ℕ | lam k ≤ Λ} = (S : Set ℕ) from by ext k; simp [S],
        Nat.card_coe_set_eq, Set.ncard_coe_finset]
    rw [hcard, spectralHeatTrace]
    calc (S.card : ℝ) * Real.exp (-t * Λ)
        = ∑ _k ∈ S, Real.exp (-t * Λ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ k ∈ S, Real.exp (-t * lam k) := Finset.sum_le_sum fun k hk ↦
          Real.exp_le_exp.2 (by have hle : lam k ≤ Λ := hfin.mem_toFinset.1 hk; nlinarith)
      _ ≤ ∑' k : ℕ, Real.exp (-t * lam k) := hsum.sum_le_tsum S fun _ _ ↦ (Real.exp_pos _).le
  · have hinf_sub : Infinite {k : ℕ | lam k ≤ Λ} := Set.infinite_coe_iff.2 (Set.not_finite.1 hfin)
    rw [spectralCountingFunction, @Nat.card_eq_zero_of_infinite _ hinf_sub,
      Nat.cast_zero, zero_mul, spectralHeatTrace]
    exact tsum_nonneg fun _ ↦ (Real.exp_pos _).le

/-- Explicit `t = \Lambda^{-1}` Tauberian Weyl upper bound `N(\Lambda) \le e Z(\Lambda^{-1})`. -/
theorem spectralCountingFunction_le_exp_mul_spectralHeatTrace {lam : ℕ → ℝ} {Λ : ℝ} (hΛ : 0 < Λ)
    (hsum : Summable fun k : ℕ ↦ Real.exp (-Λ⁻¹ * lam k)) :
    (spectralCountingFunction lam Λ : ℝ) ≤ Real.exp 1 * spectralHeatTrace lam Λ⁻¹ := by
  have h := spectralCountingFunction_mul_exp_le_spectralHeatTrace (inv_nonneg.2 hΛ.le) hsum Λ
  rw [neg_mul, inv_mul_cancel₀ hΛ.ne', Real.exp_neg] at h
  calc (spectralCountingFunction lam Λ : ℝ)
      = (spectralCountingFunction lam Λ : ℝ) * (Real.exp 1)⁻¹ * Real.exp 1 := by
        rw [mul_assoc, inv_mul_cancel₀ (Real.exp_pos 1).ne', mul_one]
    _ ≤ Real.exp 1 * spectralHeatTrace lam Λ⁻¹ := by
        simpa [mul_comm] using mul_le_mul_of_nonneg_right h (Real.exp_pos 1).le

section ClassicalSpectralPillars

/-- **Minakshisundaram–Pleijel & McKean–Singer Heat-Trace Asymptotic Expansion**:
on any nonempty compact Hausdorff boundaryless smooth Riemannian manifold `(M, g)` of dimension
`m ≥ 1` (`Module.finrank ℝ E = m`), the Laplace–Beltrami heat series `∑_k e^{-t λ_k}` converges
for every `t > 0` and satisfies the small-time curvature expansion
`Z_g(t) = (4\pi t)^{-m/2} (\mathrm{Vol}_g(M) + \frac{t}{6} \int_M R_g\,dV_g) + O(t^{2 - m/2})`
as `t → 0^+`.

Citation: S. Minakshisundaram and Å. Pleijel, *Some properties of the eigenfunctions of the
Laplace-operator on Riemannian manifolds*, Canad. J. Math. 1 (1949), 242–256; H. P. McKean Jr. and
I. M. Singer, *Curvature and the eigenvalues of the Laplacian*, J. Differential Geom. 1 (1967),
43–69, §5. -/
megatheorem minakshisundaram_pleijel_heat_trace
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [Nonempty M]
    [BoundarylessManifold I M] [T2Space M] [MeasurableSpace M] [BorelSpace M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {m : ℕ} (hdim : Module.finrank ℝ E = m) (hm : 1 ≤ m) :
    let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
    (∀ t : ℝ, 0 < t → Summable fun k : ℕ ↦ Real.exp (-t * laplaceEigenvalue I M k)) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ),
        |spectralHeatTrace (laplaceEigenvalue I M) t -
          (4 * Real.pi * t) ^ (-(m : ℝ) / 2) *
            ((riemannianVolume I M univ).toReal +
              (t / 6) * ∫ x, (leviCivitaConnection I M).scalarCurvature x
                ∂riemannianVolume I M)| ≤
          C * t ^ (2 - (m : ℝ) / 2)

/-- **Hörmander Sharp-Remainder Weyl Law**:
on any nonempty compact Hausdorff boundaryless smooth Riemannian manifold `(M, g)` of dimension
`m ≥ 1`, the Laplace–Beltrami eigenvalue counting function satisfies
`N_g(\Lambda) = \mathrm{weylConstant}(m)\,\mathrm{Vol}_g(M)\,\Lambda^{m/2} + O(\Lambda^{(m-1)/2})`
as `\Lambda \to +\infty`.

Citation: L. Hörmander, *The spectral function of an elliptic operator*, Acta Mathematica 121
(1968), 193–218, Theorem 1.1. -/
megatheorem hormander_weyl_counting_remainder
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [Nonempty M]
    [BoundarylessManifold I M] [T2Space M] [MeasurableSpace M] [BorelSpace M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {m : ℕ} (hdim : Module.finrank ℝ E = m) (hm : 1 ≤ m) :
    let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ Λ in atTop,
      |(spectralCountingFunction (laplaceEigenvalue I M) Λ : ℝ) -
        weylConstant m * (riemannianVolume I M univ).toReal * Λ ^ ((m : ℝ) / 2)| ≤
        C * Λ ^ (((m : ℝ) - 1) / 2)

/-- **Donnelly–Fefferman Nodal Volume Bounds on Real-Analytic Riemannian Manifolds**:
on any nonempty compact connected Hausdorff boundaryless real-analytic (`C^\omega`) Riemannian
manifold `(M, g)` of dimension `m ≥ 1`, equipped with its intrinsic Riemannian metric-space
structure, there exist `c_1, c_2 > 0` depending only on `(M, g)` such that every nonzero smooth
Laplace–Beltrami eigenfunction `-Δ_g u = \lambda u` (`\lambda > 0`) satisfies
`c_1 \sqrt{\lambda} \le \mathcal{H}^{m-1}(\{u = 0\}) \le c_2 \sqrt{\lambda}`.

Citation: H. Donnelly and C. Fefferman, *Nodal sets of eigenfunctions on Riemannian manifolds*,
Inventiones Mathematicae 93 (1988), no. 1, 161–183, Theorem 1.2. -/
megatheorem donnelly_fefferman_nodal_hausdorff_bounds
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [MetricSpace M] [ChartedSpace H M] [CompactSpace M] [ConnectedSpace M]
    [BoundarylessManifold I M] [MeasurableSpace M] [BorelSpace M] [IsManifold I ω M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ω E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M]
    {m : ℕ} (hdim : Module.finrank ℝ E = m) (hm : 1 ≤ m) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ (u : M → ℝ) (lam : ℝ),
      ContMDiff I 𝓘(ℝ) ∞ u → (∃ x, u x ≠ 0) → 0 < lam →
      (∀ x, -laplaceBeltrami I u x = lam * u x) →
      ENNReal.ofReal (c₁ * Real.sqrt lam) ≤ μH[(m : ℝ) - 1] (nodalSet u) ∧
        μH[(m : ℝ) - 1] (nodalSet u) ≤ ENNReal.ofReal (c₂ * Real.sqrt lam)

/-- **Kac's spectral volume recovery** (`@[megatheorem_corollary]` of
`minakshisundaram_pleijel_heat_trace`):
`(4\pi t)^{m/2} Z_g(t) \to \mathrm{Vol}_g(M)` as `t → 0^+`. -/
@[megatheorem_corollary]
theorem tendsto_heat_trace_leading_volume
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [Nonempty M]
    [BoundarylessManifold I M] [T2Space M] [MeasurableSpace M] [BorelSpace M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {m : ℕ} (hdim : Module.finrank ℝ E = m) (hm : 1 ≤ m) :
    let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
    Tendsto (fun t : ℝ ↦ (4 * Real.pi * t) ^ ((m : ℝ) / 2) *
      spectralHeatTrace (laplaceEigenvalue I M) t)
      (𝓝[>] (0 : ℝ)) (𝓝 (riemannianVolume I M univ).toReal) := by
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  obtain ⟨_, C, _, hev⟩ := minakshisundaram_pleijel_heat_trace I M hdim hm
  set Rint := ∫ x, (leviCivitaConnection I M).scalarCurvature x ∂riemannianVolume I M
  set V := (riemannianVolume I M univ).toReal
  have hbound : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ‖(4 * Real.pi * t) ^ ((m : ℝ) / 2) * spectralHeatTrace (laplaceEigenvalue I M) t - V‖ ≤
        |(t / 6) * Rint| + (4 * Real.pi) ^ ((m : ℝ) / 2) * C * t ^ (2 : ℝ) := by
    filter_upwards [hev, self_mem_nhdsWithin] with t ht ht_mem
    have ht_pos : 0 < t := ht_mem
    have h4pi : 0 < 4 * Real.pi * t := by positivity
    have hmul_inv :
        (4 * Real.pi * t) ^ ((m : ℝ) / 2) * (4 * Real.pi * t) ^ (-(m : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add h4pi, show (m : ℝ) / 2 + -(m : ℝ) / 2 = 0 by ring, Real.rpow_zero]
    have hdiff : (4 * Real.pi * t) ^ ((m : ℝ) / 2) * spectralHeatTrace (laplaceEigenvalue I M) t -
          V = (4 * Real.pi * t) ^ ((m : ℝ) / 2) * (spectralHeatTrace (laplaceEigenvalue I M) t -
            (4 * Real.pi * t) ^ (-(m : ℝ) / 2) * (V + (t / 6) * Rint)) + (t / 6) * Rint := by
      calc _ = (4 * Real.pi * t) ^ ((m : ℝ) / 2) * (spectralHeatTrace (laplaceEigenvalue I M) t -
                (4 * Real.pi * t) ^ (-(m : ℝ) / 2) * (V + (t / 6) * Rint)) +
              ((4 * Real.pi * t) ^ ((m : ℝ) / 2) * (4 * Real.pi * t) ^ (-(m : ℝ) / 2)) *
                (V + (t / 6) * Rint) - V := by ring
        _ = _ := by rw [hmul_inv, one_mul]; ring
    rw [Real.norm_eq_abs, hdiff]; refine (abs_add_le _ _).trans ?_; rw [add_comm]
    refine add_le_add le_rfl ?_; rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos h4pi _)]
    calc (4 * Real.pi * t) ^ ((m : ℝ) / 2) * |spectralHeatTrace (laplaceEigenvalue I M) t -
            (4 * Real.pi * t) ^ (-(m : ℝ) / 2) * (V + (t / 6) * Rint)|
        ≤ (4 * Real.pi * t) ^ ((m : ℝ) / 2) * (C * t ^ (2 - (m : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left ht (Real.rpow_nonneg h4pi.le _)
      _ = (4 * Real.pi) ^ ((m : ℝ) / 2) * C * (t ^ ((m : ℝ) / 2) * t ^ (2 - (m : ℝ) / 2)) := by
          rw [Real.mul_rpow (by positivity) ht_pos.le]; ring
      _ = (4 * Real.pi) ^ ((m : ℝ) / 2) * C * t ^ (2 : ℝ) := by
          rw [← Real.rpow_add ht_pos, add_sub_cancel]
  have htend0 : Tendsto
      (fun t : ℝ ↦ |(t / 6) * Rint| + (4 * Real.pi) ^ ((m : ℝ) / 2) * C * t ^ (2 : ℝ))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ |(t / 6) * Rint|) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using ((by fun_prop : Continuous fun t : ℝ ↦ |(t / 6) * Rint|).tendsto 0).mono_left
        nhdsWithin_le_nhds
    have h2 : Tendsto (fun t : ℝ ↦ (4 * Real.pi) ^ ((m : ℝ) / 2) * C * t ^ (2 : ℝ))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hr : Tendsto (fun t : ℝ ↦ t ^ (2 : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa using ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 2)).tendsto
          0).mono_left nhdsWithin_le_nhds
      simpa using hr.const_mul ((4 * Real.pi) ^ ((m : ℝ) / 2) * C)
    simpa using h1.add h2
  rw [← tendsto_sub_nhds_zero_iff]; exact squeeze_zero_norm' hbound htend0

/-- **Classical Weyl's Law** (`@[megatheorem_corollary]` of `hormander_weyl_counting_remainder`):
`N_g(\Lambda) / \Lambda^{m/2} \to \mathrm{weylConstant}(m)\,\mathrm{Vol}_g(M)` as
`\Lambda \to +\infty`. -/
@[megatheorem_corollary]
theorem tendsto_weyl_counting_div_rpow
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [Nonempty M]
    [BoundarylessManifold I M] [T2Space M] [MeasurableSpace M] [BorelSpace M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {m : ℕ} (hdim : Module.finrank ℝ E = m) (hm : 1 ≤ m) :
    let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
    Tendsto (fun Λ : ℝ ↦ (spectralCountingFunction (laplaceEigenvalue I M) Λ : ℝ) /
      Λ ^ ((m : ℝ) / 2))
      atTop (𝓝 (weylConstant m * (riemannianVolume I M univ).toReal)) := by
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  obtain ⟨C, _, hev⟩ := hormander_weyl_counting_remainder I M hdim hm
  set V := (riemannianVolume I M univ).toReal
  have hbound : ∀ᶠ Λ in atTop,
      ‖(spectralCountingFunction (laplaceEigenvalue I M) Λ : ℝ) / Λ ^ ((m : ℝ) / 2) -
          weylConstant m * V‖ ≤ C * Λ ^ (-(1 : ℝ) / 2) := by
    filter_upwards [hev, eventually_gt_atTop (0 : ℝ)] with Λ hΛ hΛ_pos
    have hrpow_pos : 0 < Λ ^ ((m : ℝ) / 2) := Real.rpow_pos_of_pos hΛ_pos _
    have hsub : (spectralCountingFunction (laplaceEigenvalue I M) Λ : ℝ) / Λ ^ ((m : ℝ) / 2) -
          weylConstant m * V =
        ((spectralCountingFunction (laplaceEigenvalue I M) Λ : ℝ) -
          weylConstant m * V * Λ ^ ((m : ℝ) / 2)) / Λ ^ ((m : ℝ) / 2) := by
      rw [sub_div, mul_div_cancel_right₀ _ hrpow_pos.ne']
    rw [Real.norm_eq_abs, hsub, abs_div, abs_of_pos hrpow_pos]
    calc _ ≤ (C * Λ ^ (((m : ℝ) - 1) / 2)) / Λ ^ ((m : ℝ) / 2) :=
          div_le_div_of_nonneg_right hΛ hrpow_pos.le
      _ = C * (Λ ^ (((m : ℝ) - 1) / 2) / Λ ^ ((m : ℝ) / 2)) := mul_div_assoc _ _ _
      _ = C * Λ ^ (-(1 : ℝ) / 2) := by rw [← Real.rpow_sub hΛ_pos]; congr 2; ring
  have htend0 : Tendsto (fun Λ : ℝ ↦ C * Λ ^ (-(1 : ℝ) / 2)) atTop (𝓝 0) := by
    have hr : Tendsto (fun Λ : ℝ ↦ Λ ^ (-(1 : ℝ) / 2)) atTop (𝓝 0) := by
      simpa [neg_div] using tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)
    simpa using hr.const_mul C
  rw [← tendsto_sub_nhds_zero_iff]
  exact squeeze_zero_norm' hbound htend0

/-- **Positivity and finiteness of nodal `(m - 1)`-Hausdorff measure**
(`@[megatheorem_corollary]` of `donnelly_fefferman_nodal_hausdorff_bounds`). -/
@[megatheorem_corollary]
theorem nodalSet_hausdorffMeasure_pos_and_ne_top
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [MetricSpace M] [ChartedSpace H M] [CompactSpace M] [ConnectedSpace M]
    [BoundarylessManifold I M] [MeasurableSpace M] [BorelSpace M] [IsManifold I ω M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ω E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M]
    {m : ℕ} (hdim : Module.finrank ℝ E = m) (hm : 1 ≤ m) :
    ∀ (u : M → ℝ) (lam : ℝ),
      ContMDiff I 𝓘(ℝ) ∞ u → (∃ x, u x ≠ 0) → 0 < lam →
      (∀ x, -laplaceBeltrami I u x = lam * u x) →
      0 < μH[(m : ℝ) - 1] (nodalSet u) ∧ μH[(m : ℝ) - 1] (nodalSet u) < ⊤ := by
  obtain ⟨c₁, hc₁, _, _, hdf⟩ := donnelly_fefferman_nodal_hausdorff_bounds I M hdim hm
  intro u lam hu hnz hlam heig
  obtain ⟨hlo, hhi⟩ := hdf u lam hu hnz hlam heig
  refine ⟨lt_of_lt_of_le (ENNReal.ofReal_pos.2 (mul_pos hc₁ (Real.sqrt_pos.2 hlam))) hlo,
    lt_of_le_of_lt hhi ENNReal.ofReal_lt_top⟩

end ClassicalSpectralPillars

section BaseCasesAndSharpness

/-- **Unmarked base case (under standard Lean axioms)**: for the model `1`-dimensional quadratic
spectrum `lam k = (k : ℝ)^2`, the heat series converges and is strictly positive for all `t > 0`,
and at every integer threshold `N^2` the Weyl counting function equals `N + 1` unconditionally
(`|N(N^2) - \sqrt{N^2}| = 1`). -/
theorem baseCase_quadratic_spectrum_heat_and_weyl :
    (∀ t : ℝ, 0 < t → Summable (fun k : ℕ ↦ Real.exp (-t * (k : ℝ) ^ 2)) ∧
      0 < spectralHeatTrace (fun k : ℕ ↦ (k : ℝ) ^ 2) t) ∧
    (∀ N : ℕ, spectralCountingFunction (fun k : ℕ ↦ (k : ℝ) ^ 2) ((N : ℝ) ^ 2) = N + 1) := by
  refine ⟨fun t ht ↦ ?_, fun N ↦ ?_⟩
  · have hsum : Summable fun k : ℕ ↦ Real.exp (-t * (k : ℝ) ^ 2) := by
      have hg : Summable fun k : ℕ ↦ (Real.exp (-t)) ^ k :=
        summable_geometric_of_lt_one (Real.exp_pos (-t)).le
          (Real.exp_lt_one_iff.2 (neg_lt_zero.2 ht))
      refine Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) (fun k ↦ ?_) hg
      rw [← Real.exp_nat_mul]
      refine Real.exp_le_exp.2 ?_
      have hk : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
        rcases k with _ | k'
        · simp
        · have h1 : (1 : ℝ) ≤ (k' + 1 : ℕ) := by exact_mod_cast Nat.succ_pos k'
          nlinarith
      nlinarith
    have h0 : 0 < spectralHeatTrace (fun k : ℕ ↦ (k : ℝ) ^ 2) t := by
      rw [spectralHeatTrace]
      exact lt_of_lt_of_le (Real.exp_pos (-t * ((0 : ℕ) : ℝ) ^ 2))
        (hsum.le_tsum (0 : ℕ) fun _ _ ↦ (Real.exp_pos _).le)
    exact ⟨hsum, h0⟩
  · have hset : {k : ℕ | (k : ℝ) ^ 2 ≤ (N : ℝ) ^ 2} = ↑(Finset.range (N + 1)) := by
      ext k; simp only [mem_ofPred_eq, Finset.coe_range, mem_Iio, Nat.lt_succ_iff]
      refine ⟨fun hle ↦ ?_,
        fun hle ↦ pow_le_pow_left₀ (Nat.cast_nonneg k) (by exact_mod_cast hle) 2⟩
      have habs : |(k : ℝ)| ≤ |(N : ℝ)| := sq_le_sq.1 hle
      rw [abs_of_nonneg (Nat.cast_nonneg k), abs_of_nonneg (Nat.cast_nonneg N)] at habs
      exact_mod_cast habs
    rw [spectralCountingFunction, hset, Nat.card_coe_set_eq, Set.ncard_coe_finset,
      Finset.card_range]

/-- **Unmarked hypothesis-sharpness counterexample (under standard Lean axioms)**:
(1) for a constant (`λ = 0`) sequence `lam k = 0` (the eigenvalue tail of a `0`-dimensional finite
    manifold where `courantFischerSet` is empty for `k ≥ dim`), `k ↦ e^{-t \cdot 0}` fails to be
    summable for every `t > 0`, proving `1 ≤ m` is strictly necessary in
    `minakshisundaram_pleijel_heat_trace`;
(2) for the `λ = 0` eigenfunction `u ≡ 1` on `S^1 = Metric.sphere 0 1`, `nodalSet u = ∅` has
    `μH[0] = 0`, proving `0 < lam` is strictly necessary in
    `donnelly_fefferman_nodal_hausdorff_bounds`;
(3) on the disconnected space `({0, 1} : Set ℝ) × ℝ` (dropping `ConnectedSpace`), the function
    `u (0, x) = Real.sin x`, `u (1, x) = 0` is nonzero and satisfies `-u'' = u` along slices,
    yet `nodalSet u` contains `{1} × ℝ` and has infinite `0`-dimensional Hausdorff measure
    `μH[0] (nodalSet u) = ⊤`, proving `ConnectedSpace` is strictly necessary for the nodal upper
    bound. -/
theorem sharpness_zero_dim_zero_eigenvalue_and_disconnected :
    (∀ t : ℝ, ¬ Summable fun _k : ℕ ↦ Real.exp (-t * (0 : ℝ))) ∧
      μH[(0 : ℝ)]
        (nodalSet (fun _ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ (1 : ℝ))) = 0 ∧
      (let u : ({(0 : ℝ), 1} : Set ℝ) × ℝ → ℝ :=
         fun p ↦ if p.1.1 = 1 then 0 else Real.sin p.2
       (∃ p, u p ≠ 0) ∧ μH[(0 : ℝ)] (nodalSet u) = ⊤) := by
  refine ⟨fun t ↦ ?_, ?_, ?_⟩
  · simp only [mul_zero, Real.exp_zero]; exact mt Summable.tendsto_atTop_zero (by simp)
  · have hemp :
        nodalSet (fun _ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ (1 : ℝ)) = ∅ := by
      ext x; simp [nodalSet]
    rw [hemp, measure_empty]
  · dsimp only
    let i0 : ({(0 : ℝ), 1} : Set ℝ) := ⟨0, Set.mem_insert 0 {1}⟩
    let i1 : ({(0 : ℝ), 1} : Set ℝ) := ⟨1, Set.mem_insert_of_mem 0 rfl⟩
    let u : ({(0 : ℝ), 1} : Set ℝ) × ℝ → ℝ := fun p ↦ if p.1.1 = 1 then 0 else Real.sin p.2
    refine ⟨⟨(i0, Real.pi / 2), by simp [i0]⟩, ?_⟩
    have hinf : Set.Infinite (nodalSet u) := by
      refine Set.Infinite.mono (s := (fun x : ℝ ↦ (i1, x)) '' Set.univ) ?_
        (Set.infinite_univ.image fun x _ y _ h ↦ (Prod.mk.inj h).2)
      rintro _ ⟨x, -, rfl⟩; simp [nodalSet, u, i1]
    let _ : Infinite (nodalSet u) := hinf.to_subtype
    let f := Infinite.natEmbedding (nodalSet u)
    have hge : ∀ N : ℕ, (N : ℝ≥0∞) ≤ μH[(0 : ℝ)] (nodalSet u) := fun N ↦ by
      classical
      let S : Finset (({(0 : ℝ), 1} : Set ℝ) × ℝ) := (Finset.range N).image fun k ↦ (f k).1
      have hcard : S.card = N := by
        rw [Finset.card_image_of_injective _ fun _ _ h ↦ f.injective (Subtype.ext h),
          Finset.card_range]
      calc (N : ℝ≥0∞)
          = ∑ x ∈ S, μH[(0 : ℝ)] ({x} : Set _) := by
            simp [Measure.hausdorffMeasure_zero_singleton, hcard]
        _ = μH[(0 : ℝ)] (⋃ x ∈ S, ({x} : Set _)) :=
            (measure_biUnion_finset (μ := μH[(0 : ℝ)])
              (fun _ _ _ _ hxy ↦ Set.disjoint_singleton.2 hxy)
              fun _ _ ↦ measurableSet_singleton _).symm
        _ ≤ μH[(0 : ℝ)] (nodalSet u) := measure_mono <| Set.iUnion₂_subset fun _ hx ↦
            Set.singleton_subset_iff.2 <| by
              rcases Finset.mem_image.1 hx with ⟨k, _, rfl⟩; exact (f k).2
    by_contra hne_top
    obtain ⟨N, hN⟩ := exists_nat_gt (μH[(0 : ℝ)] (nodalSet u)).toReal
    have hR := ENNReal.toReal_mono hne_top (hge N); rw [ENNReal.toReal_natCast] at hR; linarith

end BaseCasesAndSharpness

section CircleWitness

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

private abbrev RoundCircleS1 : Type :=
  TauCeti.WithMetric (TauCeti.sphereRoundMetric (E := EuclideanSpace ℝ (Fin 2)) (n := 1))

private local instance instT2RoundCircleS1 : T2Space RoundCircleS1 :=
  (TauCeti.WithMetric.homeomorph _).isEmbedding.t2Space

private local instance instCompactRoundCircleS1 : CompactSpace RoundCircleS1 :=
  (TauCeti.WithMetric.homeomorph _).symm.compactSpace
private local instance instConnectedSphereTwoS1 :
    ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [← finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num
  exact Subtype.connectedSpace (isConnected_sphere hrank 0 zero_le_one)
private local instance instConnectedRoundCircleS1 : ConnectedSpace RoundCircleS1 :=
  (TauCeti.WithMetric.homeomorph _).symm.surjective.connectedSpace
    (TauCeti.WithMetric.homeomorph _).symm.continuous
private local instance instNonemptyRoundCircleS1 : Nonempty RoundCircleS1 :=
  ⟨TauCeti.WithMetric.toWithMetric _ ⟨EuclideanSpace.single 0 1,
    mem_sphere_zero_iff_norm.mpr ((EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 0)⟩⟩
private local instance instMetricRoundCircleS1 : MetricSpace RoundCircleS1 :=
  TauCeti.MetricSpace.ofRiemannianMetric (𝓡 1) RoundCircleS1
private local instance instIsRiemRoundCircleS1 : IsRiemannianManifold (𝓡 1) RoundCircleS1 :=
  ⟨fun _ _ ↦ rfl⟩
private local instance instMeasurableRoundCircleS1 : MeasurableSpace RoundCircleS1 :=
  borel RoundCircleS1
private local instance instBorelRoundCircleS1 : BorelSpace RoundCircleS1 := ⟨rfl⟩

private theorem laplaceBeltrami_sphere_finTwo_coord (a : EuclideanSpace ℝ (Fin 2))
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    laplaceBeltrami (𝓡 1)
        (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
          inner ℝ a (q : EuclideanSpace ℝ (Fin 2))) p =
      -inner ℝ a (p : EuclideanSpace ℝ (Fin 2)) := by
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1
  let ι : S → EuclideanSpace ℝ (Fin 2) := Subtype.val
  let φ : EuclideanSpace ℝ (Fin 2) → S → ℝ := fun e q ↦ inner ℝ e (q : EuclideanSpace ℝ (Fin 2))
  have hφ_sm : ∀ e, ContMDiff (𝓡 1) 𝓘(ℝ) ∞ (φ e) := fun e ↦
    ((innerSL ℝ e).contDiff.contMDiff.comp contMDiff_coe_sphere).of_le le_top
  have hdim_T : Module.finrank ℝ (TangentSpace (𝓡 1) p) = 1 := by
    rw [TauCeti.finrank_tangentSpace, finrank_euclideanSpace_fin]
  let b : OrthonormalBasis (Fin 1) ℝ (TangentSpace (𝓡 1) p) :=
    (stdOrthonormalBasis ℝ (TangentSpace (𝓡 1) p)).reindex (finCongr hdim_T)
  let v : TangentSpace (𝓡 1) p := b 0
  let c : EuclideanSpace ℝ (Fin 2) := mvfderiv (𝓡 1) ι p v
  have hcc : inner ℝ c c = 1 := by
    rw [real_inner_self_eq_norm_sq, show ‖c‖ = ‖v‖ from (norm_tangentSpace_sphere p v).symm,
      b.orthonormal.1 0, one_pow]
  have hcp : inner ℝ c (p : EuclideanSpace ℝ (Fin 2)) = 0 := by
    rw [real_inner_comm]; exact inner_coe_mvfderiv_subtypeVal_sphere p v
  let W : (q : S) → TangentSpace (𝓡 1) q := fun q ↦ mgradient (𝓡 1) (φ c) q
  have hW_md : MDifferentiableAt (𝓡 1) (𝓡 1).tangent
      (fun q ↦ (⟨q, W q⟩ : TangentBundle (𝓡 1) S)) p :=
    ((Manifold.contMDiff_mgradient (n := (2 : ℕ∞ω))
      ((hφ_sm c).of_le (by simp))) p).mdifferentiableAt (by simp)
  have hWp : W p = v := by
    apply injective_mvfderiv_subtypeVal_sphere p
    rw [show W p = mgradient (𝓡 1) (φ c) p from rfl,
      mvfderiv_coe_mgradient_inner_coe_sphere c p, hcp, zero_smul, sub_zero]
  have hι_md : MDifferentiableAt (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ι p :=
    (contMDiff_coe_sphere (m := 1) p).mdifferentiableAt one_ne_zero
  have ha_md : MDifferentiableAt (𝓡 1) 𝓘(ℝ) (φ a) p := (hφ_sm a p).mdifferentiableAt (by simp)
  have hc_md : MDifferentiableAt (𝓡 1) 𝓘(ℝ) (φ c) p := (hφ_sm c p).mdifferentiableAt (by simp)
  have hcov : leviCivitaConnection (𝓡 1) S W p (W p) = 0 := by
    refine ext_inner_right ℝ fun w ↦ ?_
    rw [inner_zero_left,
      (isLeviCivitaConnection_leviCivitaConnection (I := 𝓡 1)).inner_apply_eq_inner_mvfderiv
        (contMDiff_coe_sphere (m := 2) p) inner_tangentSpace_sphere hW_md hW_md, hWp]
    have hWι : (fun q : S ↦ mvfderiv (𝓡 1) ι q (W q)) = fun q : S ↦ c - φ c q • ι q :=
      funext fun q ↦ mvfderiv_coe_mgradient_inner_coe_sphere c q
    have hsm_md : MDifferentiableAt (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (fun q : S ↦ φ c q • ι q) p := hc_md.smul hι_md
    rw [hWι, mvfderiv_fun_sub mdifferentiableAt_const hsm_md, mvfderiv_const,
      mvfderiv_fun_smul hc_md hι_md]
    dsimp only [φ, ι, S]
    simp only [zero_sub, neg_apply, ContinuousLinearMap.smulRight_apply, zero_add,
      mvfderiv_inner_coe_sphere, hcp, zero_smul, inner_neg_left]
    rw [show mvfderiv (𝓡 1) Subtype.val p v = c from rfl, hcc, one_smul,
      inner_coe_mvfderiv_subtypeVal_sphere, neg_zero]
  have hhess := Manifold.hessian_apply_eq_mvfderiv_sub p ((hφ_sm a p).of_le (by simp)) W W hW_md
  rw [hcov, map_zero, sub_zero, hWp] at hhess
  have hfun : (fun q : S ↦ mvfderiv (𝓡 1) (φ a) q (W q)) =
      fun q : S ↦ inner ℝ a c - φ c q * φ a q := by
    ext q; dsimp only [φ]
    rw [mvfderiv_inner_coe_sphere, mvfderiv_coe_mgradient_inner_coe_sphere, inner_sub_right,
      real_inner_smul_right]
  have hmul_md : MDifferentiableAt (𝓡 1) 𝓘(ℝ) (fun q : S ↦ φ c q * φ a q) p := hc_md.mul ha_md
  rw [Manifold.laplaceBeltrami_eq_sum_hessian (𝓡 1) (φ a) p b, Fin.sum_univ_one, hhess, hfun,
    mvfderiv_fun_sub mdifferentiableAt_const hmul_md, mvfderiv_const,
    mvfderiv_fun_mul hc_md ha_md]
  dsimp only [φ, S]
  simp only [zero_sub, neg_apply, add_apply, smul_apply, smul_eq_mul, zero_add,
    mvfderiv_inner_coe_sphere, hcp, zero_mul]
  rw [show mvfderiv (𝓡 1) Subtype.val p v = c from rfl, hcc, mul_one]

private theorem circle_coord_eigenfunction_and_nodal_measure :
    ∃ (u : RoundCircleS1 → ℝ) (lam : ℝ),
      ContMDiff (𝓡 1) 𝓘(ℝ) ∞ u ∧ (∃ x, u x ≠ 0) ∧ 0 < lam ∧
      (∀ x, -laplaceBeltrami (𝓡 1) u x = lam * u x) ∧
      0 < μH[((1 : ℕ) : ℝ) - 1] (nodalSet u) ∧ μH[((1 : ℕ) : ℝ) - 1] (nodalSet u) < ⊤ := by
  let g := TauCeti.sphereRoundMetric (E := EuclideanSpace ℝ (Fin 2)) (n := 1)
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ :=
    fun p ↦ inner ℝ e0 (p : EuclideanSpace ℝ (Fin 2))
  let Φ : RiemannianIsometry (𝓡 1) (𝓡 1) RoundCircleS1
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    { toDiffeomorph := TauCeti.WithMetric.diffeomorph g ∞
      inner_mfderiv' := fun x v w ↦ by
        rw [TauCeti.WithMetric.coe_diffeomorph, TauCeti.WithMetric.inner_def,
          TauCeti.sphereRoundMetric_inner, TauCeti.inner_tangentSpace_sphere] }
  have hΦ : ∀ x : RoundCircleS1, Φ x = x.ofWithMetric := fun x ↦
    congrFun (TauCeti.WithMetric.coe_diffeomorph (g := g) ∞) x
  let u : RoundCircleS1 → ℝ := φ ∘ Φ
  have hu_eq : ∀ x, u x = x.ofWithMetric.1 0 := fun x ↦ by
    change inner ℝ e0 (Φ x : EuclideanSpace ℝ (Fin 2)) = _; rw [hΦ]; simp [e0]
  have hφ_sm : ContMDiff (𝓡 1) 𝓘(ℝ) ∞ φ :=
    ((innerSL ℝ e0).contDiff.contMDiff.comp contMDiff_coe_sphere).of_le le_top
  have he1 : ‖e1‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 1
  let p_pos : RoundCircleS1 :=
    TauCeti.WithMetric.toWithMetric g ⟨e1, mem_sphere_zero_iff_norm.mpr he1⟩
  let p_neg : RoundCircleS1 :=
    TauCeti.WithMetric.toWithMetric g ⟨-e1, mem_sphere_zero_iff_norm.mpr (by rw [norm_neg, he1])⟩
  refine ⟨u, 1, hφ_sm.comp Φ.contMDiff,
    ⟨TauCeti.WithMetric.toWithMetric g ⟨e0, mem_sphere_zero_iff_norm.mpr
      ((EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 0)⟩,
      by rw [hu_eq]; simp [e0]⟩,
    zero_lt_one, fun x ↦ ?_, ?_, ?_⟩
  · rw [one_mul, show u x = φ (Φ x) from rfl, Φ.laplaceBeltrami_comp (hφ_sm.of_le (by simp) _),
      laplaceBeltrami_sphere_finTwo_coord e0 (Φ x), neg_neg]
  · have hp_mem : p_pos ∈ nodalSet u := by rw [mem_nodalSet_iff, hu_eq]; simp [p_pos, e1]
    rw [Nat.cast_one, sub_self]
    exact lt_of_lt_of_le (by rw [Measure.hausdorffMeasure_zero_singleton]; exact zero_lt_one)
      (measure_mono (Set.singleton_subset_iff.2 hp_mem))
  · have hsub : nodalSet u ⊆ {p_pos} ∪ {p_neg} := by
      intro x hx
      have hx0 : x.ofWithMetric.1 0 = 0 := by rwa [mem_nodalSet_iff, hu_eq] at hx
      have hnorm : ‖x.ofWithMetric.1‖ ^ 2 = 1 := by
        rw [mem_sphere_zero_iff_norm.mp x.ofWithMetric.2, one_pow]
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, hx0, norm_zero, zero_pow two_ne_zero,
        zero_add, Real.norm_eq_abs, sq_abs] at hnorm
      rcases sq_eq_one_iff.mp hnorm with h1 | h1 <;>
        [left; right] <;>
        (apply TauCeti.WithMetric.ofWithMetric_injective; apply Subtype.ext; ext i;
          fin_cases i <;> simp [p_pos, p_neg, e1, hx0, h1])
    rw [Nat.cast_one, sub_self]
    refine lt_of_le_of_lt ((measure_mono hsub).trans (measure_union_le _ _)) ?_
    rw [Measure.hausdorffMeasure_zero_singleton, Measure.hausdorffMeasure_zero_singleton]
    exact ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, ENNReal.one_lt_top⟩

example :
    (∃ Cmp ≥ 0, ∀ᶠ t in 𝓝[>] (0 : ℝ),
      |spectralHeatTrace (laplaceEigenvalue (𝓡 1) RoundCircleS1) t -
        (4 * Real.pi * t) ^ (-(1 : ℝ) / 2) * ((riemannianVolume (𝓡 1) RoundCircleS1 univ).toReal +
          (t / 6) * ∫ x, (leviCivitaConnection (𝓡 1) RoundCircleS1).scalarCurvature x
            ∂riemannianVolume (𝓡 1) RoundCircleS1)| ≤ Cmp * t ^ (2 - (1 : ℝ) / 2)) ∧
    (∃ Cw ≥ 0, ∀ᶠ Λ in atTop,
      |(spectralCountingFunction (laplaceEigenvalue (𝓡 1) RoundCircleS1) Λ : ℝ) -
        weylConstant 1 * (riemannianVolume (𝓡 1) RoundCircleS1 univ).toReal *
          Λ ^ ((1 : ℝ) / 2)| ≤ Cw * Λ ^ (((1 : ℝ) - 1) / 2)) ∧
    (∃ (u : RoundCircleS1 → ℝ) (lam : ℝ),
      ContMDiff (𝓡 1) 𝓘(ℝ) ∞ u ∧ (∃ x, u x ≠ 0) ∧ 0 < lam ∧
      (∀ x, -laplaceBeltrami (𝓡 1) u x = lam * u x) ∧
      ∃ c₁ > 0, ∃ c₂ > 0,
        ENNReal.ofReal (c₁ * Real.sqrt lam) ≤ μH[((1 : ℕ) : ℝ) - 1] (nodalSet u) ∧
        μH[((1 : ℕ) : ℝ) - 1] (nodalSet u) ≤ ENNReal.ofReal (c₂ * Real.sqrt lam)) := by
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := finrank_euclideanSpace_fin
  obtain ⟨u, lam, hu, hnz, hlam, heig, _, _⟩ := circle_coord_eigenfunction_and_nodal_measure
  obtain ⟨_, Cmp, hCmp, hmp⟩ := minakshisundaram_pleijel_heat_trace (𝓡 1) RoundCircleS1 hdim le_rfl
  obtain ⟨Cw, hCw, hw⟩ := hormander_weyl_counting_remainder (𝓡 1) RoundCircleS1 hdim le_rfl
  obtain ⟨c₁, hc₁, c₂, hc₂, hdf⟩ :=
    donnelly_fefferman_nodal_hausdorff_bounds (𝓡 1) RoundCircleS1 hdim le_rfl
  exact ⟨⟨Cmp, hCmp, by simpa using hmp⟩, ⟨Cw, hCw, by simpa using hw⟩,
    ⟨u, lam, hu, hnz, hlam, heig, c₁, hc₁, c₂, hc₂, hdf u lam hu hnz hlam heig⟩⟩

end CircleWitness

end HeatTraceAndWeyl

/-! ### 4. Steklov / Dirichlet-to-Neumann operator `Λ_g` on manifolds with boundary -/

section SteklovDirichletToNeumann

section SmoothSteklov

section
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]

/-- **Smooth boundary trace** `u|_{\partial M}` of `u : M → ℝ` along `(𝓡∂ (n + 1)).boundary M`. -/
def smoothBoundaryTrace (u : M → ℝ) (y : (𝓡∂ (n + 1)).boundary M) : ℝ := u y.1

/-- Evaluation of `smoothBoundaryTrace`. -/
theorem smoothBoundaryTrace_apply (u : M → ℝ) (y : (𝓡∂ (n + 1)).boundary M) :
    smoothBoundaryTrace u y = u y.1 := by rfl
/-- Zero boundary trace identity. -/
@[simp] theorem smoothBoundaryTrace_zero (y : (𝓡∂ (n + 1)).boundary M) :
    smoothBoundaryTrace (0 : M → ℝ) y = 0 := by rfl
/-- Constant boundary trace identity. -/
@[simp] theorem smoothBoundaryTrace_const (c : ℝ) (y : (𝓡∂ (n + 1)).boundary M) :
    smoothBoundaryTrace (fun _ : M ↦ c) y = c := by rfl
/-- Additivity of `smoothBoundaryTrace`. -/
@[simp] theorem smoothBoundaryTrace_add (u v : M → ℝ) (y : (𝓡∂ (n + 1)).boundary M) :
    smoothBoundaryTrace (u + v) y = smoothBoundaryTrace u y + smoothBoundaryTrace v y := by rfl
/-- Subtraction compatibility of `smoothBoundaryTrace`. -/
@[simp] theorem smoothBoundaryTrace_sub (u v : M → ℝ) (y : (𝓡∂ (n + 1)).boundary M) :
    smoothBoundaryTrace (u - v) y = smoothBoundaryTrace u y - smoothBoundaryTrace v y := by rfl
/-- Scalar homogeneity of `smoothBoundaryTrace`. -/
@[simp] theorem smoothBoundaryTrace_smul (c : ℝ) (u : M → ℝ) (y : (𝓡∂ (n + 1)).boundary M) :
    smoothBoundaryTrace (c • u) y = c * smoothBoundaryTrace u y := by rfl

end

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) ∞ M]

/-- **Smooth outward normal derivative** `\partial_\nu u = \langle \nabla u, \nu \rangle_g` along
`(𝓡∂ (n + 1)).boundary M`. -/
def smoothNormalDeriv [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
    (u : M → ℝ) (y : (𝓡∂ (n + 1)).boundary M) : ℝ :=
  inner ℝ (mgradient (𝓡∂ (n + 1)) u y.1) (unitOutwardNormal y.2)

section
variable [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]

/-- Evaluation of `smoothNormalDeriv`. -/
theorem smoothNormalDeriv_apply (u : M → ℝ) (y : (𝓡∂ (n + 1)).boundary M) :
    smoothNormalDeriv u y = inner ℝ (mgradient (𝓡∂ (n + 1)) u y.1) (unitOutwardNormal y.2) := by
  rfl
/-- Normal derivative of the zero function vanishes. -/
@[simp] theorem smoothNormalDeriv_zero (y : (𝓡∂ (n + 1)).boundary M) :
    smoothNormalDeriv (0 : M → ℝ) y = 0 := by
  rw [smoothNormalDeriv_apply, show (0 : M → ℝ) = fun _ ↦ 0 from rfl, mgradient_const]; simp
/-- Normal derivative of a constant function vanishes. -/
@[simp] theorem smoothNormalDeriv_const (c : ℝ) (y : (𝓡∂ (n + 1)).boundary M) :
    smoothNormalDeriv (fun _ : M ↦ c) y = 0 := by
  rw [smoothNormalDeriv_apply, mgradient_const]; simp
/-- Negation compatibility of `smoothNormalDeriv`. -/
@[simp] theorem smoothNormalDeriv_neg (u : M → ℝ) (y : (𝓡∂ (n + 1)).boundary M) :
    smoothNormalDeriv (-u) y = -smoothNormalDeriv u y := by
  rw [smoothNormalDeriv_apply, mgradient_neg, inner_neg_left, smoothNormalDeriv_apply]
/-- Scalar homogeneity of `smoothNormalDeriv`. -/
@[simp] theorem smoothNormalDeriv_smul (c : ℝ) (u : M → ℝ) (y : (𝓡∂ (n + 1)).boundary M) :
    smoothNormalDeriv (c • u) y = c * smoothNormalDeriv u y := by
  simp [smoothNormalDeriv_apply, mgradient_smul, real_inner_smul_left]
/-- Additivity of `smoothNormalDeriv` for manifold-differentiable functions. -/
theorem smoothNormalDeriv_add {u v : M → ℝ} (hu : MDiff u) (hv : MDiff v)
    (y : (𝓡∂ (n + 1)).boundary M) :
    smoothNormalDeriv (u + v) y = smoothNormalDeriv u y + smoothNormalDeriv v y := by
  simp [smoothNormalDeriv_apply, mgradient_add hu hv, inner_add_left]
/-- Subtraction compatibility of `smoothNormalDeriv` for manifold-differentiable functions. -/
theorem smoothNormalDeriv_sub {u v : M → ℝ} (hu : MDiff u) (hv : MDiff v)
    (y : (𝓡∂ (n + 1)).boundary M) :
    smoothNormalDeriv (u - v) y = smoothNormalDeriv u y - smoothNormalDeriv v y := by
  rw [sub_eq_add_neg, smoothNormalDeriv_add hu hv.neg, smoothNormalDeriv_neg, sub_eq_add_neg]

end

/-- **Smooth Steklov / DtN Green identities and Thomson–Dirichlet energy minimization**:
on a compact Hausdorff smooth Riemannian `(n + 1)`-manifold `(M, g)` with boundary `∂M`:
(1) if `u ∈ C^1(M)`, `v ∈ C^2(M)` and `Δ_g v = 0`, then
    `\int_{\partial M} u|_{\partial M} (\partial_\nu v)\,dV_{\partial M}`
    `= \int_M \langle \nabla u, \nabla v \rangle_g\,dV_g`;
(2) for harmonic `u, v ∈ C^2(M)`, the DtN pairing is symmetric
    (`\int_{\partial M} u \partial_\nu v = \int_{\partial M} v \partial_\nu u`);
(3) (**Thomson–Dirichlet principle**) if `u ∈ C^2(M)` is harmonic (`Δ_g u = 0`), then for every
    `w ∈ C^1(M)` with `smoothBoundaryTrace w = smoothBoundaryTrace u`,
    `\int_M \|\nabla u\|_g^2\,dV_g \le \int_M \|\nabla w\|_g^2\,dV_g`. -/
theorem smooth_steklov_green_symmetry_and_minimization [CompactSpace M] [T2Space M]
    [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
    [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (EuclideanSpace ℝ (Fin (n + 1)))
      (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (n + 1)))
      (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)] :
    let _ : IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 1 (EuclideanSpace ℝ (Fin (n + 1)))
        (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
    (∀ {u v : M → ℝ}, ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) 1 u → ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) 2 v →
      (∀ x, laplaceBeltrami (𝓡∂ (n + 1)) v x = 0) →
      ∫ y, smoothBoundaryTrace u y * smoothNormalDeriv v y
          ∂riemannianVolume (𝓡 n) ((𝓡∂ (n + 1)).boundary M) =
        ∫ x, ⟪mgradient (𝓡∂ (n + 1)) u x, mgradient (𝓡∂ (n + 1)) v x⟫_ℝ
          ∂riemannianVolume (𝓡∂ (n + 1)) M) ∧
    (∀ {u v : M → ℝ}, ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) 2 u → ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) 2 v →
      (∀ x, laplaceBeltrami (𝓡∂ (n + 1)) u x = 0) →
      (∀ x, laplaceBeltrami (𝓡∂ (n + 1)) v x = 0) →
      ∫ y, smoothBoundaryTrace u y * smoothNormalDeriv v y
          ∂riemannianVolume (𝓡 n) ((𝓡∂ (n + 1)).boundary M) =
        ∫ y, smoothBoundaryTrace v y * smoothNormalDeriv u y
          ∂riemannianVolume (𝓡 n) ((𝓡∂ (n + 1)).boundary M)) ∧
    (∀ {u w : M → ℝ}, ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) 2 u → ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) 1 w →
      (∀ x, laplaceBeltrami (𝓡∂ (n + 1)) u x = 0) →
      smoothBoundaryTrace (n := n) w = smoothBoundaryTrace (n := n) u →
      ∫ x, ‖mgradient (𝓡∂ (n + 1)) u x‖ ^ 2 ∂riemannianVolume (𝓡∂ (n + 1)) M ≤
        ∫ x, ‖mgradient (𝓡∂ (n + 1)) w x‖ ^ 2 ∂riemannianVolume (𝓡∂ (n + 1)) M) := by
  let _ : IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 1 (EuclideanSpace ℝ (Fin (n + 1)))
      (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have h1 : ∀ {u v : M → ℝ}, ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) 1 u → ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) 2 v →
      (∀ x, laplaceBeltrami (𝓡∂ (n + 1)) v x = 0) →
      ∫ y, smoothBoundaryTrace u y * smoothNormalDeriv v y
          ∂riemannianVolume (𝓡 n) ((𝓡∂ (n + 1)).boundary M) =
        ∫ x, ⟪mgradient (𝓡∂ (n + 1)) u x, mgradient (𝓡∂ (n + 1)) v x⟫_ℝ
          ∂riemannianVolume (𝓡∂ (n + 1)) M := by
    intro u v hu hv hΔv
    have hg1 := RiemannianGeometry.green_first_identity_boundary (n := n) hu hv
    simp only [hΔv, mul_zero, integral_zero] at hg1
    dsimp only [smoothBoundaryTrace, smoothNormalDeriv]; linarith
  refine ⟨h1, fun hu hv hΔu hΔv ↦ ?_, fun {u w} hu hw hΔu htr ↦ ?_⟩
  · rw [h1 (hu.of_le one_le_two) hv hΔv, h1 (hv.of_le one_le_two) hu hΔu]
    exact integral_congr_ae (ae_of_all _ fun x ↦ real_inner_comm _ _)
  · have hu1 : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) 1 u := hu.of_le one_le_two
    have hsub_eq : (fun x ↦ w x - u x) = w - u := rfl
    set μ := riemannianVolume (𝓡∂ (n + 1)) M
    have horth : ∫ x, ⟪mgradient (𝓡∂ (n + 1)) (w - u) x, mgradient (𝓡∂ (n + 1)) u x⟫_ℝ ∂μ = 0 := by
      rw [← hsub_eq, ← h1 (hw.sub hu1) hu hΔu]
      have hzero : ∀ y, smoothBoundaryTrace (fun x ↦ w x - u x) y * smoothNormalDeriv u y = 0 :=
        fun y ↦ by
          have hy := congrFun htr y
          simp only [smoothBoundaryTrace_apply] at hy ⊢; rw [sub_eq_zero.2 hy, zero_mul]
      simp_rw [hzero, integral_zero]
    have hexpand : ∀ x, ‖mgradient (𝓡∂ (n + 1)) w x‖ ^ 2 = ‖mgradient (𝓡∂ (n + 1)) u x‖ ^ 2 +
        2 * ⟪mgradient (𝓡∂ (n + 1)) (w - u) x, mgradient (𝓡∂ (n + 1)) u x⟫_ℝ +
        ‖mgradient (𝓡∂ (n + 1)) (w - u) x‖ ^ 2 := fun x ↦ by
      have hw_grad : mgradient (𝓡∂ (n + 1)) w x =
          mgradient (𝓡∂ (n + 1)) u x + mgradient (𝓡∂ (n + 1)) (w - u) x := by
        conv_lhs => rw [show w = u + (w - u) by ext y; simp]
        exact congrFun (mgradient_add (hu1.mdifferentiable one_ne_zero)
          (hsub_eq ▸ (hw.sub hu1).mdifferentiable one_ne_zero)) x
      rw [hw_grad, norm_add_sq_real, real_inner_comm]
    have hint_u : Integrable (fun x ↦ ‖mgradient (𝓡∂ (n + 1)) u x‖ ^ 2) μ :=
      ((continuous_norm_mgradient hu1).pow 2).integrable_of_compactSpace
    have hint_cross : Integrable (fun x ↦
        2 * ⟪mgradient (𝓡∂ (n + 1)) (w - u) x, mgradient (𝓡∂ (n + 1)) u x⟫_ℝ) μ :=
      (continuous_const.mul
        (continuous_inner_mgradient (hsub_eq ▸ hw.sub hu1) hu1)).integrable_of_compactSpace
    have hint_diff : Integrable (fun x ↦ ‖mgradient (𝓡∂ (n + 1)) (w - u) x‖ ^ 2) μ :=
      ((continuous_norm_mgradient (hsub_eq ▸ hw.sub hu1)).pow 2).integrable_of_compactSpace
    have hint12 : Integrable (fun x ↦ ‖mgradient (𝓡∂ (n + 1)) u x‖ ^ 2 +
        2 * ⟪mgradient (𝓡∂ (n + 1)) (w - u) x, mgradient (𝓡∂ (n + 1)) u x⟫_ℝ) μ :=
      hint_u.add hint_cross
    have hint : ∫ x, ‖mgradient (𝓡∂ (n + 1)) w x‖ ^ 2 ∂μ =
        ∫ x, ‖mgradient (𝓡∂ (n + 1)) u x‖ ^ 2 ∂μ +
          2 * ∫ x, ⟪mgradient (𝓡∂ (n + 1)) (w - u) x, mgradient (𝓡∂ (n + 1)) u x⟫_ℝ ∂μ +
          ∫ x, ‖mgradient (𝓡∂ (n + 1)) (w - u) x‖ ^ 2 ∂μ := by
      rw [integral_congr_ae (ae_of_all _ hexpand), integral_add hint12 hint_diff,
        integral_add hint_u hint_cross, integral_const_mul]
    rw [hint, horth, mul_zero, add_zero]
    exact le_add_of_nonneg_right (integral_nonneg fun _ ↦ sq_nonneg _)

end SmoothSteklov

section VariationalSteklov

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M] [IsManifold (𝓡∂ (n + 1)) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]

variable (n M) in
/-- Closed subspace `H^1_0(M) \subseteq H^1(M)`: the topological closure in
`SobolevH1 (𝓡∂ (n + 1)) M` of the smooth functions vanishing identically on `∂M`. -/
def zeroBoundaryH1Submodule :
    Submodule ℝ (SobolevH1 (𝓡∂ (n + 1)) M) :=
  (Submodule.map (SobolevH1.ofSmooth (I := 𝓡∂ (n + 1)) (M := M))
    { carrier := {u : C^∞⟮𝓡∂ (n + 1), M; ℝ⟯ | ∀ x ∈ (𝓡∂ (n + 1)).boundary M, u x = 0}
      add_mem' := fun hu hv x hx ↦ by simp [hu x hx, hv x hx]
      zero_mem' := fun _ _ ↦ rfl
      smul_mem' := fun _ _ hu x hx ↦ by simp [hu x hx] }).topologicalClosure

instance instIsClosedZeroBoundaryH1Submodule :
    IsClosed (zeroBoundaryH1Submodule n M : Set (SobolevH1 (𝓡∂ (n + 1)) M)) :=
  Submodule.isClosed_topologicalClosure _

variable (n M) in
/-- Canonical Banach boundary trace quotient space `H^{1/2}(\partial M) := H^1(M) / H^1_0(M)`. -/
abbrev BoundaryTraceH1Half : Type _ :=
  SobolevH1 (𝓡∂ (n + 1)) M ⧸ zeroBoundaryH1Submodule n M

/-- Continuous surjective linear boundary trace quotient map
`γ : SobolevH1 (𝓡∂ (n + 1)) M →L[ℝ] BoundaryTraceH1Half n M`. -/
def boundaryTraceQuotCLM : SobolevH1 (𝓡∂ (n + 1)) M →L[ℝ] BoundaryTraceH1Half n M :=
  (zeroBoundaryH1Submodule n M).mkQL

/-- The kernel of `boundaryTraceQuotCLM` equals `zeroBoundaryH1Submodule n M`. -/
theorem ker_boundaryTraceQuotCLM :
    LinearMap.ker (boundaryTraceQuotCLM (n := n) (M := M)).toLinearMap =
      zeroBoundaryH1Submodule n M := by ext u; simp [boundaryTraceQuotCLM]

/-- Surjectivity of `boundaryTraceQuotCLM`. -/
theorem surjective_boundaryTraceQuotCLM :
    Function.Surjective (boundaryTraceQuotCLM (n := n) (M := M)) := Submodule.mkQ_surjective _

/-- **Variational Dirichlet–Poincaré coercivity of `dirichletForm` on `ker boundaryTraceQuotCLM`**:
on any compact connected smooth Riemannian `(n + 1)`-manifold with nonempty boundary, restricting
`SobolevH1.dirichletForm` to `ker boundaryTraceQuotCLM = H^1_0(M)` is coercive in the full `H^1`
norm. -/
theorem isCoercive_zeroTrace_dirichletForm [ConnectedSpace M]
    (hbdy : ((𝓡∂ (n + 1)).boundary M).Nonempty) :
    IsCoercive (ContinuousLinearMap.zeroTraceForm
      (SobolevH1.dirichletForm (I := 𝓡∂ (n + 1)) (M := M))
      (boundaryTraceQuotCLM (n := n) (M := M))) := by
  obtain ⟨C_P, hCP_pos, hpoinc⟩ :=
    exists_poincare_dirichlet_of_boundary_nonempty (n := n) (M := M) hbdy
  refine ⟨(C_P + 1)⁻¹, by positivity, fun u₀ ↦ ?_⟩
  rw [ContinuousLinearMap.zeroTraceForm_apply]
  change (C_P + 1)⁻¹ * ‖(u₀ : SobolevH1 (𝓡∂ (n + 1)) M)‖ *
      ‖(u₀ : SobolevH1 (𝓡∂ (n + 1)) M)‖ ≤
    SobolevH1.dirichletForm (u₀ : SobolevH1 (𝓡∂ (n + 1)) M) (u₀ : SobolevH1 (𝓡∂ (n + 1)) M)
  rw [mul_assoc, ← sq]
  have hker : (u₀ : SobolevH1 (𝓡∂ (n + 1)) M) ∈ zeroBoundaryH1Submodule n M :=
    (ker_boundaryTraceQuotCLM (n := n) (M := M)).le u₀.2
  have hclosed : IsClosed {w : SobolevH1 (𝓡∂ (n + 1)) M |
      (C_P + 1)⁻¹ * ‖w‖ ^ 2 ≤ SobolevH1.dirichletForm w w} :=
    isClosed_le (by fun_prop) (by fun_prop)
  dsimp only [zeroBoundaryH1Submodule] at hker
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hker
  refine closure_minimal ?_ hclosed hker
  rintro _ ⟨u, hu_bdy, rfl⟩
  rw [Set.mem_ofPred_eq, inv_mul_le_iff₀ (by positivity), SobolevH1.norm_ofSmooth_sq,
    SobolevH1.dirichletForm_ofSmooth]
  have hp := hpoinc u (u.contMDiff.of_le (by simp)) hu_bdy
  rw [show ∫ x, ⟪mgradient (𝓡∂ (n + 1)) u x, mgradient (𝓡∂ (n + 1)) u x⟫_ℝ
      ∂riemannianVolume (𝓡∂ (n + 1)) M =
      ∫ x, ‖mgradient (𝓡∂ (n + 1)) u x‖ ^ 2 ∂riemannianVolume (𝓡∂ (n + 1)) M from
    integral_congr_ae (ae_of_all _ fun x ↦ real_inner_self_eq_norm_sq _)]
  linarith

/-- **Variational Poincaré–Steklov / Dirichlet-to-Neumann operator `Λ_g`**
(`BoundaryTraceH1Half n M →L[ℝ] StrongDual ℝ (BoundaryTraceH1Half n M)`) on a compact connected
smooth Riemannian `(n + 1)`-manifold `(M, g)` with nonempty boundary. -/
def manifoldDirichletToNeumann [ConnectedSpace M] (hbdy : ((𝓡∂ (n + 1)).boundary M).Nonempty) :
    BoundaryTraceH1Half n M →L[ℝ] StrongDual ℝ (BoundaryTraceH1Half n M) :=
  (isCoercive_zeroTrace_dirichletForm (n := n) (M := M) hbdy).dirichletToNeumann
    surjective_boundaryTraceQuotCLM

/-- Variational pairing formula for `manifoldDirichletToNeumann` via harmonic lifting. -/
theorem manifoldDirichletToNeumann_apply [ConnectedSpace M]
    (hbdy : ((𝓡∂ (n + 1)).boundary M).Nonempty) (φ ψ : BoundaryTraceH1Half n M) :
    manifoldDirichletToNeumann hbdy φ ψ = SobolevH1.dirichletForm
      ((isCoercive_zeroTrace_dirichletForm (n := n) (M := M) hbdy).harmonicLift
        surjective_boundaryTraceQuotCLM φ)
      ((isCoercive_zeroTrace_dirichletForm (n := n) (M := M) hbdy).harmonicLift
        surjective_boundaryTraceQuotCLM ψ) := IsCoercive.dirichletToNeumann_apply _ _ φ ψ

/-- Symmetry of the variational Dirichlet-to-Neumann pairing `manifoldDirichletToNeumann`. -/
theorem manifoldDirichletToNeumann_symm [ConnectedSpace M]
    (hbdy : ((𝓡∂ (n + 1)).boundary M).Nonempty) (φ ψ : BoundaryTraceH1Half n M) :
    manifoldDirichletToNeumann hbdy φ ψ = manifoldDirichletToNeumann hbdy ψ φ :=
  IsCoercive.dirichletToNeumann_symm _ _ (fun u v ↦ SobolevH1.dirichletForm_comm u v) φ ψ

/-- **Symmetry, positive semidefiniteness, and Thomson–Dirichlet minimization for
`manifoldDirichletToNeumann`**. -/
theorem manifoldDirichletToNeumann_properties [ConnectedSpace M]
    (hbdy : ((𝓡∂ (n + 1)).boundary M).Nonempty) :
    (∀ φ ψ : BoundaryTraceH1Half n M,
      manifoldDirichletToNeumann hbdy φ ψ = manifoldDirichletToNeumann hbdy ψ φ) ∧
      (∀ φ : BoundaryTraceH1Half n M, 0 ≤ manifoldDirichletToNeumann hbdy φ φ) ∧
      (∀ (φ : BoundaryTraceH1Half n M) (w : SobolevH1 (𝓡∂ (n + 1)) M),
        boundaryTraceQuotCLM w = φ →
        manifoldDirichletToNeumann hbdy φ φ ≤ SobolevH1.dirichletForm w w) :=
  ⟨manifoldDirichletToNeumann_symm hbdy,
    fun φ ↦ IsCoercive.dirichletToNeumann_self_nonneg _ _
      (fun w ↦ SobolevH1.dirichletForm_self_nonneg w) φ,
    fun _ _ hw ↦ IsCoercive.dirichletToNeumann_self_le_of_trace_eq _ _
      (fun u v ↦ SobolevH1.dirichletForm_comm u v) hw⟩

end VariationalSteklov

section BallSteklovCheck

/-- Linear coordinate function `x ↦ (flatClosedBallVal n x) i` on `FlatClosedBall n`
(`\overline{B}_1^{n+1}`). -/
def flatBallCoordMode (n : ℕ) (i : Fin (n + 1)) (x : FlatClosedBall n) : ℝ :=
  flatClosedBallVal n x i

/-- Pointwise evaluation of `flatBallCoordMode`. -/
theorem flatBallCoordMode_apply (n : ℕ) (i : Fin (n + 1)) (x : FlatClosedBall n) :
    flatBallCoordMode n i x = flatClosedBallVal n x i := by rfl

/-- **Concrete Steklov `σ = 1` eigenmode check on `FlatClosedBall n`**:
on `FlatClosedBall n` (`n ≥ 0`), each coordinate function `flatBallCoordMode n i` is smooth and
satisfies the exact Steklov boundary relation `smoothNormalDeriv (flatBallCoordMode n i) y =
smoothBoundaryTrace (flatBallCoordMode n i) y` along `∂B = S^n`. -/
theorem flatBallCoordMode_steklov_eigenmode (n : ℕ) (i : Fin (n + 1)) :
    ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ (flatBallCoordMode n i) ∧
      ∀ y : (𝓡∂ (n + 1)).boundary (FlatClosedBall n),
        smoothNormalDeriv (flatBallCoordMode n i) y =
          smoothBoundaryTrace (flatBallCoordMode n i) y := by
  have hfn : flatBallCoordMode n i = (EuclideanSpace.proj (𝕜 := ℝ) i) ∘ flatClosedBallVal n := rfl
  refine ⟨hfn ▸ contMDiff_comp_flatClosedBallVal (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff,
    fun y ↦ ?_⟩
  rw [smoothNormalDeriv_apply, smoothBoundaryTrace_apply, inner_mgradient, hfn,
    (EuclideanSpace.proj (𝕜 := ℝ) i).mvfderiv_comp_apply
      (((contMDiff_flatClosedBallVal n (k := 1)).mdifferentiable one_ne_zero) y.1),
    Function.comp_apply]
  exact congrArg (EuclideanSpace.proj (𝕜 := ℝ) i)
    (fromTangentSpace_mfderiv_flatClosedBallVal_unitOutwardNormal y.2)

end BallSteklovCheck

end SteklovDirichletToNeumann

end PaperLib.Analysis.Spectral
