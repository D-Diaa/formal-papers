/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.DiscreteSubset
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Function
public import TauCeti.RingTheory.MvPolynomial.Jacobian.Basic

import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.LocallyConvex.HahnBanach
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Connected.TotallyDisconnected
import TauCeti.Analysis.MvPolynomial.Jacobian
import TauCeti.Geometry.RealAlgebraic.CAD.Existence
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Components
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Image

/-!
# Discrete Semialgebraic Sets, Inverse-Function Local Isolation, and Full-Rank Zero-Locus Finiteness

This module establishes the topological and differential isolation principles connecting discrete
semialgebraic sets, injective-derivative local injectivity, and finiteness of full-column-rank
real algebraic and semialgebraic solution sets:

1. **Discrete semialgebraic sets are finite**
   (`TauCeti.IsSemialgebraic.finite_of_discreteTopology`,
   `TauCeti.IsSemialgebraic.finite_of_isDiscrete`,
   `TauCeti.IsSemialgebraic.finite_iff_discreteTopology`,
   `TauCeti.IsSemialgebraic.finite_iff_isDiscrete`,
   `TauCeti.IsSemialgebraic.finite_of_forall_nhds_eq_singleton`):
   by `TauCeti.IsSemialgebraic.finite_image_connectedComponentIn`, every semialgebraic subset
   `s ⊆ σ → ℝ` (`[Finite σ]`) has only finitely many connected components; when `s` is discrete,
   each connected component of `s` is a singleton, so `s` is finite. Finite subsets of `Fin n → ℝ`
   are discrete and semialgebraic (`RealAlgebraic.isSemialgebraic_and_isDiscrete_of_finite`,
   `RealAlgebraic.isSemialgebraic_and_isDiscrete_pair_fin`), whereas the discrete infinite lattice
   ray `Set.range (fun k : ℕ ↦ fun _ : Fin 1 ↦ (k : ℝ))` fails to be semialgebraic
   (`RealAlgebraic.not_isSemialgebraic_range_natCast`).

2. **Inverse-function local isolation from injective derivative**
   (`HasStrictFDerivAt.exists_nhds_injOn_of_ker_eq_bot`,
   `HasStrictFDerivAt.exists_nhds_injOn_of_injective`,
   `ContDiffAt.exists_nhds_injOn_of_ker_fderiv_eq_bot`):
   over `𝕜` (`[RCLike 𝕜]`), if `E` is finite-dimensional, `F` is an arbitrary `𝕜`-normed space, and
   `f : E → F` has strict Fréchet derivative `f'` at `x` with `LinearMap.ker (f' : E →ₗ[𝕜] F) = ⊥`
   (equivalently `Function.Injective f'`), then `f'` admits a continuous linear left inverse
   `L : F →L[𝕜] E` by finite-dimensional complementability
   (`Submodule.ClosedComplemented.of_finiteDimensional`), and applying
   `HasStrictFDerivAt.toOpenPartialHomeomorph` to `L ∘ f` produces a neighborhood `U ∈ 𝓝 x` on
   which `f` is injective. Specializing to polynomial families `P` identifies
   `LinearMap.ker (fderiv 𝕜 (fun y i ↦ MvPolynomial.eval y (P i)) x : ... ) = ⊥` with full column
   rank of `TauCeti.jacobiMatrixAt P x`
   (`MvPolynomial.ker_fderiv_eval_family_eq_bot_iff_rank_eq_card`,
   `MvPolynomial.ker_fderiv_eval_family_eq_bot_iff_rank_eq`,
   `MvPolynomial.exists_nhds_injOn_eval_family_of_rank_eq`).

3. **Semialgebraic full-rank zero-locus finiteness**
   (`TauCeti.IsSemialgebraic.finite_of_hasStrictFDerivAt_of_ker_eq_bot`,
   `TauCeti.IsSemialgebraic.finite_of_contDiffAt_of_ker_fderiv_eq_bot`,
   `TauCeti.IsSemialgebraicOn.finite_inter_preimage_singleton_of_contDiffAt`,
   `TauCeti.IsSemialgebraic.finite_setOf_eval_eq_of_rank_eq`,
   `TauCeti.IsSemialgebraic.finite_setOf_eval_eq_and_rank_eq`):
   any semialgebraic set `s ⊆ σ → ℝ` on which a `C^1` map `f` is constant and has injective
   derivative is discrete, hence finite. In particular, for any semialgebraic domain `U ⊆ ℝ^n` and
   polynomial family `P : Fin m → MvPolynomial (Fin n) ℝ`, the full-column-rank solution locus
   `{x ∈ U | (∀ i, eval x (P i) = c₀ i) ∧ (jacobiMatrixAt P x).rank = n}` is both semialgebraic
   and finite. A smooth transcendental witness `RealAlgebraic.expTrigWitness` on the open positive
   orthant `{x : Fin 3 → ℝ | ∀ i, 0 < x i}` satisfies `LinearMap.ker (fderiv ℝ f x) = ⊥`
   everywhere yet has infinitely many zeros `(1, 2π(k + 1), 1)` (`k : ℕ`), proving sharpness of the
   semialgebraicity hypothesis (`RealAlgebraic.not_isSemialgebraic_expTrigWitness_zeroLocus`).

## Main declarations

- `TauCeti.IsSemialgebraic.finite_of_discreteTopology`,
  `TauCeti.IsSemialgebraic.finite_of_isDiscrete`,
  `TauCeti.IsSemialgebraic.finite_iff_discreteTopology`,
  `TauCeti.IsSemialgebraic.finite_iff_isDiscrete`,
  `TauCeti.IsSemialgebraic.finite_of_forall_nhds_eq_singleton`,
  `RealAlgebraic.not_isSemialgebraic_range_natCast`
- `HasStrictFDerivAt.exists_nhds_injOn_of_ker_eq_bot`,
  `HasStrictFDerivAt.exists_nhds_injOn_of_injective`,
  `ContDiffAt.exists_nhds_injOn_of_ker_fderiv_eq_bot`,
  `MvPolynomial.hasStrictFDerivAt_eval`,
  `MvPolynomial.hasStrictFDerivAt_eval_family`,
  `MvPolynomial.ker_fderiv_eval_family_eq_bot_iff_rank_eq_card`,
  `MvPolynomial.ker_fderiv_eval_family_eq_bot_iff_rank_eq`,
  `MvPolynomial.exists_nhds_injOn_eval_family_of_rank_eq_card`,
  `MvPolynomial.exists_nhds_injOn_eval_family_of_rank_eq`
- `TauCeti.IsSemialgebraic.finite_of_hasStrictFDerivAt_of_ker_eq_bot`,
  `TauCeti.IsSemialgebraic.finite_of_contDiffAt_of_ker_fderiv_eq_bot`,
  `TauCeti.IsSemialgebraicOn.finite_inter_preimage_singleton_of_contDiffAt`,
  `RealAlgebraic.isSemialgebraic_setOf_rank_jacobiMatrixAt_eq_card`,
  `RealAlgebraic.isSemialgebraic_setOf_rank_jacobiMatrixAt_eq`,
  `TauCeti.IsSemialgebraic.finite_setOf_eval_eq_of_rank_eq_card`,
  `TauCeti.IsSemialgebraic.finite_setOf_eval_eq_of_rank_eq`,
  `TauCeti.IsSemialgebraic.finite_setOf_eval_eq_and_rank_eq`,
  `RealAlgebraic.expTrigWitness`,
  `RealAlgebraic.not_isSemialgebraic_expTrigWitness_zeroLocus`,
  `RealAlgebraic.not_isSemialgebraicOn_expTrigWitness`
-/

@[expose] public section

open Filter MvPolynomial Set TauCeti Topology

/-! ### 1. Discrete Semialgebraic Sets Are Finite -/

section DiscreteSemialgebraic

variable {σ : Type*} [Finite σ] {s : Set (σ → ℝ)}

namespace TauCeti.IsSemialgebraic

/-- A semialgebraic subset of a finite-dimensional real coordinate space `σ → ℝ` whose subspace
topology is discrete is finite. -/
theorem finite_of_discreteTopology (hs : IsSemialgebraic s) [DiscreteTopology s] : s.Finite := by
  have hcc : ∀ x ∈ s, _root_.connectedComponentIn s x = {x} := by
    intro x hx
    rw [connectedComponentIn_eq_image hx, connectedComponent_eq_singleton, image_singleton]
  have hinj : Set.InjOn (_root_.connectedComponentIn s) s := by
    intro x hx y hy hxy
    rw [hcc x hx, hcc y hy] at hxy
    exact singleton_eq_singleton_iff.mp hxy
  exact Set.Finite.of_finite_image hs.finite_image_connectedComponentIn hinj

/-- A discrete semialgebraic subset of `σ → ℝ` (`[Finite σ]`) is finite. -/
theorem finite_of_isDiscrete (hs : IsSemialgebraic s) (hd : IsDiscrete s) : s.Finite := by
  have : DiscreteTopology s := hd.to_subtype
  exact hs.finite_of_discreteTopology

/-- A semialgebraic subset of `σ → ℝ` (`[Finite σ]`) is finite if and only if its subspace
topology is discrete. -/
theorem finite_iff_discreteTopology (hs : IsSemialgebraic s) : s.Finite ↔ DiscreteTopology s := by
  refine ⟨fun hfin ↦ ?_, fun _ ↦ hs.finite_of_discreteTopology⟩
  have : Finite s := hfin.to_subtype
  exact inferInstance

/-- A semialgebraic subset of `σ → ℝ` (`[Finite σ]`) is finite if and only if it is discrete. -/
theorem finite_iff_isDiscrete (hs : IsSemialgebraic s) : s.Finite ↔ IsDiscrete s := by
  rw [isDiscrete_iff_discreteTopology, hs.finite_iff_discreteTopology]

/-- A semialgebraic subset `s ⊆ σ → ℝ` (`[Finite σ]`) whose points are all isolated in `s` by
ambient neighborhoods (`∀ x ∈ s, ∃ U ∈ 𝓝 x, s ∩ U = {x}`) is finite. -/
theorem finite_of_forall_nhds_eq_singleton (hs : IsSemialgebraic s)
    (hiso : ∀ x ∈ s, ∃ U ∈ 𝓝 x, s ∩ U = {x}) : s.Finite := by
  have hd : DiscreteTopology s := by
    rw [discreteTopology_subtype_iff']
    intro x hx
    obtain ⟨U, hU, hUx⟩ := hiso x hx
    obtain ⟨V, hVU, hVo, hxV⟩ := mem_nhds_iff.mp hU
    refine ⟨V, hVo, subset_antisymm ?_ (singleton_subset_iff.mpr ⟨hxV, hx⟩)⟩
    intro y ⟨hyV, hys⟩
    have hyU : y ∈ s ∩ U := ⟨hys, hVU hyV⟩
    rwa [hUx] at hyU
  exact hs.finite_of_discreteTopology

end TauCeti.IsSemialgebraic

namespace RealAlgebraic

/-- Every finite subset of `σ → ℝ` (`[Finite σ]`) is both semialgebraic and discrete. -/
theorem isSemialgebraic_and_isDiscrete_of_finite (hs : s.Finite) :
    IsSemialgebraic s ∧ IsDiscrete s := by
  refine ⟨hs.isSemialgebraic, ?_⟩
  have : Finite s := hs.to_subtype
  exact ⟨inferInstance⟩

/-- Concrete finite witness: `{0, fun _ : Fin n ↦ 1}` is semialgebraic and discrete in
`Fin n → ℝ`. -/
theorem isSemialgebraic_and_isDiscrete_pair_fin (n : ℕ) :
    IsSemialgebraic ({0, fun _ : Fin n ↦ (1 : ℝ)} : Set (Fin n → ℝ)) ∧
      IsDiscrete ({0, fun _ : Fin n ↦ (1 : ℝ)} : Set (Fin n → ℝ)) :=
  isSemialgebraic_and_isDiscrete_of_finite
    ((Set.finite_singleton _).insert (0 : Fin n → ℝ))

/-- The natural-number ray `Set.range (fun k : ℕ ↦ fun _ : Fin 1 ↦ (k : ℝ))` in `Fin 1 → ℝ` is
discrete. -/
theorem isDiscrete_range_natCast :
    IsDiscrete (Set.range (fun k : ℕ ↦ fun _ : Fin 1 ↦ (k : ℝ))) := by
  rw [isDiscrete_iff_discreteTopology, discreteTopology_subtype_iff']
  rintro x ⟨k, rfl⟩
  refine ⟨Metric.ball (fun _ : Fin 1 ↦ (k : ℝ)) (1 / 2), Metric.isOpen_ball, ?_⟩
  refine subset_antisymm ?_ (singleton_subset_iff.mpr
    ⟨Metric.mem_ball_self (by norm_num), ⟨k, rfl⟩⟩)
  rintro y ⟨hym, ⟨m, rfl⟩⟩
  rw [Metric.mem_ball, dist_pi_lt_iff (by norm_num)] at hym
  have h0 : |(m : ℝ) - (k : ℝ)| < 1 / 2 := by simpa [Real.dist_eq] using hym 0
  have hmk : m = k := by
    rcases lt_trichotomy m k with hlt | rfl | hgt
    · have h1 : (m : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      rw [abs_of_neg (by linarith)] at h0
      linarith
    · rfl
    · have h1 : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
      rw [abs_of_pos (by linarith)] at h0
      linarith
  simp [hmk]

/-- The natural-number ray `Set.range (fun k : ℕ ↦ fun _ : Fin 1 ↦ (k : ℝ))` in `Fin 1 → ℝ` is
infinite. -/
theorem infinite_range_natCast :
    (Set.range (fun k : ℕ ↦ fun _ : Fin 1 ↦ (k : ℝ))).Infinite := by
  refine Set.infinite_range_of_injective fun a b hab ↦ ?_
  exact Nat.cast_injective (congrFun hab 0)

/-- Separation witness: the discrete infinite subset
`Set.range (fun k : ℕ ↦ fun _ : Fin 1 ↦ (k : ℝ))` of `Fin 1 → ℝ` is not semialgebraic. -/
theorem not_isSemialgebraic_range_natCast :
    ¬ IsSemialgebraic (Set.range (fun k : ℕ ↦ fun _ : Fin 1 ↦ (k : ℝ))) :=
  fun hs ↦ infinite_range_natCast (hs.finite_of_isDiscrete isDiscrete_range_natCast)

end RealAlgebraic

end DiscreteSemialgebraic

/-! ### 2. Inverse-Function Local Isolation from Injective Derivative -/

namespace HasStrictFDerivAt

section LocalIsolation

variable {𝕜 : Type*} [RCLike 𝕜]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- **Inverse-function local isolation**: if `f : E → F` has strict Fréchet derivative `f'` at `x`
on a finite-dimensional `𝕜`-normed space `E` (`[RCLike 𝕜]`) into any `𝕜`-normed space `F`, and
`LinearMap.ker (f' : E →ₗ[𝕜] F) = ⊥`, then `f` is injective on some neighborhood of `x`. -/
theorem exists_nhds_injOn_of_ker_eq_bot {f : E → F} {f' : E →L[𝕜] F} {x : E}
    (hf : HasStrictFDerivAt f f' x) (hker : LinearMap.ker (f' : E →ₗ[𝕜] F) = ⊥) :
    ∃ U ∈ 𝓝 x, Set.InjOn f U := by
  have : CompleteSpace E := FiniteDimensional.completeSpace 𝕜 E
  let R := LinearMap.range (f' : E →ₗ[𝕜] F)
  have hfin : FiniteDimensional 𝕜 R := (f' : E →ₗ[𝕜] F).finiteDimensional_range
  obtain ⟨P, hP⟩ := Submodule.ClosedComplemented.of_finiteDimensional R
  let e : E ≃ₗ[𝕜] R := LinearEquiv.ofInjective (f' : E →ₗ[𝕜] F) (LinearMap.ker_eq_bot.mp hker)
  let L : F →L[𝕜] E := e.symm.toLinearMap.toContinuousLinearMap.comp P
  have hL : L.comp f' = ContinuousLinearMap.id 𝕜 E := by
    ext v
    have hv : f' v = (e v : F) := rfl
    simp only [ContinuousLinearMap.comp_apply, L, LinearMap.coe_toContinuousLinearMap',
      LinearEquiv.coe_coe, ContinuousLinearMap.id_apply]
    rw [hv, hP (e v)]
    exact e.symm_apply_apply v
  have hcomp : HasStrictFDerivAt (fun y ↦ L (f y))
      (((ContinuousLinearEquiv.refl 𝕜 E) : E ≃L[𝕜] E) : E →L[𝕜] E) x := by
    simpa [hL] using L.hasStrictFDerivAt.comp x hf
  let φ := hcomp.toOpenPartialHomeomorph (fun y ↦ L (f y))
  refine ⟨φ.source, φ.open_source.mem_nhds hcomp.mem_toOpenPartialHomeomorph_source, ?_⟩
  intro y hy z hz hyz
  exact φ.injOn hy hz (by simpa [φ] using congrArg L hyz)

/-- Variant of `HasStrictFDerivAt.exists_nhds_injOn_of_ker_eq_bot` taking
`Function.Injective f'`. -/
theorem exists_nhds_injOn_of_injective {f : E → F} {f' : E →L[𝕜] F} {x : E}
    (hf : HasStrictFDerivAt f f' x) (hinj : Function.Injective f') :
    ∃ U ∈ 𝓝 x, Set.InjOn f U :=
  hf.exists_nhds_injOn_of_ker_eq_bot (LinearMap.ker_eq_bot.mpr hinj)

end LocalIsolation

end HasStrictFDerivAt

namespace ContDiffAt

section LocalIsolation

variable {𝕜 : Type*} [RCLike 𝕜]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- If `f : E → F` is `C^n` (`n ≠ 0`) at `x` on a finite-dimensional `𝕜`-normed space `E` and
`LinearMap.ker (fderiv 𝕜 f x : E →ₗ[𝕜] F) = ⊥`, then `f` is injective on some neighborhood of
`x`. -/
theorem exists_nhds_injOn_of_ker_fderiv_eq_bot {f : E → F} {x : E} {n : WithTop ℕ∞}
    (hf : ContDiffAt 𝕜 n f x) (hn : n ≠ 0)
    (hker : LinearMap.ker (fderiv 𝕜 f x : E →ₗ[𝕜] F) = ⊥) :
    ∃ U ∈ 𝓝 x, Set.InjOn f U :=
  (hf.hasStrictFDerivAt (hf.differentiableAt hn).hasFDerivAt hn).exists_nhds_injOn_of_ker_eq_bot
    hker

end LocalIsolation

end ContDiffAt

namespace MvPolynomial

/-- Polynomial evaluation on `σ → 𝕜` (`[Fintype σ]`) is strictly Fréchet differentiable at every
point, with derivative given by the evaluated formal partial derivatives. -/
theorem hasStrictFDerivAt_eval {𝕜 σ : Type*} [NontriviallyNormedField 𝕜] [Fintype σ]
    (p : MvPolynomial σ 𝕜) (x : σ → 𝕜) :
    HasStrictFDerivAt (fun y ↦ eval y p)
      (∑ j, eval x (pderiv j p) • (ContinuousLinearMap.proj j : (σ → 𝕜) →L[𝕜] 𝕜)) x := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a =>
    convert hasStrictFDerivAt_const (𝕜 := 𝕜) a x using 1
    · ext y; simp
    · ext y; simp
  | add p q hp hq =>
    convert hp.add hq using 1
    · ext y; simp
    · ext y; simp [Finset.sum_add_distrib, add_mul]
  | mul_X p i hp =>
    convert hp.mul (hasStrictFDerivAt_apply i x) using 1
    · ext y; simp
    · ext y
      simp [Finset.sum_add_distrib, mul_add, Finset.mul_sum, Pi.single_apply, apply_ite,
        mul_comm, mul_left_comm]

end MvPolynomial

namespace MvPolynomial

section PolynomialJacobianIsolation

/-- The evaluation map of a finite family of multivariate polynomials is strictly Fréchet
differentiable at every point, with derivative equal to its formal Jacobian. -/
theorem hasStrictFDerivAt_eval_family {𝕜 σ ι : Type*} [NontriviallyNormedField 𝕜] [Fintype σ]
    (p : ι → MvPolynomial σ 𝕜) (x : σ → 𝕜) :
    HasStrictFDerivAt (fun y i ↦ eval y (p i))
      (ContinuousLinearMap.pi fun i ↦
        ∑ j, eval x (pderiv j (p i)) • (ContinuousLinearMap.proj j : (σ → 𝕜) →L[𝕜] 𝕜)) x :=
  hasStrictFDerivAt_pi.mpr fun i ↦ (p i).hasStrictFDerivAt_eval x

/-- The Fréchet derivative of a polynomial family `p : ι → MvPolynomial σ 𝕜` (`[Fintype σ]`) at
`x` has trivial kernel if and only if `TauCeti.jacobiMatrixAt p x` has full column rank
`Fintype.card σ`. -/
theorem ker_fderiv_eval_family_eq_bot_iff_rank_eq_card {𝕜 σ ι : Type*} [NontriviallyNormedField 𝕜]
    [Fintype σ] (p : ι → MvPolynomial σ 𝕜) (x : σ → 𝕜) :
    LinearMap.ker (fderiv 𝕜 (fun y i ↦ eval y (p i)) x : (σ → 𝕜) →ₗ[𝕜] (ι → 𝕜)) = ⊥ ↔
      (jacobiMatrixAt p x).rank = Fintype.card σ := by
  rw [fderiv_eval_family]
  have h := LinearMap.finrank_range_add_finrank_ker (jacobiMatrixAt p x).mulVecLin
  rw [Module.finrank_fintype_fun_eq_card] at h
  rw [Matrix.rank, ← Submodule.finrank_eq_zero]
  omega

/-- Specialization of `MvPolynomial.ker_fderiv_eval_family_eq_bot_iff_rank_eq_card` to `Fin n`
and `Fin m`. -/
theorem ker_fderiv_eval_family_eq_bot_iff_rank_eq {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {n m : ℕ} (P : Fin m → MvPolynomial (Fin n) 𝕜) (x : Fin n → 𝕜) :
    LinearMap.ker
      (fderiv 𝕜 (fun y i ↦ eval y (P i)) x : (Fin n → 𝕜) →ₗ[𝕜] (Fin m → 𝕜)) = ⊥ ↔
        (jacobiMatrixAt P x).rank = n := by
  simpa [Fintype.card_fin] using ker_fderiv_eval_family_eq_bot_iff_rank_eq_card P x

/-- A polynomial map `y ↦ fun i ↦ eval y (p i)` (`[Fintype σ]`, `[Finite ι]`, `[RCLike 𝕜]`) is
locally injective near any point `x` where `(TauCeti.jacobiMatrixAt p x).rank = Fintype.card σ`.
-/
theorem exists_nhds_injOn_eval_family_of_rank_eq_card {𝕜 σ ι : Type*} [RCLike 𝕜]
    [Fintype σ] [Finite ι] (p : ι → MvPolynomial σ 𝕜) {x : σ → 𝕜}
    (hrank : (jacobiMatrixAt p x).rank = Fintype.card σ) :
    ∃ U ∈ 𝓝 x, Set.InjOn (fun y i ↦ eval y (p i)) U := by
  let _ : Fintype ι := Fintype.ofFinite ι
  have hfd := hasStrictFDerivAt_eval_family p x
  have hker : LinearMap.ker (fderiv 𝕜 (fun y i ↦ eval y (p i)) x : (σ → 𝕜) →ₗ[𝕜] (ι → 𝕜)) = ⊥ :=
    (ker_fderiv_eval_family_eq_bot_iff_rank_eq_card p x).mpr hrank
  rw [hfd.hasFDerivAt.fderiv] at hker
  exact hfd.exists_nhds_injOn_of_ker_eq_bot hker

/-- Specialization of `MvPolynomial.exists_nhds_injOn_eval_family_of_rank_eq_card` to `Fin n`
and `Fin m`. -/
theorem exists_nhds_injOn_eval_family_of_rank_eq {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ}
    (P : Fin m → MvPolynomial (Fin n) 𝕜) {x : Fin n → 𝕜}
    (hrank : (jacobiMatrixAt P x).rank = n) :
    ∃ U ∈ 𝓝 x, Set.InjOn (fun y i ↦ eval y (P i)) U :=
  exists_nhds_injOn_eval_family_of_rank_eq_card P (by simpa [Fintype.card_fin] using hrank)

end PolynomialJacobianIsolation

end MvPolynomial

/-! ### 3. Semialgebraic Full-Rank Zero-Locus Finiteness Theorem -/

section FullRankFiniteness

namespace TauCeti.IsSemialgebraic

/-- Any semialgebraic subset `s ⊆ σ → ℝ` (`[Finite σ]`) on which a map `f : (σ → ℝ) → F` is
constant and strictly differentiable with injective derivative at every point of `s` is finite. -/
theorem finite_of_hasStrictFDerivAt_of_ker_eq_bot
    {σ F : Type*} [Finite σ] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : Set (σ → ℝ)} (hs : IsSemialgebraic s) {f : (σ → ℝ) → F} {c₀ : F}
    (hf : ∀ x ∈ s, ∃ f' : (σ → ℝ) →L[ℝ] F,
      HasStrictFDerivAt f f' x ∧ LinearMap.ker (f' : (σ → ℝ) →ₗ[ℝ] F) = ⊥)
    (hconst : ∀ x ∈ s, f x = c₀) : s.Finite := by
  let _ : Fintype σ := Fintype.ofFinite σ
  refine hs.finite_of_forall_nhds_eq_singleton fun x hx ↦ ?_
  obtain ⟨f', hfd, hker⟩ := hf x hx
  obtain ⟨U, hU, hinj⟩ := hfd.exists_nhds_injOn_of_ker_eq_bot hker
  refine ⟨U, hU, subset_antisymm ?_ (singleton_subset_iff.mpr ⟨hx, mem_of_mem_nhds hU⟩)⟩
  rintro y ⟨hys, hyU⟩
  exact hinj hyU (mem_of_mem_nhds hU) ((hconst y hys).trans (hconst x hx).symm)

/-- **Semialgebraic full-rank level-set finiteness**: if `s ⊆ σ → ℝ` (`[Fintype σ]`) is
semialgebraic, `f : (σ → ℝ) → F` is constant on `s`, and at every `x ∈ s` the map `f` is `C^1`
with `LinearMap.ker (fderiv ℝ f x : (σ → ℝ) →ₗ[ℝ] F) = ⊥`, then `s` is finite. -/
theorem finite_of_contDiffAt_of_ker_fderiv_eq_bot
    {σ F : Type*} [Fintype σ] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : Set (σ → ℝ)} (hs : IsSemialgebraic s) {f : (σ → ℝ) → F} {c₀ : F}
    (hf : ∀ x ∈ s, ContDiffAt ℝ 1 f x ∧
      LinearMap.ker (fderiv ℝ f x : (σ → ℝ) →ₗ[ℝ] F) = ⊥)
    (hconst : ∀ x ∈ s, f x = c₀) : s.Finite := by
  refine hs.finite_of_hasStrictFDerivAt_of_ker_eq_bot (fun x hx ↦ ?_) hconst
  obtain ⟨hcd, hker⟩ := hf x hx
  exact ⟨fderiv ℝ f x, hcd.hasStrictFDerivAt (hcd.differentiableAt one_ne_zero).hasFDerivAt
    one_ne_zero, hker⟩

end TauCeti.IsSemialgebraic

namespace TauCeti.IsSemialgebraicOn

/-- Any fiber `U ∩ f ⁻¹' {c₀}` of a `C^1` semialgebraic function `f : (σ → ℝ) → (τ → ℝ)`
(`[Fintype σ]`, `[Fintype τ]`) whose derivative has trivial kernel along that fiber is finite. -/
theorem finite_inter_preimage_singleton_of_contDiffAt
    {σ τ : Type*} [Fintype σ] [Fintype τ] {U : Set (σ → ℝ)} {f : (σ → ℝ) → (τ → ℝ)}
    (hf : IsSemialgebraicOn f U) (c₀ : τ → ℝ)
    (hreg : ∀ x ∈ U, f x = c₀ → ContDiffAt ℝ 1 f x ∧
      LinearMap.ker (fderiv ℝ f x : (σ → ℝ) →ₗ[ℝ] (τ → ℝ)) = ⊥) :
    (U ∩ f ⁻¹' {c₀}).Finite := by
  have hs : IsSemialgebraic (U ∩ f ⁻¹' {c₀}) :=
    hf.isSemialgebraic_inter_preimage (isSemialgebraic_singleton c₀)
  exact hs.finite_of_contDiffAt_of_ker_fderiv_eq_bot (fun x hx ↦ hreg x hx.1 hx.2) fun _ hx ↦ hx.2

end TauCeti.IsSemialgebraicOn

namespace RealAlgebraic

/-- The locus where the Jacobian matrix `TauCeti.jacobiMatrixAt p x` of a finite polynomial family
`p : ι → MvPolynomial σ ℝ` (`[Fintype σ]`, `[Finite ι]`) has full column rank `Fintype.card σ` is
semialgebraic. -/
theorem isSemialgebraic_setOf_rank_jacobiMatrixAt_eq_card {σ ι : Type*} [Fintype σ] [Finite ι]
    (p : ι → MvPolynomial σ ℝ) :
    IsSemialgebraic {x : σ → ℝ | (jacobiMatrixAt p x).rank = Fintype.card σ} := by
  let S : Set (σ ⊕ σ → ℝ) :=
    {z | (∀ i : ι, ∑ j : σ, eval (z ∘ Sum.inl) (pderiv j (p i)) * z (.inr j) = 0) →
      ∀ j : σ, z (.inr j) = 0}
  have hlin (i : ι) : IsSemialgebraic
      {z : σ ⊕ σ → ℝ | ∑ j : σ, eval (z ∘ Sum.inl) (pderiv j (p i)) * z (.inr j) = 0} := by
    let q : MvPolynomial (σ ⊕ σ) ℝ :=
      ∑ j : σ, MvPolynomial.rename Sum.inl (pderiv j (p i)) * X (.inr j)
    convert isSemialgebraic_eval_eq_zero q using 1
    ext z
    simp [q, map_sum, map_mul, eval_rename, eval_X, Function.comp_def]
  have hcond : IsSemialgebraic
      {z : σ ⊕ σ → ℝ | ∀ i : ι, ∑ j : σ, eval (z ∘ Sum.inl) (pderiv j (p i)) * z (.inr j) = 0} := by
    convert IsSemialgebraic.iInter hlin using 1
    ext z
    simp
  have hz : IsSemialgebraic {z : σ ⊕ σ → ℝ | ∀ j : σ, z (.inr j) = 0} := by
    convert IsSemialgebraic.iInter fun j : σ ↦
      isSemialgebraic_eval_eq_zero (X (.inr j) : MvPolynomial (σ ⊕ σ) ℝ) using 1
    ext z
    simp
  have hS : IsSemialgebraic S := by
    convert hcond.compl.union hz using 1
    ext z
    simp [S, imp_iff_not_or]
  convert hS.setOf_forall_sumElim using 1
  ext x
  have hker : (jacobiMatrixAt p x).rank = Fintype.card σ ↔
      LinearMap.ker (jacobiMatrixAt p x).mulVecLin = ⊥ := by
    have h := LinearMap.finrank_range_add_finrank_ker (jacobiMatrixAt p x).mulVecLin
    rw [Module.finrank_fintype_fun_eq_card] at h
    rw [Matrix.rank, ← Submodule.finrank_eq_zero]
    omega
  simp only [mem_ofPred_eq, hker, LinearMap.ker_eq_bot', S, Sum.elim_comp_inl, Sum.elim_inr,
    funext_iff, Pi.zero_apply]
  refine forall_congr' fun v ↦ imp_congr ?_ Iff.rfl
  simp [Matrix.mulVec, dotProduct]

/-- Specialization of `RealAlgebraic.isSemialgebraic_setOf_rank_jacobiMatrixAt_eq_card` to
`Fin n` and `Fin m`. -/
theorem isSemialgebraic_setOf_rank_jacobiMatrixAt_eq {n m : ℕ}
    (P : Fin m → MvPolynomial (Fin n) ℝ) :
    IsSemialgebraic {x : Fin n → ℝ | (jacobiMatrixAt P x).rank = n} := by
  simpa [Fintype.card_fin] using isSemialgebraic_setOf_rank_jacobiMatrixAt_eq_card P

end RealAlgebraic

namespace TauCeti.IsSemialgebraic

/-- Intersecting a semialgebraic set `U ⊆ σ → R` with the level set of finitely many polynomials
`P : ι → MvPolynomial σ R` yields a semialgebraic set. -/
theorem isSemialgebraic_inter_setOf_eval_eq {σ ι R : Type*}
    [CommRing R] [LinearOrder R] [Finite ι] {U : Set (σ → R)} (hU : IsSemialgebraic U)
    (P : ι → MvPolynomial σ R) (c₀ : ι → R) :
    IsSemialgebraic {x ∈ U | ∀ i, eval x (P i) = c₀ i} := by
  convert hU.inter (IsSemialgebraic.iInter fun i ↦
    isSemialgebraic_eval_eq_zero (P i - C (c₀ i))) using 1
  ext x
  simp [sub_eq_zero]

/-- **Polynomial full-rank level-set finiteness**: if `U ⊆ σ → ℝ` (`[Fintype σ]`) is semialgebraic
and `P : ι → MvPolynomial σ ℝ` (`[Finite ι]`) has full Jacobian column rank
`(TauCeti.jacobiMatrixAt P x).rank = Fintype.card σ` at every `x ∈ U` satisfying
`∀ i, eval x (P i) = c₀ i`, then `{x ∈ U | ∀ i, eval x (P i) = c₀ i}` is finite. -/
theorem finite_setOf_eval_eq_of_rank_eq_card {σ ι : Type*}
    [Fintype σ] [Finite ι] {U : Set (σ → ℝ)} (hU : IsSemialgebraic U)
    (P : ι → MvPolynomial σ ℝ) (c₀ : ι → ℝ)
    (hrank : ∀ x ∈ U, (∀ i, eval x (P i) = c₀ i) →
      (jacobiMatrixAt P x).rank = Fintype.card σ) :
    {x ∈ U | ∀ i, eval x (P i) = c₀ i}.Finite := by
  have hs : IsSemialgebraic {x ∈ U | ∀ i, eval x (P i) = c₀ i} :=
    hU.isSemialgebraic_inter_setOf_eval_eq P c₀
  refine hs.finite_of_forall_nhds_eq_singleton fun x hx ↦ ?_
  have hinj_aux : ∃ V ∈ 𝓝 x, Set.InjOn (fun y i ↦ eval y (P i)) V := by
    have := Fintype.ofFinite ι
    exact MvPolynomial.exists_nhds_injOn_eval_family_of_rank_eq_card P (hrank x hx.1 hx.2)
  obtain ⟨V, hV, hinj⟩ := hinj_aux
  refine ⟨V, hV, subset_antisymm ?_ (singleton_subset_iff.mpr ⟨hx, mem_of_mem_nhds hV⟩)⟩
  rintro y ⟨hy, hyV⟩
  refine hinj hyV (mem_of_mem_nhds hV) (funext fun i ↦ ?_)
  exact (hy.2 i).trans (hx.2 i).symm

/-- Specialization of `TauCeti.IsSemialgebraic.finite_setOf_eval_eq_of_rank_eq_card` to `Fin n`
and `Fin m`. -/
theorem finite_setOf_eval_eq_of_rank_eq {n m : ℕ}
    {U : Set (Fin n → ℝ)} (hU : IsSemialgebraic U)
    (P : Fin m → MvPolynomial (Fin n) ℝ) (c₀ : Fin m → ℝ)
    (hrank : ∀ x ∈ U, (∀ i, eval x (P i) = c₀ i) → (jacobiMatrixAt P x).rank = n) :
    {x ∈ U | ∀ i, eval x (P i) = c₀ i}.Finite :=
  hU.finite_setOf_eval_eq_of_rank_eq_card P c₀ fun x hxU hxP ↦ by
    simpa [Fintype.card_fin] using hrank x hxU hxP

/-- Even without a global rank assumption on all solutions, the nondegenerate full-column-rank
solution locus `{x ∈ U | (∀ i, eval x (P i) = c₀ i) ∧ (jacobiMatrixAt P x).rank = n}` inside any
semialgebraic set `U ⊆ Fin n → ℝ` is both semialgebraic and finite. -/
theorem finite_setOf_eval_eq_and_rank_eq {n m : ℕ}
    {U : Set (Fin n → ℝ)} (hU : IsSemialgebraic U)
    (P : Fin m → MvPolynomial (Fin n) ℝ) (c₀ : Fin m → ℝ) :
    IsSemialgebraic {x ∈ U | (∀ i, eval x (P i) = c₀ i) ∧ (jacobiMatrixAt P x).rank = n} ∧
      {x ∈ U | (∀ i, eval x (P i) = c₀ i) ∧ (jacobiMatrixAt P x).rank = n}.Finite := by
  let V : Set (Fin n → ℝ) := U ∩ {x | (jacobiMatrixAt P x).rank = n}
  have hV : IsSemialgebraic V :=
    hU.inter (RealAlgebraic.isSemialgebraic_setOf_rank_jacobiMatrixAt_eq P)
  have heq : {x ∈ U | (∀ i, eval x (P i) = c₀ i) ∧ (jacobiMatrixAt P x).rank = n} =
      {x ∈ V | ∀ i, eval x (P i) = c₀ i} := by
    ext x
    simp only [mem_ofPred_eq, mem_inter_iff, V]
    tauto
  rw [heq]
  exact ⟨hV.isSemialgebraic_inter_setOf_eval_eq P c₀,
    hV.finite_setOf_eval_eq_of_rank_eq P c₀ fun _ hxV _ ↦ hxV.2⟩

end TauCeti.IsSemialgebraic

end FullRankFiniteness

/-! ### 4. Intended-Domain Polynomial Witness and Smooth Non-Semialgebraic Counterexample -/

namespace RealAlgebraic

section Witnesses

/-- The open positive orthant `{x : σ → ℝ | ∀ i, 0 < x i}` is semialgebraic for `[Finite σ]`. -/
theorem isSemialgebraic_setOf_forall_pos {σ : Type*} [Finite σ] :
    IsSemialgebraic {x : σ → ℝ | ∀ i, 0 < x i} := by
  convert IsSemialgebraic.iInter fun i : σ ↦ isSemialgebraic_eval_pos (X i : MvPolynomial σ ℝ)
    using 1
  ext x
  simp

/-- Positive-orthant polynomial witness: the system `x₀² + x₁² = 2`, `x₀ - x₁ = 0` on
`{x : Fin 2 → ℝ | ∀ i, 0 < x i}` has full Jacobian rank at every positive solution, hence its
positive-orthant zero locus is finite (indeed `{![1, 1]}`). -/
theorem posOrthant_circle_line_zeroLocus_eq_singleton :
    {x ∈ {y : Fin 2 → ℝ | ∀ i, 0 < y i} |
      ∀ i : Fin 2, eval x (![X 0 ^ 2 + X 1 ^ 2 - C 2, X 0 - X 1] i) = 0} = {![1, 1]} := by
  ext x
  simp only [mem_ofPred_eq, Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    map_sub, map_add, map_pow, eval_X, eval_C, mem_singleton_iff]
  constructor
  · rintro ⟨hpos, hsq, hline⟩
    have hx01 : x 0 = x 1 := sub_eq_zero.mp hline
    have h0pos : 0 < x 0 := hpos.1
    have hsq0 : x 0 ^ 2 = 1 := by
      rw [← hx01] at hsq
      linarith
    have hx0 : x 0 = 1 := by nlinarith
    ext i
    fin_cases i
    · exact hx0
    · dsimp; rw [← hx01, hx0]
  · rintro rfl
    refine ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩

/-- Verification that the positive-orthant polynomial system `x₀² + x₁² = 2`, `x₀ - x₁ = 0`
satisfies the full-rank hypothesis of `TauCeti.IsSemialgebraic.finite_setOf_eval_eq_of_rank_eq`. -/
theorem posOrthant_circle_line_rank_eq_two :
    ∀ x ∈ {y : Fin 2 → ℝ | ∀ i, 0 < y i},
      (∀ i : Fin 2, eval x (![X 0 ^ 2 + X 1 ^ 2 - C 2, X 0 - X 1] i) = 0) →
        (jacobiMatrixAt (![X 0 ^ 2 + X 1 ^ 2 - C 2, X 0 - X 1] :
          Fin 2 → MvPolynomial (Fin 2) ℝ) x).rank = 2 := by
  intro x hpos hzero
  have hx : x = ![1, 1] := by
    have hxmem : x ∈ {x ∈ {y : Fin 2 → ℝ | ∀ i, 0 < y i} |
        ∀ i : Fin 2, eval x (![X 0 ^ 2 + X 1 ^ 2 - C 2, X 0 - X 1] i) = 0} :=
      ⟨hpos, hzero⟩
    rwa [posOrthant_circle_line_zeroLocus_eq_singleton] at hxmem
  subst hx
  let P : Fin 2 → MvPolynomial (Fin 2) ℝ := ![X 0 ^ 2 + X 1 ^ 2 - C 2, X 0 - X 1]
  have hker : LinearMap.ker (jacobiMatrixAt P ![1, 1]).mulVecLin = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro v hv
    have hv0 : 2 * v 0 + 2 * v 1 = 0 := by
      have h := congrFun hv 0
      simpa [P, Matrix.mulVec, dotProduct, Fin.sum_univ_two, jacobiMatrixAt_apply,
        pderiv_X, Pi.single_apply] using h
    have hv1 : v 0 + -v 1 = 0 := by
      have h := congrFun hv 1
      simpa [P, Matrix.mulVec, dotProduct, Fin.sum_univ_two, jacobiMatrixAt_apply,
        pderiv_X, Pi.single_apply] using h
    ext i
    fin_cases i <;> dsimp <;> linarith
  have h := LinearMap.finrank_range_add_finrank_ker (jacobiMatrixAt P ![1, 1]).mulVecLin
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Submodule.finrank_eq_zero.mpr hker,
    add_zero] at h
  exact h

/-- Smooth non-semialgebraic separation witness map:
`f(x₀, x₁, x₂) = (e^{x₀} cos x₁ - e, e^{x₀} sin x₁, 1 - x₂)`. -/
noncomputable def expTrigWitness (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![Real.exp (x 0) * Real.cos (x 1) - Real.exp 1,
    Real.exp (x 0) * Real.sin (x 1),
    1 - x 2]

/-- Definitional formula for `RealAlgebraic.expTrigWitness`. -/
theorem expTrigWitness_def (x : Fin 3 → ℝ) :
    expTrigWitness x =
      ![Real.exp (x 0) * Real.cos (x 1) - Real.exp 1,
        Real.exp (x 0) * Real.sin (x 1),
        1 - x 2] :=
  rfl

/-- Zero-th coordinate of `RealAlgebraic.expTrigWitness`. -/
@[simp, grind =]
theorem expTrigWitness_zero (x : Fin 3 → ℝ) :
    expTrigWitness x 0 = Real.exp (x 0) * Real.cos (x 1) - Real.exp 1 :=
  rfl

/-- First coordinate of `RealAlgebraic.expTrigWitness`. -/
@[simp, grind =]
theorem expTrigWitness_one (x : Fin 3 → ℝ) :
    expTrigWitness x 1 = Real.exp (x 0) * Real.sin (x 1) :=
  rfl

/-- Second coordinate of `RealAlgebraic.expTrigWitness`. -/
@[simp, grind =]
theorem expTrigWitness_two (x : Fin 3 → ℝ) :
    expTrigWitness x 2 = 1 - x 2 :=
  rfl

/-- Sequence of positive-orthant zeros `k ↦ (1, 2π(k + 1), 1)` of
`RealAlgebraic.expTrigWitness`. -/
noncomputable def expTrigSeq (k : ℕ) : Fin 3 → ℝ :=
  ![1, 2 * Real.pi * ((k : ℝ) + 1), 1]

/-- Definitional formula for `RealAlgebraic.expTrigSeq`. -/
theorem expTrigSeq_def (k : ℕ) :
    expTrigSeq k = ![1, 2 * Real.pi * ((k : ℝ) + 1), 1] :=
  rfl

/-- Zero-th coordinate of `RealAlgebraic.expTrigSeq`. -/
@[simp, grind =]
theorem expTrigSeq_zero (k : ℕ) : expTrigSeq k 0 = 1 :=
  rfl

/-- First coordinate of `RealAlgebraic.expTrigSeq`. -/
@[simp, grind =]
theorem expTrigSeq_one (k : ℕ) : expTrigSeq k 1 = 2 * Real.pi * ((k : ℝ) + 1) :=
  rfl

/-- Second coordinate of `RealAlgebraic.expTrigSeq`. -/
@[simp, grind =]
theorem expTrigSeq_two (k : ℕ) : expTrigSeq k 2 = 1 :=
  rfl

/-- `RealAlgebraic.expTrigWitness` is `C^∞` everywhere on `Fin 3 → ℝ`. -/
theorem contDiff_expTrigWitness : ContDiff ℝ ⊤ expTrigWitness := by
  rw [contDiff_pi]
  intro i
  fin_cases i
  · exact ((Real.contDiff_exp.comp (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 0)).mul
      (Real.contDiff_cos.comp (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 1))).sub contDiff_const
  · exact (Real.contDiff_exp.comp (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 0)).mul
      (Real.contDiff_sin.comp (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 1))
  · exact contDiff_const.sub (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 2)

/-- At every point `x : Fin 3 → ℝ` (and in particular everywhere on the open positive orthant),
the Jacobian of `RealAlgebraic.expTrigWitness` has trivial kernel. -/
theorem ker_fderiv_expTrigWitness_eq_bot (x : Fin 3 → ℝ) :
    LinearMap.ker (fderiv ℝ expTrigWitness x : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) = ⊥ := by
  let pr : Fin 3 → ((Fin 3 → ℝ) →L[ℝ] ℝ) :=
    fun j ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j
  have hpr (j : Fin 3) : HasFDerivAt (fun y : Fin 3 → ℝ ↦ y j) (pr j) x := (pr j).hasFDerivAt
  have h0 : HasFDerivAt (fun y : Fin 3 → ℝ ↦ Real.exp (y 0) * Real.cos (y 1) - Real.exp 1)
      (((Real.exp (x 0) * Real.cos (x 1)) • pr 0) -
        ((Real.exp (x 0) * Real.sin (x 1)) • pr 1)) x := by
    have he := (Real.hasDerivAt_exp (x 0)).comp_hasFDerivAt x (hpr 0)
    have hc := (Real.hasDerivAt_cos (x 1)).comp_hasFDerivAt x (hpr 1)
    have hm := (he.mul hc).sub_const (Real.exp 1)
    have heq : (Real.exp (x 0) * Real.cos (x 1)) • pr 0 -
        (Real.exp (x 0) * Real.sin (x 1)) • pr 1 =
        (Real.exp ∘ fun y ↦ y 0) x • -Real.sin (x 1) • pr 1 +
          (Real.cos ∘ fun y ↦ y 1) x • Real.exp (x 0) • pr 0 := by
      simp only [Function.comp_apply]
      module
    rw [heq]
    exact hm
  have h1 : HasFDerivAt (fun y : Fin 3 → ℝ ↦ Real.exp (y 0) * Real.sin (y 1))
      (((Real.exp (x 0) * Real.sin (x 1)) • pr 0) +
        ((Real.exp (x 0) * Real.cos (x 1)) • pr 1)) x := by
    have he := (Real.hasDerivAt_exp (x 0)).comp_hasFDerivAt x (hpr 0)
    have hs := (Real.hasDerivAt_sin (x 1)).comp_hasFDerivAt x (hpr 1)
    have hm := he.mul hs
    have heq : (Real.exp (x 0) * Real.sin (x 1)) • pr 0 +
        (Real.exp (x 0) * Real.cos (x 1)) • pr 1 =
        (Real.exp ∘ fun y ↦ y 0) x • Real.cos (x 1) • pr 1 +
          (Real.sin ∘ fun y ↦ y 1) x • Real.exp (x 0) • pr 0 := by
      simp only [Function.comp_apply]
      module
    rw [heq]
    exact hm
  have h2 : HasFDerivAt (fun y : Fin 3 → ℝ ↦ 1 - y 2) (-pr 2) x := by
    simpa using (hpr 2).const_sub (1 : ℝ)
  have hpi : HasFDerivAt expTrigWitness (ContinuousLinearMap.pi ![
      ((Real.exp (x 0) * Real.cos (x 1)) • pr 0) -
        ((Real.exp (x 0) * Real.sin (x 1)) • pr 1),
      ((Real.exp (x 0) * Real.sin (x 1)) • pr 0) +
        ((Real.exp (x 0) * Real.cos (x 1)) • pr 1),
      -pr 2]) x := by
    refine hasFDerivAt_pi.mpr fun i ↦ ?_
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  rw [LinearMap.ker_eq_bot']
  intro v hv
  have hv' : (fderiv ℝ expTrigWitness x) v = 0 := hv
  rw [hpi.fderiv] at hv'
  have hv0 : Real.exp (x 0) * Real.cos (x 1) * v 0 - Real.exp (x 0) * Real.sin (x 1) * v 1 = 0 := by
    simpa [pr] using congrFun hv' 0
  have hv1 : Real.exp (x 0) * Real.sin (x 1) * v 0 + Real.exp (x 0) * Real.cos (x 1) * v 1 = 0 := by
    simpa [pr] using congrFun hv' 1
  have hv2 : -v 2 = 0 := by
    simpa [pr] using congrFun hv' 2
  have hexp : Real.exp (x 0) ≠ 0 := (Real.exp_pos (x 0)).ne'
  have hcs : Real.cos (x 1) * v 0 - Real.sin (x 1) * v 1 = 0 := by
    apply mul_left_cancel₀ hexp
    linarith
  have hsc : Real.sin (x 1) * v 0 + Real.cos (x 1) * v 1 = 0 := by
    apply mul_left_cancel₀ hexp
    linarith
  have htrig : Real.cos (x 1) ^ 2 + Real.sin (x 1) ^ 2 = 1 := Real.cos_sq_add_sin_sq (x 1)
  have hv0_sq : v 0 = 0 := by
    linear_combination Real.cos (x 1) * hcs + Real.sin (x 1) * hsc - v 0 * htrig
  have hv1_sq : v 1 = 0 := by
    linear_combination -Real.sin (x 1) * hcs + Real.cos (x 1) * hsc - v 1 * htrig
  ext i
  fin_cases i <;> simp [hv0_sq, hv1_sq, neg_eq_zero.mp hv2]

/-- Every point `(1, 2π(k + 1), 1)` lies in the positive-orthant zero locus of
`RealAlgebraic.expTrigWitness`. -/
theorem expTrigSeq_mem_zeroLocus (k : ℕ) :
    expTrigSeq k ∈ {x ∈ {y : Fin 3 → ℝ | ∀ i, 0 < y i} | expTrigWitness x = 0} := by
  refine ⟨fun i ↦ ?_, ?_⟩
  · fin_cases i
    · change (0 : ℝ) < 1; norm_num
    · change 0 < 2 * Real.pi * ((k : ℝ) + 1)
      have hpi : 0 < Real.pi := Real.pi_pos
      positivity
    · change (0 : ℝ) < 1; norm_num
  · ext i
    fin_cases i
    · change expTrigWitness (expTrigSeq k) 0 = 0
      simp only [expTrigWitness_zero, expTrigSeq_zero, expTrigSeq_one]
      have harg : 2 * Real.pi * ((k : ℝ) + 1) = ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
        push_cast; ring
      rw [harg, Real.cos_nat_mul_two_pi]
      ring
    · change expTrigWitness (expTrigSeq k) 1 = 0
      simp only [expTrigWitness_one, expTrigSeq_zero, expTrigSeq_one]
      have harg : 2 * Real.pi * ((k : ℝ) + 1) = ((2 * (k + 1) : ℕ) : ℝ) * Real.pi := by
        push_cast; ring
      rw [harg, Real.sin_nat_mul_pi]
      ring
    · change expTrigWitness (expTrigSeq k) 2 = 0
      simp

/-- The sequence `k ↦ (1, 2π(k + 1), 1)` is injective. -/
theorem expTrigSeq_injective : Function.Injective expTrigSeq := by
  intro a b hab
  have h1 : 2 * Real.pi * ((a : ℝ) + 1) = 2 * Real.pi * ((b : ℝ) + 1) := by
    simpa using congrFun hab 1
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by
    have hpos : 0 < Real.pi := Real.pi_pos
    positivity
  have hab' : (a : ℝ) + 1 = (b : ℝ) + 1 := mul_left_cancel₀ hpi h1
  exact Nat.cast_injective (add_right_cancel hab')

/-- The positive-orthant zero locus `{x ∈ {y : Fin 3 → ℝ | ∀ i, 0 < y i} | expTrigWitness x = 0}`
is infinite. -/
theorem infinite_expTrigWitness_zeroLocus :
    {x ∈ {y : Fin 3 → ℝ | ∀ i, 0 < y i} | expTrigWitness x = 0}.Infinite :=
  (Set.infinite_range_of_injective expTrigSeq_injective).mono
    (Set.range_subset_iff.mpr expTrigSeq_mem_zeroLocus)

/-- Smooth separation witness: although `{y : Fin 3 → ℝ | ∀ i, 0 < y i}` is semialgebraic and
`RealAlgebraic.expTrigWitness` is `C^∞` with `LinearMap.ker (fderiv ℝ expTrigWitness x) = ⊥`
everywhere, its positive-orthant zero locus is infinite and therefore not semialgebraic. -/
theorem not_isSemialgebraic_expTrigWitness_zeroLocus :
    ¬ IsSemialgebraic {x ∈ {y : Fin 3 → ℝ | ∀ i, 0 < y i} | expTrigWitness x = 0} := by
  intro hs
  exact infinite_expTrigWitness_zeroLocus <|
    hs.finite_of_contDiffAt_of_ker_fderiv_eq_bot
      (fun x _ ↦ ⟨(contDiff_expTrigWitness.contDiffAt).of_le le_top,
        ker_fderiv_expTrigWitness_eq_bot x⟩)
      fun _ hx ↦ hx.2

/-- Consequently, `RealAlgebraic.expTrigWitness` is not semialgebraic on the open positive orthant
`{y : Fin 3 → ℝ | ∀ i, 0 < y i}`. -/
theorem not_isSemialgebraicOn_expTrigWitness :
    ¬ IsSemialgebraicOn expTrigWitness {y : Fin 3 → ℝ | ∀ i, 0 < y i} := by
  intro hf
  have hpre : IsSemialgebraic
      ({y : Fin 3 → ℝ | ∀ i, 0 < y i} ∩ expTrigWitness ⁻¹' {(0 : Fin 3 → ℝ)}) :=
    hf.isSemialgebraic_inter_preimage (isSemialgebraic_singleton 0)
  have heq : {y : Fin 3 → ℝ | ∀ i, 0 < y i} ∩ expTrigWitness ⁻¹' {(0 : Fin 3 → ℝ)} =
      {x ∈ {y : Fin 3 → ℝ | ∀ i, 0 < y i} | expTrigWitness x = 0} := by
    ext x
    simp
  rw [heq] at hpre
  exact not_isSemialgebraic_expTrigWitness_zeroLocus hpre

end Witnesses

end RealAlgebraic
