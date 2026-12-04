/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.SpinSpectrum
public import PaperLib.Geometry.IndexTheory.SpinModel
public import PaperLib.Geometry.IndexTheory.SpinHomotopy
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

/-!
# Heat-Kernel Proof of the Atiyah–Singer Spin Dirac Index Theorem

Assembles the complete proof under standard Lean axioms of the Atiyah–Singer Spin Dirac index
theorem (`TauCeti.spin_heat_proof`) from the Getzler–parametrix short-time asymptotic expansion
(`SpinParametrix`, `SpinHeatKernel`) and the spectral decomposition + McKean–Singer cancellation
(`SpinHilbert`, `SpinSpectrum`):

1. **Pointwise fiber trace identities**: express `spinKernelTrace` and
   `spinKernelTrace P ((spinGrading P x).comp A)` in terms of an orthonormal spinor basis
   `Qx.spinBasisAt hx`, and connect the diagonal heat kernel at time `t` to the `L²` inner product
   of half-time heat kernels via Chapman–Kolmogorov (`spinSpatialKernelComp_spinHeatKernel`) and
   symmetry (`spinKernelAdjoint_spinHeatKernel`).
2. **Mercer trace expansion and trace-class summability**: for an orthonormal eigenbasis `b` of
   `spinHeatOpH C one_pos` with eigenvalues `0 < μ i ≤ 1`, prove `Summable (fun i ↦ μ i ^ t)` for
   all `t > 0` by integrating the nonneg pointwise Mercer sum over `M`.
3. **Integrated supertrace and McKean–Singer time-independence**: sum the polarized Parseval
   identity over an orthonormal basis of `SpinSpace P x`, exchange `∑'` and `∫` via
   `MeasureTheory.integral_tsum_of_summable_integral_norm`, group fiberwise by `μ`, and apply
   `sum_fiber_one_inner_spinGradingH` and `sum_fiber_lt_one_inner_spinGradingH` to obtain
   `2 * (finrank ℂ ker(D⁺) - finrank ℂ ker(D⁻)) = ∫ x, tr_ℝ(γ ∘ K(t, x, x)) dV` for every `t > 0`.
4. **Small-time limit `t → 0⁺`**: apply `MeasureTheory.tendsto_integral_filter_of_norm_le_const`
   along `t_n = 1 / (n + 1)` using the uniform `O(t³)` parametrix error bound and uniform `O(t)`
   Getzler local index convergence to `2 * aHatDensity`, then cancel `2` and invoke
   `chiralSpinDirac_index_eq_geomDirac`.
5. **Reduction to general `ModelWithCorners`**: lift from nonempty manifolds modelled on `𝓘(ℝ, E)`
   to arbitrary closed oriented smooth Riemannian `4 * (k + 1)`-manifolds via
   `spin_dirac_of_modelWithCornersSelf`.
-/

public section

noncomputable section

open Bundle MeasureTheory Set Filter Topology Module TauCeti.Manifold
open scoped Manifold ContDiff InnerProductSpace BigOperators

open TauCeti

namespace IndexTheory

open PaperLib.Geometry.IndexTheory (SpinSpace spinGrading spinGrading_comp_self
  spinGrading_adjoint)

/-! ### 1. Pointwise spinor-basis and supertrace identities -/

section PointwiseSpinAlgebra

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [BoundarylessManifold 𝓘(ℝ, E) M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  {k : ℕ} {o : Manifold.Orientation 𝓘(ℝ, E) M (Fin (4 * (k + 1)))}
  {Fpos : Type*} [NormedAddCommGroup Fpos] [InnerProductSpace ℂ Fpos] [FiniteDimensional ℂ Fpos]
  {Spos : M → Type*} [TopologicalSpace (TotalSpace Fpos Spos)]
  [∀ x, NormedAddCommGroup (Spos x)] [∀ x, InnerProductSpace ℂ (Spos x)]
  [FiberBundle Fpos Spos] [VectorBundle ℝ Fpos Spos] [VectorBundle ℂ Fpos Spos]
  [ContMDiffVectorBundle ∞ Fpos Spos 𝓘(ℝ, E)]
  {Fneg : Type*} [NormedAddCommGroup Fneg] [InnerProductSpace ℂ Fneg] [FiniteDimensional ℂ Fneg]
  {Sneg : M → Type*} [TopologicalSpace (TotalSpace Fneg Sneg)]
  [∀ x, NormedAddCommGroup (Sneg x)] [∀ x, InnerProductSpace ℂ (Sneg x)]
  [FiberBundle Fneg Sneg] [VectorBundle ℝ Fneg Sneg] [VectorBundle ℂ Fneg Sneg]
  [ContMDiffVectorBundle ∞ Fneg Sneg 𝓘(ℝ, E)]
  {Dpos : differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯
    Cₛ^∞⟮𝓘(ℝ, E); Fpos, Spos⟯ Cₛ^∞⟮𝓘(ℝ, E); Fneg, Sneg⟯ 1}
  {Dneg : differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯
    Cₛ^∞⟮𝓘(ℝ, E); Fneg, Sneg⟯ Cₛ^∞⟮𝓘(ℝ, E); Fpos, Spos⟯ 1}
  {hD : IsChiralSpinDiracPair o Dpos Dneg}

private theorem sum_spinInner_mul {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℝ V) (α β : V) :
    ∑ a : ι, ⟪α, e a⟫_ℝ * ⟪β, e a⟫_ℝ = ⟪α, β⟫_ℝ := by
  have hterm : ∀ a : ι, ⟪α, e a⟫_ℝ * ⟪β, e a⟫_ℝ = ⟪α, e a⟫_ℝ * ⟪e a, β⟫_ℝ := fun a ↦ by
    rw [real_inner_comm β (e a)]
  simp_rw [hterm]
  exact e.sum_inner_mul_inner α β

private theorem spinKernelTrace_eq_sum_orthonormalBasis (P : SpinHermitianPair hD)
    {x : M} {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℝ (SpinSpace P x)) (A : SpinKernelFiber P x x) :
    spinKernelTrace P A = ∑ a : ι, ⟪e a, A (e a)⟫_ℝ := by
  let _ : FiniteDimensional ℝ (SpinSpace P x) := spinSpace_finiteReal P x
  rw [spinKernelTrace_def]
  exact LinearMap.trace_eq_sum_inner (A.restrictScalars ℝ).toLinearMap e

private theorem spinKernelTrace_spinGrading_comp_eq_sum (P : SpinHermitianPair hD)
    {x : M} {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℝ (SpinSpace P x)) (A : SpinKernelFiber P x x) :
    spinKernelTrace P ((spinGrading P x).comp A) =
      ∑ a : ι, ⟪spinGrading P x (e a), A (e a)⟫_ℝ := by
  rw [spinKernelTrace_eq_sum_orthonormalBasis P e ((spinGrading P x).comp A)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [ContinuousLinearMap.comp_apply, spinGrading_adjoint]

private theorem spinNorm_spinGrading (P : SpinHermitianPair hD) (x : M) (s : SpinSpace P x) :
    spinNorm P x (spinGrading P x s) = spinNorm P x s := by
  have hsq : (spinNorm P x (spinGrading P x s)) ^ 2 = (spinNorm P x s) ^ 2 := by
    rw [spinNorm_sq, spinNorm_sq, spinGrading_adjoint, ← ContinuousLinearMap.comp_apply,
      spinGrading_comp_self, ContinuousLinearMap.id_apply]
  have h1 := spinNorm_nonneg P x (spinGrading P x s)
  have h2 := spinNorm_nonneg P x s
  nlinarith

private theorem spinKernelHSNorm_spinGrading_comp (P : SpinHermitianPair hD)
    {x y : M} (A : SpinKernelFiber P x y) :
    spinKernelHSNorm P ((spinGrading P x).comp A) = spinKernelHSNorm P A := by
  let _ : FiniteDimensional ℝ (SpinSpace P y) := spinSpace_finiteReal P y
  let e := stdOrthonormalBasis ℝ (SpinSpace P y)
  have hsq : (spinKernelHSNorm P ((spinGrading P x).comp A)) ^ 2 =
      (spinKernelHSNorm P A) ^ 2 := by
    rw [spinKernelHSNorm_sq, spinKernelHSNorm_sq, spinKernelHSInner_eq_sum P e,
      spinKernelHSInner_eq_sum P e]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [ContinuousLinearMap.comp_apply, spinGrading_adjoint, ← ContinuousLinearMap.comp_apply,
      spinGrading_comp_self, ContinuousLinearMap.id_apply]
  have h1 := spinKernelHSNorm_nonneg P ((spinGrading P x).comp A)
  have h2 := spinKernelHSNorm_nonneg P A
  nlinarith

end PointwiseSpinAlgebra

/-! ### 2. Mercer trace, McKean–Singer time-independence, and small-time limit -/

section SelfModelSpinProof

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [BoundarylessManifold 𝓘(ℝ, E) M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  {k : ℕ} {hdim : Module.finrank ℝ E = 4 * (k + 1)}
  {o : Manifold.Orientation 𝓘(ℝ, E) M (Fin (4 * (k + 1)))}
  {Fpos : Type*} [NormedAddCommGroup Fpos] [InnerProductSpace ℂ Fpos] [FiniteDimensional ℂ Fpos]
  {Spos : M → Type*} [TopologicalSpace (TotalSpace Fpos Spos)]
  [∀ x, NormedAddCommGroup (Spos x)] [∀ x, InnerProductSpace ℂ (Spos x)]
  [FiberBundle Fpos Spos] [VectorBundle ℝ Fpos Spos] [VectorBundle ℂ Fpos Spos]
  [ContMDiffVectorBundle ∞ Fpos Spos 𝓘(ℝ, E)]
  {Fneg : Type*} [NormedAddCommGroup Fneg] [InnerProductSpace ℂ Fneg] [FiniteDimensional ℂ Fneg]
  {Sneg : M → Type*} [TopologicalSpace (TotalSpace Fneg Sneg)]
  [∀ x, NormedAddCommGroup (Sneg x)] [∀ x, InnerProductSpace ℂ (Sneg x)]
  [FiberBundle Fneg Sneg] [VectorBundle ℝ Fneg Sneg] [VectorBundle ℂ Fneg Sneg]
  [ContMDiffVectorBundle ∞ Fneg Sneg 𝓘(ℝ, E)]
  {Dpos : differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯
    Cₛ^∞⟮𝓘(ℝ, E); Fpos, Spos⟯ Cₛ^∞⟮𝓘(ℝ, E); Fneg, Sneg⟯ 1}
  {Dneg : differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯
    Cₛ^∞⟮𝓘(ℝ, E); Fneg, Sneg⟯ Cₛ^∞⟮𝓘(ℝ, E); Fpos, Spos⟯ 1}
  {hD : IsChiralSpinDiracPair o Dpos Dneg}

private theorem integral_inner_spinHeatKernel_eq_diag {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (C : SpinFrameCover hdim o P S)
    {t : ℝ} (ht : 0 < t) (x : M) (v w : SpinSpace P x) :
    ∫ y, ⟪spinHeatKernel C (t / 2) y x v, spinHeatKernel C (t / 2) y x w⟫_ℝ
        ∂riemannianVolume 𝓘(ℝ, E) M =
      ⟪v, spinHeatKernel C t x x w⟫_ℝ := by
  let _ : FiniteDimensional ℝ (SpinSpace P x) := spinSpace_finiteReal P x
  let _ : CompleteSpace (SpinSpace P x) := FiniteDimensional.completeSpace ℝ (SpinSpace P x)
  let _ : FiniteDimensional ℂ (SpinSpace P x) :=
    VectorBundle.finiteDimensional ℂ (Fpos × Fneg) (SpinSpace P) x
  let _ : FiniteDimensional ℝ (SpinKernelFiber P x x) := Module.Finite.trans ℂ _
  let _ : CompleteSpace (SpinKernelFiber P x x) :=
    FiniteDimensional.completeSpace ℝ (SpinKernelFiber P x x)
  let φ : SpinKernelFiber P x x →L[ℝ] ℝ :=
    (innerSL ℝ v).comp ((ContinuousLinearMap.apply ℂ (SpinSpace P x) w).restrictScalars ℝ)
  have hpt : ∀ y : M,
      ⟪spinHeatKernel C (t / 2) y x v, spinHeatKernel C (t / 2) y x w⟫_ℝ =
        φ ((spinHeatKernel C (t / 2) x y).comp (spinHeatKernel C (t / 2) y x)) := fun y ↦ by
    rw [spinInner_apply_left, spinKernelAdjoint_spinHeatKernel C (half_pos ht) y x]
    rfl
  simp_rw [hpt]
  have hint_real : Integrable
      (fun y ↦ (spinHeatKernel C (t / 2) x y).comp (spinHeatKernel C (t / 2) y x))
      (riemannianVolume 𝓘(ℝ, E) M) :=
    integrable_spinHeatKernel_comp C (half_pos ht) (half_pos ht) x x
  rw [φ.integral_comp_comm hint_real, ← spinSpatialKernelComp_def,
    spinSpatialKernelComp_spinHeatKernel C (half_pos ht) (half_pos ht) x x, add_halves]
  rfl

private theorem integral_hsNorm_sq_spinHeatKernel_eq_trace {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (C : SpinFrameCover hdim o P S)
    {t : ℝ} (ht : 0 < t) (x : M) :
    ∫ y, (spinKernelHSNorm P (spinHeatKernel C (t / 2) y x)) ^ 2
        ∂riemannianVolume 𝓘(ℝ, E) M =
      spinKernelTrace P (spinHeatKernel C t x x) := by
  let μ := riemannianVolume 𝓘(ℝ, E) M
  obtain ⟨ix, hix⟩ := C.normCover.exists_mem_support x
  let Qx := C.patch ix
  have hx : x ∈ Qx.norm.frameSet :=
    Qx.norm.baseSet_subset_frameSet (C.normCover.support_subset_baseSet ix hix)
  let e_x := Qx.spinBasisAt hx
  have hint : ∀ a : Fin (Module.finrank ℝ (Fpos × Fneg)),
      Integrable (fun y ↦ ⟪spinHeatKernel C (t / 2) y x (e_x a),
        spinHeatKernel C (t / 2) y x (e_x a)⟫_ℝ) μ := fun a ↦
    (continuous_spinInner P
      ((isSmoothSpinor_spinHeatKernel_x C (half_pos ht) x (e_x a)).of_le (by simp))
      ((isSmoothSpinor_spinHeatKernel_x C (half_pos ht) x (e_x a)).of_le
        (by simp))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsum : (∫ y, (spinKernelHSNorm P (spinHeatKernel C (t / 2) y x)) ^ 2 ∂μ) =
      ∑ a : Fin (Module.finrank ℝ (Fpos × Fneg)),
        ∫ y, ⟪spinHeatKernel C (t / 2) y x (e_x a),
          spinHeatKernel C (t / 2) y x (e_x a)⟫_ℝ ∂μ := by
    rw [← integral_finsetSum Finset.univ (fun a _ ↦ hint a)]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [spinKernelHSNorm_sq, spinKernelHSInner_eq_sum P e_x]
  rw [hsum, spinKernelTrace_eq_sum_orthonormalBasis P e_x (spinHeatKernel C t x x)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  exact integral_inner_spinHeatKernel_eq_diag C ht x (e_x a) (e_x a)

private theorem spinHeatLift_eigen_eq {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) {μ : ℝ} (hμ : 0 < μ) {u : SpinL2Subspace C}
    (hu : spinHeatOpH C one_pos u = μ • u) {s : ℝ} (hs : 0 < s) :
    spinHeatLift C s (u : SpinL2Ambient C) = (μ ^ s) • (eigenSpinor C μ u).1 := by
  let ψ := eigenSpinor C μ u
  have hsub : (u : SpinL2Ambient C) = spinToL2 C (ψ.2.of_le (by simp)) := by
    have h1 := congrArg Subtype.val (smoothSpinorToSubspace_eigenSpinor C hμ.ne' hu).symm
    exact h1.trans (smoothSpinorToSubspace_val C ψ)
  rw [hsub, spinHeatLift_spinToL2 C hs (ψ.2.of_le (by simp))]
  exact spinHeatOp_eigenSpinor C hμ hu hs

/-- **Mercer diagonal trace expansion**: for every `t > 0` and `x : M`,
`∑' i, μ i ^ t * ‖ψ i x‖² = tr_ℝ(K(t, x, x))`. -/
theorem hasSum_trace_spinHeatKernel_diag {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} {C : SpinFrameCover hdim o P S} {ι : Type*}
    (b : HilbertBasis ι ℝ (SpinL2Subspace C)) {μ : ι → ℝ}
    (hμ_pos : ∀ i : ι, 0 < μ i)
    (hb : ∀ i : ι, spinHeatOpH C one_pos (b i) = μ i • b i)
    {t : ℝ} (ht : 0 < t) (x : M) :
    HasSum (fun i : ι ↦ (μ i ^ t) *
        (spinNorm P x ((eigenSpinor C (μ i) (b i)).1 x)) ^ 2)
      (spinKernelTrace P (spinHeatKernel C t x x)) := by
  have hbase := hasSum_spinNorm_spinHeatLift_sq C b (half_pos ht) x
  rw [integral_hsNorm_sq_spinHeatKernel_eq_trace C ht x] at hbase
  have hfun : (fun i : ι ↦ (spinNorm P x
        (spinHeatLift C (t / 2) (b i : SpinL2Ambient C) x)) ^ 2) =
      fun i : ι ↦ (μ i ^ t) *
        (spinNorm P x ((eigenSpinor C (μ i) (b i)).1 x)) ^ 2 := by
    funext i
    have hl := congrFun (spinHeatLift_eigen_eq C (hμ_pos i) (hb i) (half_pos ht)) x
    rw [hl, Pi.smul_apply, spinNorm_smul, mul_pow, sq_abs]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hμ_pos i).le]
    congr 1; push_cast; ring
  rwa [hfun] at hbase

/-- **Trace-class summability**: `∑' i, μ i ^ t < ∞` for every `t > 0`. -/
theorem summable_eigenval_rpow_spin {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} {C : SpinFrameCover hdim o P S} {ι : Type*}
    (b : HilbertBasis ι ℝ (SpinL2Subspace C)) {μ : ι → ℝ}
    (hμ_pos : ∀ i : ι, 0 < μ i)
    (hb : ∀ i : ι, spinHeatOpH C one_pos (b i) = μ i • b i)
    {t : ℝ} (ht : 0 < t) :
    Summable fun i : ι ↦ μ i ^ t := by
  let vol := riemannianVolume 𝓘(ℝ, E) M
  let _ : IsFiniteMeasure vol := isFiniteMeasure_riemannianVolume
  obtain ⟨B, hB_nn, hB⟩ := exists_bound_hsNorm_spinHeatKernel C ht
  let cdim : ℝ := ((2 * 2 ^ (2 * (k + 1)) : ℕ) : ℝ)
  let Mbound : ℝ := vol.real Set.univ * (Real.sqrt cdim * B)
  refine summable_of_sum_le (c := Mbound)
    (fun i ↦ (Real.rpow_pos_of_pos (hμ_pos i) t).le) fun s ↦ ?_
  have hint_one : ∀ i : ι,
      ∫ x, (spinNorm P x ((eigenSpinor C (μ i) (b i)).1 x)) ^ 2 ∂vol = 1 := fun i ↦ by
    rw [← norm_sq_smoothSpinorToSubspace C (eigenSpinor C (μ i) (b i)),
      smoothSpinorToSubspace_eigenSpinor C (hμ_pos i).ne' (hb i), b.orthonormal.1 i, one_pow]
  have hint_fn : ∀ i : ι,
      Integrable (fun x ↦ (μ i ^ t) *
        (spinNorm P x ((eigenSpinor C (μ i) (b i)).1 x)) ^ 2) vol := fun i ↦ by
    have hcont : Continuous (fun x ↦ (μ i ^ t) *
        (spinNorm P x ((eigenSpinor C (μ i) (b i)).1 x)) ^ 2) :=
      continuous_const.mul ((continuous_spinNorm P
        ((eigenSpinor C (μ i) (b i)).2.of_le (by simp))).pow 2)
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsum_eq : ∑ i ∈ s, μ i ^ t =
      ∫ x, ∑ i ∈ s, (μ i ^ t) *
        (spinNorm P x ((eigenSpinor C (μ i) (b i)).1 x)) ^ 2 ∂vol := by
    rw [integral_finsetSum s (fun i _ ↦ hint_fn i)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_const_mul, hint_one i, mul_one]
  rw [hsum_eq]
  have hpt : ∀ x : M,
      ∑ i ∈ s, (μ i ^ t) *
        (spinNorm P x ((eigenSpinor C (μ i) (b i)).1 x)) ^ 2 ≤ Real.sqrt cdim * B := fun x ↦ by
    have hhas := hasSum_trace_spinHeatKernel_diag b hμ_pos hb ht x
    have hle1 : ∑ i ∈ s, (μ i ^ t) *
          (spinNorm P x ((eigenSpinor C (μ i) (b i)).1 x)) ^ 2 ≤
        spinKernelTrace P (spinHeatKernel C t x x) := by
      have h1 := hhas.summable.sum_le_tsum s (fun i _ ↦
        mul_nonneg (Real.rpow_pos_of_pos (hμ_pos i) t).le (sq_nonneg _))
      rwa [hhas.tsum_eq] at h1
    have hle2 : spinKernelTrace P (spinHeatKernel C t x x) ≤ Real.sqrt cdim * B := by
      refine (le_abs_self _).trans ?_
      have htr := abs_spinKernelTrace_le P (spinHeatKernel C t x x)
      rw [finrank_real_spinSpace P x] at htr
      dsimp only [cdim]
      exact htr.trans (mul_le_mul_of_nonneg_left (hB x x) (Real.sqrt_nonneg _))
    exact hle1.trans hle2
  have hmono := integral_mono (integrable_finsetSum s fun i _ ↦ hint_fn i)
    (integrable_const (Real.sqrt cdim * B)) hpt
  simpa [Mbound, integral_const, smul_eq_mul] using hmono

/-- **Pointwise Mercer supertrace expansion**: for every `t > 0` and `x : M`,
`∑' i, μ i ^ t * ⟨γ ψ_i(x), ψ_i(x)⟩_ℝ = tr_ℝ(γ ∘ K(t, x, x))`. -/
theorem hasSum_supertrace_spinHeatKernel_diag {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} {C : SpinFrameCover hdim o P S} {ι : Type*}
    (b : HilbertBasis ι ℝ (SpinL2Subspace C)) {μ : ι → ℝ}
    (hμ_pos : ∀ i : ι, 0 < μ i)
    (hb : ∀ i : ι, spinHeatOpH C one_pos (b i) = μ i • b i)
    {t : ℝ} (ht : 0 < t) (x : M) :
    HasSum (fun i : ι ↦ (μ i ^ t) *
        ⟪spinGrading P x ((eigenSpinor C (μ i) (b i)).1 x),
          (eigenSpinor C (μ i) (b i)).1 x⟫_ℝ)
      (spinKernelTrace P ((spinGrading P x).comp (spinHeatKernel C t x x))) := by
  obtain ⟨ix, hix⟩ := C.normCover.exists_mem_support x
  let Qx := C.patch ix
  have hx : x ∈ Qx.norm.frameSet :=
    Qx.norm.baseSet_subset_frameSet (C.normCover.support_subset_baseSet ix hix)
  let e_x := Qx.spinBasisAt hx
  have hsum : HasSum (fun i : ι ↦ ∑ a : Fin (Module.finrank ℝ (Fpos × Fneg)),
        ⟪spinHeatLift C (t / 2) (b i : SpinL2Ambient C) x, spinGrading P x (e_x a)⟫_ℝ *
        ⟪spinHeatLift C (t / 2) (b i : SpinL2Ambient C) x, e_x a⟫_ℝ)
      (∑ a : Fin (Module.finrank ℝ (Fpos × Fneg)),
        ∫ y, ⟪spinHeatKernel C (t / 2) y x (spinGrading P x (e_x a)),
          spinHeatKernel C (t / 2) y x (e_x a)⟫_ℝ ∂riemannianVolume 𝓘(ℝ, E) M) :=
    hasSum_sum fun a _ ↦
      hasSum_inner_spinHeatLift_mul C b (half_pos ht) x (spinGrading P x (e_x a)) (e_x a)
  have hfun : (fun i : ι ↦ ∑ a : Fin (Module.finrank ℝ (Fpos × Fneg)),
        ⟪spinHeatLift C (t / 2) (b i : SpinL2Ambient C) x, spinGrading P x (e_x a)⟫_ℝ *
        ⟪spinHeatLift C (t / 2) (b i : SpinL2Ambient C) x, e_x a⟫_ℝ) =
      fun i : ι ↦ (μ i ^ t) *
        ⟪spinGrading P x ((eigenSpinor C (μ i) (b i)).1 x),
          (eigenSpinor C (μ i) (b i)).1 x⟫_ℝ := by
    funext i
    let α := (eigenSpinor C (μ i) (b i)).1 x
    have hl : spinHeatLift C (t / 2) (b i : SpinL2Ambient C) x = (μ i ^ (t / 2)) • α :=
      congrFun (spinHeatLift_eigen_eq C (hμ_pos i) (hb i) (half_pos ht)) x
    have hpow : (μ i ^ (t / 2)) * (μ i ^ (t / 2)) = μ i ^ t := by
      rw [← Real.rpow_add (hμ_pos i), add_halves]
    have hstep : ∀ a : Fin (Module.finrank ℝ (Fpos × Fneg)),
        ⟪(μ i ^ (t / 2)) • α, spinGrading P x (e_x a)⟫_ℝ *
          ⟪(μ i ^ (t / 2)) • α, e_x a⟫_ℝ =
        (μ i ^ t) * (⟪spinGrading P x α, e_x a⟫_ℝ * ⟪α, e_x a⟫_ℝ) := fun a ↦ by
      rw [real_inner_smul_left, real_inner_smul_left, spinGrading_adjoint, ← hpow]
      ring
    let _ : FiniteDimensional ℝ (SpinSpace P x) := spinSpace_finiteReal P x
    simp_rw [hl, hstep, ← Finset.mul_sum]
    rw [sum_spinInner_mul e_x (spinGrading P x α) α]
  have htarget : (∑ a : Fin (Module.finrank ℝ (Fpos × Fneg)),
        ∫ y, ⟪spinHeatKernel C (t / 2) y x (spinGrading P x (e_x a)),
          spinHeatKernel C (t / 2) y x (e_x a)⟫_ℝ ∂riemannianVolume 𝓘(ℝ, E) M) =
      spinKernelTrace P ((spinGrading P x).comp (spinHeatKernel C t x x)) := by
    rw [spinKernelTrace_spinGrading_comp_eq_sum P e_x (spinHeatKernel C t x x)]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    exact integral_inner_spinHeatKernel_eq_diag C ht x (spinGrading P x (e_x a)) (e_x a)
  rwa [hfun, htarget] at hsum

private theorem aestronglyMeasurable_supertrace_spin_diag {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} {C : SpinFrameCover hdim o P S} {ι : Type*}
    (b : HilbertBasis ι ℝ (SpinL2Subspace C)) {μ : ι → ℝ}
    (hμ_pos : ∀ i : ι, 0 < μ i)
    (hb : ∀ i : ι, spinHeatOpH C one_pos (b i) = μ i • b i)
    {t : ℝ} (ht : 0 < t) :
    AEStronglyMeasurable
      (fun x : M ↦ spinKernelTrace P ((spinGrading P x).comp (spinHeatKernel C t x x)))
      (riemannianVolume 𝓘(ℝ, E) M) := by
  let _ : Countable ι := countable_eigenbasis_spin b hμ_pos hb
  have _ : (Filter.atTop : Filter (Finset ι)).IsCountablyGenerated :=
    Filter.atTop_countable_basis.isCountablyGenerated
  let g : ι → M → ℝ := fun i x ↦ (μ i ^ t) *
    ⟪spinGrading P x ((eigenSpinor C (μ i) (b i)).1 x),
      (eigenSpinor C (μ i) (b i)).1 x⟫_ℝ
  have hcont_i : ∀ i : ι, Continuous (g i) := fun i ↦
    continuous_const.mul (continuous_spinInner P
      ((SmoothSpinor.grading P (eigenSpinor C (μ i) (b i))).2.of_le (by simp))
      ((eigenSpinor C (μ i) (b i)).2.of_le (by simp)))
  have hcont : ∀ s : Finset ι, Continuous (fun x : M ↦ ∑ i ∈ s, g i x) := fun s ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simpa using (continuous_const : Continuous fun _ : M ↦ (0 : ℝ))
    | insert a s ha ih =>
      have hins : (fun x : M ↦ ∑ i ∈ insert a s, g i x) = fun x : M ↦ g a x + ∑ i ∈ s, g i x :=
        funext fun x ↦ Finset.sum_insert ha
      rw [hins]
      exact (hcont_i a).add ih
  exact aestronglyMeasurable_of_tendsto_ae (Filter.atTop : Filter (Finset ι))
    (fun s ↦ (hcont s).aestronglyMeasurable)
    (ae_of_all _ fun x ↦ hasSum_supertrace_spinHeatKernel_diag b hμ_pos hb ht x)

private theorem integral_supertrace_eq_tsum_spin {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} {C : SpinFrameCover hdim o P S} {ι : Type*}
    (b : HilbertBasis ι ℝ (SpinL2Subspace C)) {μ : ι → ℝ}
    (hμ_pos : ∀ i : ι, 0 < μ i)
    (hb : ∀ i : ι, spinHeatOpH C one_pos (b i) = μ i • b i)
    {t : ℝ} (ht : 0 < t) :
    ∑' i : ι, (μ i ^ t) * ⟪spinGradingH C (b i), b i⟫_ℝ =
      ∫ x, spinKernelTrace P ((spinGrading P x).comp (spinHeatKernel C t x x))
        ∂riemannianVolume 𝓘(ℝ, E) M := by
  let vol := riemannianVolume 𝓘(ℝ, E) M
  let _ : Countable ι := countable_eigenbasis_spin b hμ_pos hb
  let F : ι → M → ℝ := fun i x ↦ (μ i ^ t) *
    ⟪spinGrading P x ((eigenSpinor C (μ i) (b i)).1 x),
      (eigenSpinor C (μ i) (b i)).1 x⟫_ℝ
  have hF_int : ∀ i : ι, Integrable (F i) vol := fun i ↦
    (continuous_const.mul (continuous_spinInner P
      ((SmoothSpinor.grading P (eigenSpinor C (μ i) (b i))).2.of_le (by simp))
      ((eigenSpinor C (μ i) (b i)).2.of_le (by simp)))
      ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hnorm_le : ∀ i : ι, ∫ x, ‖F i x‖ ∂vol ≤ μ i ^ t := fun i ↦ by
    let ψ := eigenSpinor C (μ i) (b i)
    have hpt : ∀ x : M, ‖F i x‖ ≤ (μ i ^ t) * (spinNorm P x (ψ.1 x)) ^ 2 := fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (hμ_pos i) t)]
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_pos_of_pos (hμ_pos i) t).le
      have habs : |⟪spinGrading P x (ψ.1 x), ψ.1 x⟫_ℝ| ≤
          spinNorm P x (spinGrading P x (ψ.1 x)) * spinNorm P x (ψ.1 x) := by
        simpa [spinNorm_eq_norm] using abs_real_inner_le_norm (spinGrading P x (ψ.1 x)) (ψ.1 x)
      rw [spinNorm_spinGrading, ← sq] at habs
      exact habs
    have hdom_int : Integrable (fun x : M ↦ (μ i ^ t) * (spinNorm P x (ψ.1 x)) ^ 2) vol :=
      (continuous_const.mul ((continuous_spinNorm P
        (ψ.2.of_le (by simp))).pow 2)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hmono := integral_mono (hF_int i).norm hdom_int hpt
    have heval : ∫ x, (μ i ^ t) * (spinNorm P x (ψ.1 x)) ^ 2 ∂vol = μ i ^ t := by
      rw [integral_const_mul, ← norm_sq_smoothSpinorToSubspace C ψ,
        smoothSpinorToSubspace_eigenSpinor C (hμ_pos i).ne' (hb i), b.orthonormal.1 i, one_pow,
        mul_one]
    exact hmono.trans_eq heval
  have hF_sum : Summable fun i : ι ↦ ∫ x, ‖F i x‖ ∂vol :=
    Summable.of_nonneg_of_le (fun i ↦ integral_nonneg fun x ↦ norm_nonneg _) hnorm_le
      (summable_eigenval_rpow_spin b hμ_pos hb ht)
  have hswap := MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum
  have hterm : ∀ i : ι, ∫ x, F i x ∂vol = (μ i ^ t) * ⟪spinGradingH C (b i), b i⟫_ℝ := fun i ↦ by
    let ψ := eigenSpinor C (μ i) (b i)
    change ∫ x, (μ i ^ t) * ⟪(SmoothSpinor.grading P ψ).1 x, ψ.1 x⟫_ℝ ∂vol =
      (μ i ^ t) * ⟪spinGradingH C (b i), b i⟫_ℝ
    rw [integral_const_mul]
    congr 1
    rw [← inner_smoothSpinorToSubspace C (SmoothSpinor.grading P ψ) ψ,
      ← spinGradingH_smoothSpinorToSubspace C ψ,
      smoothSpinorToSubspace_eigenSpinor C (hμ_pos i).ne' (hb i)]
  have hrhs : (fun x : M ↦ ∑' i : ι, F i x) =
      fun x : M ↦ spinKernelTrace P ((spinGrading P x).comp (spinHeatKernel C t x x)) :=
    funext fun x ↦ (hasSum_supertrace_spinHeatKernel_diag b hμ_pos hb ht x).tsum_eq
  rw [hrhs] at hswap
  simp_rw [hterm] at hswap
  exact hswap

private theorem tsum_fiber_eq_sum_toFinset_spin {ι α : Type*} (f : ι → ℝ) (g : ι → α) (ν : α)
    (hfin : {i : ι | g i = ν}.Finite) :
    ∑' j : g ⁻¹' {ν}, f j.1 = ∑ i ∈ hfin.toFinset, f i := by
  let _ : Fintype (g ⁻¹' {ν}) := hfin.fintype
  rw [tsum_fintype]
  exact Finset.sum_nbij (fun j : g ⁻¹' {ν} ↦ j.1)
    (fun j _ ↦ hfin.mem_toFinset.mpr j.2)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun i hi ↦ ⟨⟨i, hfin.mem_toFinset.mp hi⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

private lemma tsum_rpow_mul_eq_sum_one {ι : Type*} (μ f_inner : ι → ℝ) {t : ℝ}
    (hμ_pos : ∀ i : ι, 0 < μ i) (hμ_le : ∀ i : ι, μ i ≤ 1)
    (hsum : Summable fun i : ι ↦ (μ i ^ t) * f_inner i)
    (hfin : ∀ {ν : ℝ}, ν ≠ 0 → {i : ι | μ i = ν}.Finite)
    (hfin_lt : ∀ {ν : ℝ} (hν0 : 0 < ν), ν < 1 →
      ∑ i ∈ (hfin hν0.ne').toFinset, f_inner i = 0) :
    ∑' i : ι, (μ i ^ t) * f_inner i = ∑ i ∈ (hfin one_ne_zero).toFinset, f_inner i := by
  let g : ι → ℝ := fun i ↦ (μ i ^ t) * f_inner i
  have hfib : ∑' i : ι, g i = ∑' ν : ℝ, ∑' j : μ ⁻¹' {ν}, g j.1 :=
    (hsum.hasSum.tsum_fiberwise μ).tsum_eq.symm
  rw [hfib]
  have hzero : ∀ ν : ℝ, ν ≠ 1 → ∑' j : μ ⁻¹' {ν}, g j.1 = 0 := fun ν hν1 ↦ by
    by_cases hcond : 0 < ν ∧ ν < 1
    · rcases hcond with ⟨hν0, hlt⟩
      have hrewrite : (fun j : μ ⁻¹' {ν} ↦ g j.1) = fun j : μ ⁻¹' {ν} ↦ (ν ^ t) * f_inner j.1 :=
        funext fun j ↦ by dsimp only [g]; rw [show μ j.1 = ν from j.2]
      rw [hrewrite, tsum_mul_left, tsum_fiber_eq_sum_toFinset_spin f_inner μ ν (hfin hν0.ne'),
        hfin_lt hν0 hlt, mul_zero]
    · have hemp : IsEmpty (μ ⁻¹' {ν}) := ⟨fun j ↦ by
        have hj : μ j.1 = ν := j.2
        have hpos : 0 < ν := hj ▸ hμ_pos j.1
        have hle : ν ≤ 1 := hj ▸ hμ_le j.1
        exact hν1 (le_antisymm hle (not_lt.mp fun hlt ↦ hcond ⟨hpos, hlt⟩))⟩
      exact tsum_empty
  rw [tsum_eq_single (1 : ℝ) fun ν hν ↦ hzero ν hν]
  have hone : (fun j : μ ⁻¹' {1} ↦ g j.1) = fun j : μ ⁻¹' {1} ↦ f_inner j.1 :=
    funext fun j ↦ by dsimp only [g]; rw [show μ j.1 = 1 from j.2, Real.one_rpow, one_mul]
  rw [hone, tsum_fiber_eq_sum_toFinset_spin f_inner μ 1 (hfin one_ne_zero)]

/-- **McKean–Singer formula for the chiral Spin Dirac operator**: for every `t > 0`, the
integrated real supertrace of `spinHeatKernel C t` equals twice the complex chiral Dirac index. -/
theorem two_mul_geomDirac_index_eq_integral_supertrace {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (C : SpinFrameCover hdim o P S)
    {t : ℝ} (ht : 0 < t) :
    2 * ((Module.finrank ℂ (LinearMap.ker (geomDiracPosCLinear P S)) : ℝ) -
        (Module.finrank ℂ (LinearMap.ker (geomDiracNegCLinear P S)) : ℝ)) =
      ∫ x, spinKernelTrace P ((spinGrading P x).comp (spinHeatKernel C t x x))
        ∂riemannianVolume 𝓘(ℝ, E) M := by
  obtain ⟨_, b, μ, hμ_pos, hμ_le, hb⟩ := exists_spinHeatOpH_eigenbasis C
  have hsum : Summable fun i ↦ (μ i ^ t) * ⟪spinGradingH C (b i), b i⟫_ℝ := by
    refine Summable.of_norm_bounded
      ((summable_eigenval_rpow_spin b hμ_pos hb ht).const_smul ‖spinGradingH C‖) fun i ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (hμ_pos i) t), smul_eq_mul,
      mul_comm ‖spinGradingH C‖]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_pos_of_pos (hμ_pos i) t).le
    calc |⟪spinGradingH C (b i), b i⟫_ℝ|
        ≤ ‖spinGradingH C (b i)‖ * ‖b i‖ := abs_real_inner_le_norm _ _
      _ ≤ (‖spinGradingH C‖ * ‖b i‖) * ‖b i‖ :=
          mul_le_mul_of_nonneg_right ((spinGradingH C).le_opNorm _) (norm_nonneg _)
      _ = ‖spinGradingH C‖ := by rw [b.orthonormal.1 i, mul_one, mul_one]
  rw [← integral_supertrace_eq_tsum_spin b hμ_pos hb ht,
    tsum_rpow_mul_eq_sum_one μ (fun i ↦ ⟪spinGradingH C (b i), b i⟫_ℝ) hμ_pos hμ_le hsum
      (fun hν ↦ finite_eigenval_fiber_spin b hb hν)
      (fun h0 h1 ↦ sum_fiber_lt_one_inner_spinGradingH b hb h0 h1),
    sum_fiber_one_inner_spinGradingH b hb]

/-- **Atiyah–Singer Spin Dirac Index Theorem on self-modelled manifolds**: taking
`t = 1 / (n + 1) → 0⁺` in the McKean–Singer identity yields the integral of `aHatDensity`. -/
theorem spin_heat_proof_self (hdim : Module.finrank ℝ E = 4 * (k + 1))
    (o : Manifold.Orientation 𝓘(ℝ, E) M (Fin (4 * (k + 1))))
    (hD : IsChiralSpinDiracPair o Dpos Dneg) :
    (((Module.finrank ℂ (LinearMap.ker hD.toComplexLinearMapPos) : ℤ) -
        (Module.finrank ℂ (LinearMap.ker hD.toComplexLinearMapNeg) : ℤ) : ℤ) : ℝ) =
      ∫ x, aHatDensity 𝓘(ℝ, E) M (k + 1) hdim o x ∂riemannianVolume 𝓘(ℝ, E) M := by
  obtain ⟨P⟩ := exists_spinHermitianPair hD
  obtain ⟨S⟩ := exists_spinCliffordConnection hD P
  obtain ⟨C⟩ := exists_spinFrameCover hdim o P S
  obtain ⟨s, b, μ, hμ_pos, _, hb⟩ := exists_spinHeatOpH_eigenbasis C
  let vol := riemannianVolume 𝓘(ℝ, E) M
  let _ : IsFiniteMeasure vol := isFiniteMeasure_riemannianVolume
  let N₀ : ℕ := 2 * (k + 1) + 3
  let cdim : ℝ := ((2 * 2 ^ (2 * (k + 1)) : ℕ) : ℝ)
  obtain ⟨B₁, hB₁_nn, hB₁⟩ := exists_bound_hsNorm_spinHeatKernelApprox_sub_parametrix C
    (N := N₀) (by omega) (by omega) zero_lt_one
  obtain ⟨B₂, hB₂_nn, hB₂⟩ :=
    exists_bound_abs_trace_spinGrading_spinParametrix_diag_sub_two_aHatDensity C
      (N := N₀) (by omega)
  obtain ⟨B₀, hB₀_nn, hB₀⟩ := exists_bound_hsNorm_spinHeatKernel C one_pos
  let Btot : ℝ := Real.sqrt cdim * B₁ + B₂
  have hBtot_nn : 0 ≤ Btot := by positivity
  have hdiff : ∀ t ∈ Set.Ioc (0 : ℝ) 1, ∀ x : M,
      |spinKernelTrace P ((spinGrading P x).comp (spinHeatKernel C t x x)) -
        2 * aHatDensity 𝓘(ℝ, E) M (k + 1) hdim o x| ≤ Btot * t := fun t ht x ↦ by
    have htr_diff :
        spinKernelTrace P ((spinGrading P x).comp (spinHeatKernel C t x x)) -
          spinKernelTrace P ((spinGrading P x).comp (spinParametrix C N₀ t x x)) =
        spinKernelTrace P ((spinGrading P x).comp
          (spinHeatKernelApprox C N₀ t x x - spinParametrix C N₀ t x x)) := by
      rw [ContinuousLinearMap.comp_sub, spinKernelTrace_sub, ← spinHeatKernel_def C t x x]
    have h1 : |spinKernelTrace P ((spinGrading P x).comp (spinHeatKernel C t x x)) -
        spinKernelTrace P ((spinGrading P x).comp (spinParametrix C N₀ t x x))| ≤
        Real.sqrt cdim * B₁ * t := by
      rw [htr_diff]
      have hle := abs_spinKernelTrace_le P ((spinGrading P x).comp
        (spinHeatKernelApprox C N₀ t x x - spinParametrix C N₀ t x x))
      rw [finrank_real_spinSpace P x, spinKernelHSNorm_spinGrading_comp] at hle
      dsimp only [cdim] at hle ⊢
      have ht3 : t ^ 3 ≤ t := by
        have hsq : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
        nlinarith [ht.1]
      calc |spinKernelTrace P _|
          ≤ Real.sqrt cdim *
              spinKernelHSNorm P
                (spinHeatKernelApprox C N₀ t x x - spinParametrix C N₀ t x x) := hle
        _ ≤ Real.sqrt cdim * (B₁ * t ^ 3) :=
            mul_le_mul_of_nonneg_left (hB₁ t ht x x) (Real.sqrt_nonneg _)
        _ ≤ Real.sqrt cdim * (B₁ * t) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht3 hB₁_nn) (Real.sqrt_nonneg _)
        _ = Real.sqrt cdim * B₁ * t := by ring
    have h2 := hB₂ t ht x
    have hsplit : spinKernelTrace P ((spinGrading P x).comp (spinHeatKernel C t x x)) -
          2 * aHatDensity 𝓘(ℝ, E) M (k + 1) hdim o x =
        (spinKernelTrace P ((spinGrading P x).comp (spinHeatKernel C t x x)) -
          spinKernelTrace P ((spinGrading P x).comp (spinParametrix C N₀ t x x))) +
        (spinKernelTrace P ((spinGrading P x).comp (spinParametrix C N₀ t x x)) -
          2 * aHatDensity 𝓘(ℝ, E) M (k + 1) hdim o x) := by ring
    rw [hsplit]
    calc |_| ≤ |spinKernelTrace P ((spinGrading P x).comp (spinHeatKernel C t x x)) -
              spinKernelTrace P ((spinGrading P x).comp (spinParametrix C N₀ t x x))| +
            |spinKernelTrace P ((spinGrading P x).comp (spinParametrix C N₀ t x x)) -
              2 * aHatDensity 𝓘(ℝ, E) M (k + 1) hdim o x| := abs_add_le _ _
      _ ≤ Real.sqrt cdim * B₁ * t + B₂ * t := add_le_add h1 h2
      _ = Btot * t := by dsimp only [Btot]; ring
  let tSeq : ℕ → ℝ := fun n ↦ (1 : ℝ) / ((n : ℝ) + 1)
  have htSeq_pos : ∀ n : ℕ, 0 < tSeq n := fun n ↦ div_pos one_pos (by positivity)
  have htSeq_le : ∀ n : ℕ, tSeq n ≤ 1 := fun n ↦
    div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
  have htSeq_tendsto : Tendsto tSeq atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let F : ℕ → M → ℝ := fun n x ↦
    spinKernelTrace P ((spinGrading P x).comp (spinHeatKernel C (tSeq n) x x))
  have hF_meas : ∀ᶠ n in atTop, AEStronglyMeasurable (F n) vol :=
    Eventually.of_forall fun n ↦
      aestronglyMeasurable_supertrace_spin_diag b hμ_pos hb (htSeq_pos n)
  have hF_bound : ∃ K : ℝ, ∀ᶠ n in atTop, ∀ᵐ x ∂vol, ‖F n x‖ ≤ K := by
    refine ⟨Real.sqrt cdim * B₀ + 2 * Btot, Eventually.of_forall fun n ↦ ae_of_all _ fun x ↦ ?_⟩
    rw [Real.norm_eq_abs]
    have h1 : |spinKernelTrace P ((spinGrading P x).comp (spinHeatKernel C 1 x x))| ≤
        Real.sqrt cdim * B₀ := by
      have htr := abs_spinKernelTrace_le P ((spinGrading P x).comp (spinHeatKernel C 1 x x))
      rw [finrank_real_spinSpace P x, spinKernelHSNorm_spinGrading_comp] at htr
      dsimp only [cdim]
      exact htr.trans (mul_le_mul_of_nonneg_left (hB₀ x x) (Real.sqrt_nonneg _))
    have hd0 := hdiff 1 ⟨zero_lt_one, le_rfl⟩ x
    rw [mul_one] at hd0
    have hdn := hdiff (tSeq n) ⟨htSeq_pos n, htSeq_le n⟩ x
    have hdn_le : |F n x - 2 * aHatDensity 𝓘(ℝ, E) M (k + 1) hdim o x| ≤ Btot := by
      calc |F n x - 2 * aHatDensity 𝓘(ℝ, E) M (k + 1) hdim o x| ≤ Btot * tSeq n := hdn
        _ ≤ Btot * 1 := mul_le_mul_of_nonneg_left (htSeq_le n) hBtot_nn
        _ = Btot := mul_one _
    have h1' := abs_le.mp h1
    have hd0' := abs_le.mp hd0
    have hdn' := abs_le.mp hdn_le
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hF_lim : ∀ᵐ x ∂vol,
      Tendsto (fun n ↦ F n x) atTop (𝓝 (2 * aHatDensity 𝓘(ℝ, E) M (k + 1) hdim o x)) :=
    ae_of_all _ fun x ↦ by
      have h0 : Tendsto (fun n ↦ Btot * tSeq n) atTop (𝓝 0) := by
        simpa [mul_zero] using htSeq_tendsto.const_mul Btot
      refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp h0) ε hε
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [Real.dist_eq]
      have hbd := hdiff (tSeq n) ⟨htSeq_pos n, htSeq_le n⟩ x
      have hlt := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hBtot_nn (htSeq_pos n).le)] at hlt
      exact hbd.trans_lt hlt
  have htend := MeasureTheory.tendsto_integral_filter_of_norm_le_const hF_meas hF_bound hF_lim
  have hconst : (fun n : ℕ ↦ ∫ x, F n x ∂vol) =
      fun _ ↦ 2 * ((Module.finrank ℂ (LinearMap.ker (geomDiracPosCLinear P S)) : ℝ) -
        (Module.finrank ℂ (LinearMap.ker (geomDiracNegCLinear P S)) : ℝ)) :=
    funext fun n ↦ (two_mul_geomDirac_index_eq_integral_supertrace C (htSeq_pos n)).symm
  rw [hconst] at htend
  have h2eq : 2 * ((Module.finrank ℂ (LinearMap.ker (geomDiracPosCLinear P S)) : ℝ) -
        (Module.finrank ℂ (LinearMap.ker (geomDiracNegCLinear P S)) : ℝ)) =
      ∫ x, 2 * aHatDensity 𝓘(ℝ, E) M (k + 1) hdim o x ∂vol :=
    tendsto_nhds_unique tendsto_const_nhds htend
  rw [integral_const_mul] at h2eq
  have hidx_int := chiralSpinDirac_index_eq_geomDirac hD P S
  have hidx : (((Module.finrank ℂ (LinearMap.ker hD.toComplexLinearMapPos) : ℤ) -
        (Module.finrank ℂ (LinearMap.ker hD.toComplexLinearMapNeg) : ℤ) : ℤ) : ℝ) =
      (Module.finrank ℂ (LinearMap.ker (geomDiracPosCLinear P S)) : ℝ) -
        (Module.finrank ℂ (LinearMap.ker (geomDiracNegCLinear P S)) : ℝ) := by
    exact_mod_cast hidx_int
  rw [hidx]
  linarith

end SelfModelSpinProof

/-! ### 3. General Atiyah–Singer Spin Dirac Index Theorem -/

/-- **Atiyah–Singer Spin Dirac Index Theorem (Atiyah–Singer III, Theorem 5.3)**:
on a closed oriented smooth Riemannian manifold `(M, g, o)` of dimension `4 * (k + 1)`, the complex
chiral index of any untwisted chiral Spin Dirac operator pair `(Dpos, Dneg)` equals the integral of
the `Â`-genus density `aHatDensity I M (k + 1) hdim o` against `riemannianVolume I M`. -/
theorem spin_heat_proof
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [BoundarylessManifold I M]
    [T2Space M] [MeasurableSpace M] [BorelSpace M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {k : ℕ} (hdim : Module.finrank ℝ E = 4 * (k + 1))
    {o : Manifold.Orientation I M (Fin (4 * (k + 1)))}
    {Fpos : Type*} [NormedAddCommGroup Fpos] [InnerProductSpace ℂ Fpos]
    [FiniteDimensional ℂ Fpos]
    {Spos : M → Type*} [TopologicalSpace (TotalSpace Fpos Spos)]
    [∀ x, NormedAddCommGroup (Spos x)] [∀ x, InnerProductSpace ℂ (Spos x)]
    [FiberBundle Fpos Spos] [VectorBundle ℝ Fpos Spos] [VectorBundle ℂ Fpos Spos]
    [ContMDiffVectorBundle ∞ Fpos Spos I]
    {Fneg : Type*} [NormedAddCommGroup Fneg] [InnerProductSpace ℂ Fneg]
    [FiniteDimensional ℂ Fneg]
    {Sneg : M → Type*} [TopologicalSpace (TotalSpace Fneg Sneg)]
    [∀ x, NormedAddCommGroup (Sneg x)] [∀ x, InnerProductSpace ℂ (Sneg x)]
    [FiberBundle Fneg Sneg] [VectorBundle ℝ Fneg Sneg] [VectorBundle ℂ Fneg Sneg]
    [ContMDiffVectorBundle ∞ Fneg Sneg I]
    {Dpos : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; Fpos, Spos⟯ Cₛ^∞⟮I; Fneg, Sneg⟯ 1}
    {Dneg : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; Fneg, Sneg⟯ Cₛ^∞⟮I; Fpos, Spos⟯ 1}
    (hD : IsChiralSpinDiracPair o Dpos Dneg) :
    (((Module.finrank ℂ (LinearMap.ker hD.toComplexLinearMapPos) : ℤ) -
      (Module.finrank ℂ (LinearMap.ker hD.toComplexLinearMapNeg) : ℤ) : ℤ) : ℝ) =
      ∫ x, aHatDensity I M (k + 1) hdim o x ∂riemannianVolume I M :=
  spin_dirac_of_modelWithCornersSelf hdim o hD
    fun _ _ _ _ _ _ _ _ _ _ _ _ oN _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hDN ↦
      spin_heat_proof_self hdim oN hDN

end IndexTheory
