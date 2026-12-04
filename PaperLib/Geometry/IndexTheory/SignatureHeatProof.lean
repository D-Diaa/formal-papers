/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.HeatSpectrum
public import PaperLib.Geometry.IndexTheory.InteriorModel
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

/-!
# Heat-Kernel Proof of the Hirzebruch Signature Theorem

Assembles the complete proof under standard Lean axioms of the Hirzebruch signature theorem
(`TauCeti.signature_heat_proof`) from the Getzler–parametrix short-time asymptotic expansion
(`FormParametrix`, `FormHeatKernel`) and the spectral decomposition + McKean–Singer cancellation
(`HeatHilbert`, `HeatSpectrum`):

1. **Pointwise fiber trace identities**: express `formKernelTrace` and
   `formKernelTrace ((formHodgeStarCLMFormKernelOps o x).comp A)` in terms of an orthonormal
   frame basis `e.exteriorPower (2 * k)`, and connect the diagonal heat kernel at time `t` to the
   `L²` inner
   product of half-time heat kernels via Chapman–Kolmogorov (`spatialKernelComp_heatKernel`) and
   symmetry (`formKernelAdjoint_heatKernel`).
2. **Mercer trace expansion and trace-class summability**: for an orthonormal eigenbasis `b` of
   `heatOpH C hk one_pos` with eigenvalues `0 < μ i ≤ 1`, prove `Summable (fun i ↦ μ i ^ t)` for
   all `t > 0` by integrating the nonneg pointwise Mercer sum over `M`.
3. **Integrated supertrace and McKean–Singer time-independence**: sum the polarized Parseval
   identity over an orthonormal basis of `⋀^{2k} T_x M`, exchange `∑'` and `∫` via
   `MeasureTheory.integral_tsum_of_summable_integral_norm`, group fiberwise by `μ`, and apply
   `sum_fiber_one_inner_hodgeStarH` and `sum_fiber_lt_one_inner_hodgeStarH` to obtain
   `(harmonicSignatureIndex o _ : ℝ) = ∫ x, tr(⋆ H(t, x, x)) dV` for every `t > 0`.
4. **Small-time limit `t → 0⁺`**: apply `MeasureTheory.tendsto_integral_filter_of_norm_le_const`
   along `t_n = 1 / (n + 1)` using the uniform `O(t³)` parametrix error bound and uniform `O(t)`
   local index convergence to `hirzebruchLDensity`.
5. **Reduction to general `ModelWithCorners`**: lift from nonempty manifolds modelled on `𝓘(ℝ, E)`
   to arbitrary closed oriented smooth Riemannian `4k`-manifolds via
   `hirzebruch_signature_of_modelWithCornersSelf`.
-/

public section

noncomputable section

open Bundle MeasureTheory Set Filter Topology Module TauCeti.Manifold
open PaperLib.Geometry.IndexTheory
open scoped Manifold ContDiff InnerProductSpace BigOperators

namespace TauCeti

open PaperLib (spatialKernelComp_def)

/-! ### 1. Pointwise alternating-form basis and trace identities -/

section PointwiseAlgebra

private theorem sum_alternatingFormInner_mul {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {n p : ℕ}
    (e : OrthonormalBasis (Fin n) ℝ V) (α β : V [⋀^Fin p]→L[ℝ] ℝ) :
    ∑ s : Set.powersetCard (Fin n) p,
      alternatingFormInner V p α (alternatingFormEquiv V p (e.exteriorPower p s)) *
      alternatingFormInner V p β (alternatingFormEquiv V p (e.exteriorPower p s)) =
      alternatingFormInner V p α β := by
  have hterm : ∀ s : Set.powersetCard (Fin n) p,
      alternatingFormInner V p α (alternatingFormEquiv V p (e.exteriorPower p s)) *
        alternatingFormInner V p β (alternatingFormEquiv V p (e.exteriorPower p s)) =
      ⟪(alternatingFormEquiv V p).symm α, e.exteriorPower p s⟫_ℝ *
        ⟪e.exteriorPower p s, (alternatingFormEquiv V p).symm β⟫_ℝ := fun s ↦ by
    rw [alternatingFormInner_apply, alternatingFormInner_apply,
      LinearEquiv.symm_apply_apply,
      real_inner_comm ((alternatingFormEquiv V p).symm β) (e.exteriorPower p s)]
  simp_rw [hterm]
  rw [(e.exteriorPower p).sum_inner_mul_inner, alternatingFormInner_apply]

private theorem formKernelTrace_eq_sum_orthonormalBasis {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {n p : ℕ}
    (e : OrthonormalBasis (Fin n) ℝ V)
    (A : (V [⋀^Fin p]→L[ℝ] ℝ) →L[ℝ] (V [⋀^Fin p]→L[ℝ] ℝ)) :
    formKernelTrace A =
      ∑ s : Set.powersetCard (Fin n) p,
        alternatingFormInner V p
          (alternatingFormEquiv V p (e.exteriorPower p s))
          (A (alternatingFormEquiv V p (e.exteriorPower p s))) := by
  let b := (e.exteriorPower p).toBasis.map (alternatingFormEquiv V p)
  rw [formKernelTrace_def, LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe,
    alternatingFormInner_apply, LinearEquiv.symm_apply_apply]
  have hbs : b s = alternatingFormEquiv V p (e.exteriorPower p s) := by
    change ((e.exteriorPower p).toBasis.map (alternatingFormEquiv V p)) s = _
    rw [Basis.map_apply, OrthonormalBasis.coe_toBasis]
  rw [hbs, Basis.map_repr, LinearEquiv.trans_apply,
    (e.exteriorPower p).coe_toBasis_repr_apply, (e.exteriorPower p).repr_apply_apply]

private theorem formKernelTrace_sub {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {p : ℕ}
    (A B : (V [⋀^Fin p]→L[ℝ] ℝ) →L[ℝ] (V [⋀^Fin p]→L[ℝ] ℝ)) :
    formKernelTrace (A - B) = formKernelTrace A - formKernelTrace B := by
  simp only [formKernelTrace_def, ContinuousLinearMap.toLinearMap_sub, map_sub]

end PointwiseAlgebra

/-! ### 2. Mercer trace, McKean–Singer time-independence, and small-time limit -/

section SelfModelProof

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  {k : ℕ} {hdim : Module.finrank ℝ E = 4 * k}
  {o : Manifold.Orientation 𝓘(ℝ, E) M (Fin (4 * k))}

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
private theorem formKernelTrace_hodgeStar_comp_eq_sum (C : NormalFrameCover hdim o)
    (x : M) {ix : Fin C.numPatches} (hx : x ∈ (C.patch ix).frameSet)
    (A : FormKernelFiber 𝓘(ℝ, E) (2 * k) x x) :
    let e_x := (C.patch ix).frameBasisAt hx
    formKernelTrace ((formHodgeStarCLMFormKernelOps o x).comp A) =
      ∑ s : Set.powersetCard (Fin (4 * k)) (2 * k),
        alternatingFormInner (TangentSpace 𝓘(ℝ, E) x) (2 * k)
          (formHodgeStarCLMFormKernelOps o x
            (alternatingFormEquiv (TangentSpace 𝓘(ℝ, E) x) (2 * k)
              (e_x.exteriorPower (2 * k) s)))
          (A (alternatingFormEquiv (TangentSpace 𝓘(ℝ, E) x) (2 * k)
            (e_x.exteriorPower (2 * k) s))) := by
  dsimp only
  let e_x := (C.patch ix).frameBasisAt hx
  rw [formKernelTrace_eq_sum_orthonormalBasis e_x ((formHodgeStarCLMFormKernelOps o x).comp A)]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [ContinuousLinearMap.comp_apply, alternatingFormInner_comm,
    alternatingFormInner_apply_left (formHodgeStarCLMFormKernelOps o x),
    formKernelAdjoint_formHodgeStarCLM, alternatingFormInner_comm]

omit [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
private theorem formNorm_formHodgeStarCLM (o : Manifold.Orientation 𝓘(ℝ, E) M (Fin (4 * k)))
    (x : M) (α : TangentSpace 𝓘(ℝ, E) x [⋀^Fin (2 * k)]→L[ℝ] ℝ) :
    formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k) (formHodgeStarCLMFormKernelOps o x α) =
      formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k) α := by
  have hsq : (formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k) (formHodgeStarCLMFormKernelOps o x α)) ^ 2 =
      (formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k) α) ^ 2 := by
    rw [formNorm_sq, formNorm_sq, alternatingFormInner_apply_left,
      formKernelAdjoint_formHodgeStarCLM]
    have hcomp := congrArg
      (fun L : FormKernelFiber 𝓘(ℝ, E) (2 * k) x x ↦ L α) (formHodgeStarCLM_comp_self o x)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hcomp
    rw [hcomp]
  have h1 := formNorm_nonneg (2 * k) (formHodgeStarCLMFormKernelOps o x α)
  have h2 := formNorm_nonneg (2 * k) α
  nlinarith

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
private theorem finrank_extPow_eq_card (C : NormalFrameCover hdim o) (x : M) :
    Module.finrank ℝ (⋀[ℝ]^(2 * k) (TangentSpace 𝓘(ℝ, E) x)) =
      Fintype.card (Set.powersetCard (Fin (4 * k)) (2 * k)) := by
  obtain ⟨ix, hix⟩ := C.exists_mem_support x
  have hx : x ∈ (C.patch ix).frameSet :=
    (C.patch ix).baseSet_subset_frameSet (C.support_subset_baseSet ix hix)
  exact Module.finrank_eq_card_basis (((C.patch ix).frameBasisAt hx).exteriorPower (2 * k)).toBasis

private theorem integral_inner_heatKernel_eq_diag (hk : 1 ≤ k) (C : NormalFrameCover hdim o)
    {t : ℝ} (ht : 0 < t) (x : M)
    (v w : TangentSpace 𝓘(ℝ, E) x [⋀^Fin (2 * k)]→L[ℝ] ℝ) :
    ∫ y, alternatingFormInner (TangentSpace 𝓘(ℝ, E) y) (2 * k)
        (formHeatKernel C (t / 2) y x v) (formHeatKernel C (t / 2) y x w)
        ∂riemannianVolume 𝓘(ℝ, E) M =
      alternatingFormInner (TangentSpace 𝓘(ℝ, E) x) (2 * k) v (formHeatKernel C t x x w) := by
  let μ := riemannianVolume 𝓘(ℝ, E) M
  let L : (TangentSpace 𝓘(ℝ, E) x [⋀^Fin (2 * k)]→L[ℝ] ℝ) →L[ℝ] ℝ :=
    (alternatingFormInner (TangentSpace 𝓘(ℝ, E) x) (2 * k) v).toContinuousLinearMap
  let φ : FormKernelFiber 𝓘(ℝ, E) (2 * k) x x →L[ℝ] ℝ :=
    L.comp (ContinuousLinearMap.apply ℝ (TangentSpace 𝓘(ℝ, E) x [⋀^Fin (2 * k)]→L[ℝ] ℝ) w)
  have hpt : ∀ y : M, alternatingFormInner (TangentSpace 𝓘(ℝ, E) y) (2 * k)
        (formHeatKernel C (t / 2) y x v) (formHeatKernel C (t / 2) y x w) =
      φ ((formHeatKernel C (t / 2) x y).comp (formHeatKernel C (t / 2) y x)) := fun y ↦ by
    rw [alternatingFormInner_apply_left, formKernelAdjoint_heatKernel hk C (half_pos ht) y x]
    rfl
  simp_rw [hpt]
  rw [φ.integral_comp_comm (integrable_heatKernel_comp C (half_pos ht) (half_pos ht) x x),
    ← spatialKernelComp_def, spatialKernelComp_heatKernel hk C (half_pos ht) (half_pos ht) x x,
    add_halves]
  rfl

private theorem integral_hsNorm_sq_heatKernel_eq_trace (hk : 1 ≤ k) (C : NormalFrameCover hdim o)
    {t : ℝ} (ht : 0 < t) (x : M) :
    ∫ y, (formKernelHSNorm (formHeatKernel C (t / 2) y x)) ^ 2 ∂riemannianVolume 𝓘(ℝ, E) M =
      formKernelTrace (formHeatKernel C t x x) := by
  let μ := riemannianVolume 𝓘(ℝ, E) M
  obtain ⟨ix, hix⟩ := C.exists_mem_support x
  have hx : x ∈ (C.patch ix).frameSet :=
    (C.patch ix).baseSet_subset_frameSet (C.support_subset_baseSet ix hix)
  let e_x := (C.patch ix).frameBasisAt hx
  let v : Set.powersetCard (Fin (4 * k)) (2 * k) →
      (TangentSpace 𝓘(ℝ, E) x [⋀^Fin (2 * k)]→L[ℝ] ℝ) :=
    fun s ↦ alternatingFormEquiv (TangentSpace 𝓘(ℝ, E) x) (2 * k) (e_x.exteriorPower (2 * k) s)
  have hint : ∀ s : Set.powersetCard (Fin (4 * k)) (2 * k),
      Integrable (fun y ↦ alternatingFormInner (TangentSpace 𝓘(ℝ, E) y) (2 * k)
        (formHeatKernel C (t / 2) y x (v s)) (formHeatKernel C (t / 2) y x (v s))) μ := fun s ↦
    (continuous_alternatingFormInner
      ((isSmoothForm_heatKernel_x hk C (half_pos ht) x (v s)).of_le (by simp))
      ((isSmoothForm_heatKernel_x hk C (half_pos ht) x (v s)).of_le
        (by simp))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsum : (∫ y, (formKernelHSNorm (formHeatKernel C (t / 2) y x)) ^ 2 ∂μ) =
      ∑ s : Set.powersetCard (Fin (4 * k)) (2 * k),
        ∫ y, alternatingFormInner (TangentSpace 𝓘(ℝ, E) y) (2 * k)
          (formHeatKernel C (t / 2) y x (v s)) (formHeatKernel C (t / 2) y x (v s)) ∂μ := by
    rw [← integral_finsetSum Finset.univ (fun s _ ↦ hint s)]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    obtain ⟨iy, hiy⟩ := C.exists_mem_support y
    have hy : y ∈ (C.patch iy).frameSet :=
      (C.patch iy).baseSet_subset_frameSet (C.support_subset_baseSet iy hiy)
    dsimp only
    rw [formKernelHSNorm_eq_sum_orthonormalBasis e_x ((C.patch iy).frameBasisAt hy)
      (formHeatKernel C (t / 2) y x)]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← real_inner_self_eq_norm_sq, inner_formToExt ((C.patch iy).frameBasisAt hy) (2 * k)]
  rw [hsum, formKernelTrace_eq_sum_orthonormalBasis e_x (formHeatKernel C t x x)]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  exact integral_inner_heatKernel_eq_diag hk C ht x (v s) (v s)

private theorem heatLift_eigen_eq (C : NormalFrameCover hdim o) (hk : 1 ≤ k) {μ : ℝ} (hμ : 0 < μ)
    {u : FormL2Subspace C} (hu : heatOpH C hk one_pos u = μ • u) {s : ℝ} (hs : 0 < s) :
    heatLift C s (u : FormL2Ambient C) = (μ ^ s) • (eigenForm C hk μ u).1 := by
  let ψ := eigenForm C hk μ u
  have hsub : (u : FormL2Ambient C) = formToL2 C (ψ.isSmoothForm.of_le (by simp)) := by
    have h1 := congrArg Subtype.val (smoothToSubspace_eigenForm C hk hμ.ne' hu).symm
    exact h1.trans (smoothToSubspace_val C ψ)
  rw [hsub, heatLift_formToL2 hk C hs (ψ.isSmoothForm.of_le (by simp))]
  exact heatOp_eigenForm C hk hμ hu hs

/-- **Mercer diagonal trace expansion**: for every `t > 0` and `x : M`,
`∑' i, μ i ^ t * ‖ψ i x‖² = tr(H(t, x, x))`. -/
theorem hasSum_trace_heatKernel_diag {C : NormalFrameCover hdim o} {ι : Type*}
    (b : HilbertBasis ι ℝ (FormL2Subspace C)) (hk : 1 ≤ k) {μ : ι → ℝ}
    (hμ_pos : ∀ i : ι, 0 < μ i)
    (hb : ∀ i : ι, heatOpH C hk one_pos (b i) = μ i • b i)
    {t : ℝ} (ht : 0 < t) (x : M) :
    HasSum (fun i : ι ↦ (μ i ^ t) *
        (formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k)
          ((eigenForm C hk (μ i) (b i)).1 x)) ^ 2)
      (formKernelTrace (formHeatKernel C t x x)) := by
  have hbase := hasSum_formNorm_heatLift_sq b hk (half_pos ht) x
  rw [integral_hsNorm_sq_heatKernel_eq_trace hk C ht x] at hbase
  have hfun : (fun i : ι ↦ (formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k)
        (heatLift C (t / 2) (b i : FormL2Ambient C) x)) ^ 2) =
      fun i : ι ↦ (μ i ^ t) *
        (formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k)
          ((eigenForm C hk (μ i) (b i)).1 x)) ^ 2 := by
    funext i
    have hl := congrFun (heatLift_eigen_eq C hk (hμ_pos i) (hb i) (half_pos ht)) x
    rw [hl, Pi.smul_apply, formNorm_smul, mul_pow, sq_abs]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hμ_pos i).le]
    congr 1; push_cast; ring
  rwa [hfun] at hbase

/-- **Trace-class summability**: `∑' i, μ i ^ t < ∞` for every `t > 0`. -/
theorem summable_eigenval_rpow {C : NormalFrameCover hdim o} {ι : Type*}
    (b : HilbertBasis ι ℝ (FormL2Subspace C)) (hk : 1 ≤ k) {μ : ι → ℝ}
    (hμ_pos : ∀ i : ι, 0 < μ i)
    (hb : ∀ i : ι, heatOpH C hk one_pos (b i) = μ i • b i)
    {t : ℝ} (ht : 0 < t) :
    Summable fun i : ι ↦ μ i ^ t := by
  let vol := riemannianVolume 𝓘(ℝ, E) M
  let _ : IsFiniteMeasure vol := isFiniteMeasure_riemannianVolume
  obtain ⟨B, hB_nn, hB⟩ := exists_bound_hsNorm_heatKernel C ht
  let cdim : ℝ := Fintype.card (Set.powersetCard (Fin (4 * k)) (2 * k))
  let Mbound : ℝ := vol.real Set.univ * (Real.sqrt cdim * B)
  refine summable_of_sum_le (c := Mbound)
    (fun i ↦ (Real.rpow_pos_of_pos (hμ_pos i) t).le) fun s ↦ ?_
  have hint_one : ∀ i : ι,
      ∫ x, (formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k)
        ((eigenForm C hk (μ i) (b i)).1 x)) ^ 2 ∂vol = 1 := fun i ↦ by
    rw [← norm_sq_smoothToSubspace C (eigenForm C hk (μ i) (b i)),
      smoothToSubspace_eigenForm C hk (hμ_pos i).ne' (hb i), b.orthonormal.1 i, one_pow]
  have hint_fn : ∀ i : ι,
      Integrable (fun x ↦ (μ i ^ t) *
        (formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k)
          ((eigenForm C hk (μ i) (b i)).1 x)) ^ 2) vol := fun i ↦ by
    have hcont : Continuous (fun x ↦ (μ i ^ t) *
        (formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k)
          ((eigenForm C hk (μ i) (b i)).1 x)) ^ 2) :=
      continuous_const.mul ((continuous_formNorm_of_isSmoothForm
        ((eigenForm C hk (μ i) (b i)).isSmoothForm.of_le (by simp))).pow 2)
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsum_eq : ∑ i ∈ s, μ i ^ t =
      ∫ x, ∑ i ∈ s, (μ i ^ t) *
        (formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k)
          ((eigenForm C hk (μ i) (b i)).1 x)) ^ 2 ∂vol := by
    rw [integral_finsetSum s (fun i _ ↦ hint_fn i)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_const_mul, hint_one i, mul_one]
  rw [hsum_eq]
  have hpt : ∀ x : M,
      ∑ i ∈ s, (μ i ^ t) *
        (formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k)
          ((eigenForm C hk (μ i) (b i)).1 x)) ^ 2 ≤ Real.sqrt cdim * B := fun x ↦ by
    have hhas := hasSum_trace_heatKernel_diag b hk hμ_pos hb ht x
    have hle1 : ∑ i ∈ s, (μ i ^ t) *
          (formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k)
            ((eigenForm C hk (μ i) (b i)).1 x)) ^ 2 ≤
        formKernelTrace (formHeatKernel C t x x) := by
      have h1 := hhas.summable.sum_le_tsum s (fun i _ ↦
        mul_nonneg (Real.rpow_pos_of_pos (hμ_pos i) t).le (sq_nonneg _))
      rwa [hhas.tsum_eq] at h1
    have hle2 : formKernelTrace (formHeatKernel C t x x) ≤ Real.sqrt cdim * B := by
      refine (le_abs_self _).trans ?_
      have htr := abs_formKernelTrace_le (formHeatKernel C t x x)
      rw [finrank_extPow_eq_card C x] at htr
      exact htr.trans (mul_le_mul_of_nonneg_left (hB x x) (Real.sqrt_nonneg _))
    exact hle1.trans hle2
  have hmono := integral_mono (integrable_finsetSum s fun i _ ↦ hint_fn i)
    (integrable_const (Real.sqrt cdim * B)) hpt
  simpa [Mbound, integral_const, smul_eq_mul] using hmono

/-- **Pointwise Mercer supertrace expansion**: for every `t > 0` and `x : M`,
`∑' i, μ i ^ t * ⟨⋆ ψ_i(x), ψ_i(x)⟩ = tr(⋆ H(t, x, x))`. -/
theorem hasSum_supertrace_heatKernel_diag {C : NormalFrameCover hdim o} {ι : Type*}
    (b : HilbertBasis ι ℝ (FormL2Subspace C)) (hk : 1 ≤ k) {μ : ι → ℝ}
    (hμ_pos : ∀ i : ι, 0 < μ i)
    (hb : ∀ i : ι, heatOpH C hk one_pos (b i) = μ i • b i)
    {t : ℝ} (ht : 0 < t) (x : M) :
    HasSum (fun i : ι ↦ (μ i ^ t) *
        alternatingFormInner (TangentSpace 𝓘(ℝ, E) x) (2 * k)
          (formHodgeStarCLMFormKernelOps o x ((eigenForm C hk (μ i) (b i)).1 x))
          ((eigenForm C hk (μ i) (b i)).1 x))
      (formKernelTrace ((formHodgeStarCLMFormKernelOps o x).comp (formHeatKernel C t x x))) := by
  obtain ⟨ix, hix⟩ := C.exists_mem_support x
  have hx : x ∈ (C.patch ix).frameSet :=
    (C.patch ix).baseSet_subset_frameSet (C.support_subset_baseSet ix hix)
  let e_x := (C.patch ix).frameBasisAt hx
  let v : Set.powersetCard (Fin (4 * k)) (2 * k) →
      (TangentSpace 𝓘(ℝ, E) x [⋀^Fin (2 * k)]→L[ℝ] ℝ) :=
    fun s ↦ alternatingFormEquiv (TangentSpace 𝓘(ℝ, E) x) (2 * k) (e_x.exteriorPower (2 * k) s)
  have hsum : HasSum (fun i : ι ↦ ∑ s : Set.powersetCard (Fin (4 * k)) (2 * k),
        alternatingFormInner (TangentSpace 𝓘(ℝ, E) x) (2 * k)
          (heatLift C (t / 2) (b i : FormL2Ambient C) x) (formHodgeStarCLMFormKernelOps o x (v s)) *
        alternatingFormInner (TangentSpace 𝓘(ℝ, E) x) (2 * k)
          (heatLift C (t / 2) (b i : FormL2Ambient C) x) (v s))
      (∑ s : Set.powersetCard (Fin (4 * k)) (2 * k),
        ∫ y, alternatingFormInner (TangentSpace 𝓘(ℝ, E) y) (2 * k)
          (formHeatKernel C (t / 2) y x (formHodgeStarCLMFormKernelOps o x (v s)))
          (formHeatKernel C (t / 2) y x (v s)) ∂riemannianVolume 𝓘(ℝ, E) M) :=
    hasSum_sum fun s _ ↦
      hasSum_inner_heatLift_mul b hk (half_pos ht) x (formHodgeStarCLMFormKernelOps o x (v s)) (v s)
  have hfun : (fun i : ι ↦ ∑ s : Set.powersetCard (Fin (4 * k)) (2 * k),
        alternatingFormInner (TangentSpace 𝓘(ℝ, E) x) (2 * k)
          (heatLift C (t / 2) (b i : FormL2Ambient C) x) (formHodgeStarCLMFormKernelOps o x (v s)) *
        alternatingFormInner (TangentSpace 𝓘(ℝ, E) x) (2 * k)
          (heatLift C (t / 2) (b i : FormL2Ambient C) x) (v s)) =
      fun i : ι ↦ (μ i ^ t) *
        alternatingFormInner (TangentSpace 𝓘(ℝ, E) x) (2 * k)
          (formHodgeStarCLMFormKernelOps o x ((eigenForm C hk (μ i) (b i)).1 x))
          ((eigenForm C hk (μ i) (b i)).1 x) := by
    funext i
    let α := (eigenForm C hk (μ i) (b i)).1 x
    have hl : heatLift C (t / 2) (b i : FormL2Ambient C) x = (μ i ^ (t / 2)) • α :=
      congrFun (heatLift_eigen_eq C hk (hμ_pos i) (hb i) (half_pos ht)) x
    have hpow : (μ i ^ (t / 2)) * (μ i ^ (t / 2)) = μ i ^ t := by
      rw [← Real.rpow_add (hμ_pos i), add_halves]
    have hstep : ∀ s : Set.powersetCard (Fin (4 * k)) (2 * k),
        alternatingFormInner (TangentSpace 𝓘(ℝ, E) x) (2 * k)
          ((μ i ^ (t / 2)) • α) (formHodgeStarCLMFormKernelOps o x (v s)) *
        alternatingFormInner (TangentSpace 𝓘(ℝ, E) x) (2 * k)
          ((μ i ^ (t / 2)) • α) (v s) =
        (μ i ^ t) *
          (alternatingFormInner (TangentSpace 𝓘(ℝ, E) x) (2 * k)
            (formHodgeStarCLMFormKernelOps o x α) (v s) *
          alternatingFormInner (TangentSpace 𝓘(ℝ, E) x) (2 * k) α (v s)) := fun s ↦ by
      have h1 : alternatingFormInner (TangentSpace 𝓘(ℝ, E) x) (2 * k)
            ((μ i ^ (t / 2)) • α) (formHodgeStarCLMFormKernelOps o x (v s)) =
          (μ i ^ (t / 2)) * alternatingFormInner (TangentSpace 𝓘(ℝ, E) x) (2 * k)
            (formHodgeStarCLMFormKernelOps o x α) (v s) := by
        rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
        congr 1
        rw [alternatingFormInner_comm,
          alternatingFormInner_apply_left (formHodgeStarCLMFormKernelOps o x),
          formKernelAdjoint_formHodgeStarCLM, alternatingFormInner_comm]
      have h2 : alternatingFormInner (TangentSpace 𝓘(ℝ, E) x) (2 * k)
            ((μ i ^ (t / 2)) • α) (v s) =
          (μ i ^ (t / 2)) * alternatingFormInner (TangentSpace 𝓘(ℝ, E) x) (2 * k) α (v s) := by
        rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
      rw [h1, h2, ← hpow]; ring
    simp_rw [hl, hstep, ← Finset.mul_sum]
    rw [sum_alternatingFormInner_mul e_x (formHodgeStarCLMFormKernelOps o x α) α]
  have htarget : (∑ s : Set.powersetCard (Fin (4 * k)) (2 * k),
        ∫ y, alternatingFormInner (TangentSpace 𝓘(ℝ, E) y) (2 * k)
          (formHeatKernel C (t / 2) y x (formHodgeStarCLMFormKernelOps o x (v s)))
          (formHeatKernel C (t / 2) y x (v s)) ∂riemannianVolume 𝓘(ℝ, E) M) =
      formKernelTrace ((formHodgeStarCLMFormKernelOps o x).comp (formHeatKernel C t x x)) := by
    rw [formKernelTrace_hodgeStar_comp_eq_sum C x hx (formHeatKernel C t x x)]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    exact integral_inner_heatKernel_eq_diag hk C ht x (formHodgeStarCLMFormKernelOps o x (v s))
      (v s)
  rwa [hfun, htarget] at hsum

omit [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
private theorem continuous_hodgeStar_inner (o : Manifold.Orientation 𝓘(ℝ, E) M (Fin (4 * k)))
    (α : SmoothForm 𝓘(ℝ, E) M ℝ (2 * k)) :
    Continuous (fun x : M ↦
      alternatingFormInner (TangentSpace 𝓘(ℝ, E) x) (2 * k)
        (formHodgeStarCLMFormKernelOps o x (α.1 x)) (α.1 x)) := by
  have heq : (fun x : M ↦ alternatingFormInner (TangentSpace 𝓘(ℝ, E) x) (2 * k)
        (formHodgeStarCLMFormKernelOps o x (α.1 x)) (α.1 x)) =
      fun x : M ↦ alternatingFormInner (TangentSpace 𝓘(ℝ, E) x) (2 * k)
        ((SmoothForm.hodgeStar o (by omega : 2 * k + 2 * k = 4 * k) α).1 x) (α.1 x) := by
    funext x
    rw [formHodgeStarCLM_apply_form_kernel_ops o x α.1, SmoothForm.coe_hodgeStar o (by omega) α]
  rw [heq]
  exact continuous_alternatingFormInner
    ((SmoothForm.hodgeStar o (by omega : 2 * k + 2 * k = 4 * k) α).isSmoothForm.of_le (by simp))
    (α.isSmoothForm.of_le (by simp))

private theorem aestronglyMeasurable_supertrace_diag {C : NormalFrameCover hdim o} {ι : Type*}
    (b : HilbertBasis ι ℝ (FormL2Subspace C)) (hk : 1 ≤ k) {μ : ι → ℝ}
    (hμ_pos : ∀ i : ι, 0 < μ i)
    (hb : ∀ i : ι, heatOpH C hk one_pos (b i) = μ i • b i)
    {t : ℝ} (ht : 0 < t) :
    AEStronglyMeasurable
      (fun x : M ↦
        formKernelTrace ((formHodgeStarCLMFormKernelOps o x).comp (formHeatKernel C t x x)))
      (riemannianVolume 𝓘(ℝ, E) M) := by
  let _ : Countable ι := countable_eigenbasis b hk hμ_pos hb
  have _ : (Filter.atTop : Filter (Finset ι)).IsCountablyGenerated :=
    Filter.atTop_countable_basis.isCountablyGenerated
  let g : ι → M → ℝ := fun i x ↦ (μ i ^ t) *
    alternatingFormInner (TangentSpace 𝓘(ℝ, E) x) (2 * k)
      (formHodgeStarCLMFormKernelOps o x ((eigenForm C hk (μ i) (b i)).1 x))
      ((eigenForm C hk (μ i) (b i)).1 x)
  have hcont_i : ∀ i : ι, Continuous (g i) := fun i ↦
    continuous_const.mul (continuous_hodgeStar_inner o (eigenForm C hk (μ i) (b i)))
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
    (ae_of_all _ fun x ↦ hasSum_supertrace_heatKernel_diag b hk hμ_pos hb ht x)

private theorem integral_supertrace_eq_tsum {C : NormalFrameCover hdim o} {ι : Type*}
    (b : HilbertBasis ι ℝ (FormL2Subspace C)) (hk : 1 ≤ k) {μ : ι → ℝ}
    (hμ_pos : ∀ i : ι, 0 < μ i)
    (hb : ∀ i : ι, heatOpH C hk one_pos (b i) = μ i • b i)
    {t : ℝ} (ht : 0 < t) :
    ∑' i : ι, (μ i ^ t) * ⟪hodgeStarH C (b i), b i⟫_ℝ =
      ∫ x, formKernelTrace ((formHodgeStarCLMFormKernelOps o x).comp (formHeatKernel C t x x))
        ∂riemannianVolume 𝓘(ℝ, E) M := by
  let vol := riemannianVolume 𝓘(ℝ, E) M
  let _ : Countable ι := countable_eigenbasis b hk hμ_pos hb
  let F : ι → M → ℝ := fun i x ↦ (μ i ^ t) *
    alternatingFormInner (TangentSpace 𝓘(ℝ, E) x) (2 * k)
      (formHodgeStarCLMFormKernelOps o x ((eigenForm C hk (μ i) (b i)).1 x))
      ((eigenForm C hk (μ i) (b i)).1 x)
  have hF_int : ∀ i : ι, Integrable (F i) vol := fun i ↦
    (continuous_const.mul (continuous_hodgeStar_inner o
      (eigenForm C hk (μ i) (b i)))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hnorm_le : ∀ i : ι, ∫ x, ‖F i x‖ ∂vol ≤ μ i ^ t := fun i ↦ by
    let ψ := eigenForm C hk (μ i) (b i)
    have hpt : ∀ x : M, ‖F i x‖ ≤ (μ i ^ t) *
        (formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k) (ψ.1 x)) ^ 2 := fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (hμ_pos i) t)]
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_pos_of_pos (hμ_pos i) t).le
      have habs := abs_alternatingFormInner_le (2 * k) (formHodgeStarCLMFormKernelOps o x (ψ.1 x))
        (ψ.1 x)
      rw [formNorm_formHodgeStarCLM o x (ψ.1 x), ← sq] at habs
      exact habs
    have hdom_int : Integrable (fun x : M ↦ (μ i ^ t) *
        (formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k) (ψ.1 x)) ^ 2) vol :=
      (continuous_const.mul ((continuous_formNorm_of_isSmoothForm
        (ψ.isSmoothForm.of_le (by simp))).pow 2)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hmono := integral_mono (hF_int i).norm hdom_int hpt
    have heval : ∫ x, (μ i ^ t) *
        (formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k) (ψ.1 x)) ^ 2 ∂vol = μ i ^ t := by
      rw [integral_const_mul, ← norm_sq_smoothToSubspace C ψ,
        smoothToSubspace_eigenForm C hk (hμ_pos i).ne' (hb i), b.orthonormal.1 i, one_pow,
        mul_one]
    exact hmono.trans_eq heval
  have hF_sum : Summable fun i : ι ↦ ∫ x, ‖F i x‖ ∂vol :=
    Summable.of_nonneg_of_le (fun i ↦ integral_nonneg fun x ↦ norm_nonneg _) hnorm_le
      (summable_eigenval_rpow b hk hμ_pos hb ht)
  have hswap := MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum
  have hterm : ∀ i : ι, ∫ x, F i x ∂vol = (μ i ^ t) * ⟪hodgeStarH C (b i), b i⟫_ℝ := fun i ↦ by
    let ψ := eigenForm C hk (μ i) (b i)
    have h1 : ∀ x : M, alternatingFormInner (TangentSpace 𝓘(ℝ, E) x) (2 * k)
          (formHodgeStarCLMFormKernelOps o x (ψ.1 x)) (ψ.1 x) =
        alternatingFormInner (TangentSpace 𝓘(ℝ, E) x) (2 * k)
          ((SmoothForm.hodgeStar o (by omega : 2 * k + 2 * k = 4 * k) ψ).1 x) (ψ.1 x) :=
      fun x ↦ by rw [formHodgeStarCLM_apply_form_kernel_ops o x ψ.1,
        SmoothForm.coe_hodgeStar o (by omega) ψ]
    change ∫ x, (μ i ^ t) * alternatingFormInner (TangentSpace 𝓘(ℝ, E) x) (2 * k)
        (formHodgeStarCLMFormKernelOps o x (ψ.1 x)) (ψ.1 x) ∂vol =
      (μ i ^ t) * ⟪hodgeStarH C (b i), b i⟫_ℝ
    rw [integral_const_mul]
    congr 1
    simp_rw [h1]
    rw [← inner_smoothToSubspace C (SmoothForm.hodgeStar o (by omega) ψ) ψ,
      ← hodgeStarH_smoothToSubspace C ψ,
      smoothToSubspace_eigenForm C hk (hμ_pos i).ne' (hb i)]
  have hrhs : (fun x : M ↦ ∑' i : ι, F i x) =
      fun x : M ↦
        formKernelTrace ((formHodgeStarCLMFormKernelOps o x).comp (formHeatKernel C t x x)) :=
    funext fun x ↦ (hasSum_supertrace_heatKernel_diag b hk hμ_pos hb ht x).tsum_eq
  rw [hrhs] at hswap
  simp_rw [hterm] at hswap
  exact hswap

private theorem tsum_fiber_eq_sum_toFinset {ι α : Type*} (f : ι → ℝ) (g : ι → α) (ν : α)
    (hfin : {i : ι | g i = ν}.Finite) :
    ∑' j : g ⁻¹' {ν}, f j.1 = ∑ i ∈ hfin.toFinset, f i := by
  let _ : Fintype (g ⁻¹' {ν}) := hfin.fintype
  rw [tsum_fintype]
  exact Finset.sum_nbij (fun j : g ⁻¹' {ν} ↦ j.1)
    (fun j _ ↦ hfin.mem_toFinset.mpr j.2)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun i hi ↦ ⟨⟨i, hfin.mem_toFinset.mp hi⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

/-- **McKean–Singer formula**: for every `t > 0`, the integrated supertrace of the heat kernel
equals the middle-degree harmonic signature index `(harmonicSignatureIndex o _ : ℝ)`. -/
theorem harmonicSignatureIndex_eq_integral_supertrace (C : NormalFrameCover hdim o) (hk : 1 ≤ k)
    {t : ℝ} (ht : 0 < t) :
    (harmonicSignatureIndex o (by omega : 2 * k + 2 * k = 4 * k) : ℝ) =
      ∫ x, formKernelTrace ((formHodgeStarCLMFormKernelOps o x).comp (formHeatKernel C t x x))
        ∂riemannianVolume 𝓘(ℝ, E) M := by
  obtain ⟨s, b, μ, hμ_pos, hμ_le, hb⟩ := exists_heatOpH_eigenbasis C hk
  rw [← integral_supertrace_eq_tsum b hk hμ_pos hb ht]
  let g : s → ℝ := fun i ↦ (μ i ^ t) * ⟪hodgeStarH C (b i), b i⟫_ℝ
  have hg_sum : Summable g := by
    refine (summable_eigenval_rpow b hk hμ_pos hb ht).of_norm_bounded fun i ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (hμ_pos i) t)]
    have hcs : |⟪hodgeStarH C (b i), b i⟫_ℝ| ≤ 1 := by
      calc |⟪hodgeStarH C (b i), b i⟫_ℝ|
          ≤ ‖hodgeStarH C (b i)‖ * ‖b i‖ := abs_real_inner_le_norm _ _
        _ = ‖b i‖ * ‖b i‖ := by rw [norm_hodgeStarH]
        _ = 1 := by rw [b.orthonormal.1 i, mul_one]
    calc μ i ^ t * |⟪hodgeStarH C (b i), b i⟫_ℝ|
        ≤ μ i ^ t * 1 := mul_le_mul_of_nonneg_left hcs (Real.rpow_pos_of_pos (hμ_pos i) t).le
      _ = μ i ^ t := mul_one _
  have hfib : ∑' i : s, g i = ∑' ν : ℝ, ∑' j : μ ⁻¹' {ν}, g j.1 :=
    (hg_sum.hasSum.tsum_fiberwise μ).tsum_eq.symm
  rw [hfib]
  have hzero : ∀ ν : ℝ, ν ≠ 1 → ∑' j : μ ⁻¹' {ν}, g j.1 = 0 := fun ν hν1 ↦ by
    by_cases hν0 : 0 < ν
    · by_cases hlt : ν < 1
      · have hfin := finite_eigenval_fiber b hk hb hν0.ne'
        rw [tsum_fiber_eq_sum_toFinset g μ ν hfin]
        have heq : ∑ i ∈ hfin.toFinset, g i =
            ν ^ t * ∑ i ∈ hfin.toFinset, ⟪hodgeStarH C (b i), b i⟫_ℝ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hμi : μ i = ν := hfin.mem_toFinset.mp hi
          dsimp only [g]; rw [hμi]
        rw [heq, sum_fiber_lt_one_inner_hodgeStarH b hk hb hν0 hlt, mul_zero]
      · have hemp : IsEmpty (μ ⁻¹' {ν}) := ⟨fun ⟨i, hi⟩ ↦ by
          have hμi : μ i = ν := hi
          have hle : μ i ≤ 1 := hμ_le i
          have hgt : 1 < ν := lt_of_le_of_ne (not_lt.mp hlt) hν1.symm
          linarith⟩
        exact tsum_empty
    · have hemp : IsEmpty (μ ⁻¹' {ν}) := ⟨fun ⟨i, hi⟩ ↦ by
        have hμi : μ i = ν := hi
        have hpos : 0 < μ i := hμ_pos i
        have hle0 : ν ≤ 0 := not_lt.mp hν0
        linarith⟩
      exact tsum_empty
  rw [tsum_eq_single (1 : ℝ) hzero]
  have hfin1 := finite_eigenval_fiber b hk hb one_ne_zero
  rw [tsum_fiber_eq_sum_toFinset g μ 1 hfin1]
  have heq1 : ∑ i ∈ hfin1.toFinset, g i =
      ∑ i ∈ hfin1.toFinset, ⟪hodgeStarH C (b i), b i⟫_ℝ := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hμi : μ i = 1 := hfin1.mem_toFinset.mp hi
    dsimp only [g]; rw [hμi, Real.one_rpow, one_mul]
  rw [heq1, sum_fiber_one_inner_hodgeStarH b hk hb]

/-- **Hirzebruch Signature Theorem on self-modelled manifolds**: taking `t = 1 / (n + 1) → 0⁺` in
the McKean–Singer identity yields the integral of `hirzebruchLDensity`. -/
theorem signature_heat_proof_self (hk : 1 ≤ k) (hdim : Module.finrank ℝ E = 4 * k)
    (o : Manifold.Orientation 𝓘(ℝ, E) M (Fin (4 * k))) :
    (harmonicSignatureIndex o (by omega : 2 * k + 2 * k = 4 * k) : ℝ) =
      ∫ x, hirzebruchLDensity 𝓘(ℝ, E) M k hdim o x ∂riemannianVolume 𝓘(ℝ, E) M := by
  obtain ⟨C⟩ := exists_normalFrameCover hk hdim o
  obtain ⟨s, b, μ, hμ_pos, _, hb⟩ := exists_heatOpH_eigenbasis C hk
  let vol := riemannianVolume 𝓘(ℝ, E) M
  let _ : IsFiniteMeasure vol := isFiniteMeasure_riemannianVolume
  let N₀ : ℕ := 2 * k + 3
  let cdim : ℝ := Fintype.card (Set.powersetCard (Fin (4 * k)) (2 * k))
  obtain ⟨B₁, hB₁_nn, hB₁⟩ := exists_bound_hsNorm_heatKernelApprox_sub_parametrix C
    (N := N₀) (by omega) (by omega) zero_lt_one
  obtain ⟨B₂, hB₂_nn, hB₂⟩ :=
    exists_bound_abs_trace_hodgeStar_parametrix_diag_sub_hirzebruchLDensity C
      (N := N₀) (by omega)
  obtain ⟨B₀, hB₀_nn, hB₀⟩ := exists_bound_hsNorm_heatKernel C one_pos
  let Btot : ℝ := Real.sqrt cdim * B₁ + B₂
  have hBtot_nn : 0 ≤ Btot := by positivity
  have hdiff : ∀ t ∈ Set.Ioc (0 : ℝ) 1, ∀ x : M,
      |formKernelTrace ((formHodgeStarCLMFormKernelOps o x).comp (formHeatKernel C t x x)) -
        hirzebruchLDensity 𝓘(ℝ, E) M k hdim o x| ≤ Btot * t := fun t ht x ↦ by
    have htr_diff :
        formKernelTrace ((formHodgeStarCLMFormKernelOps o x).comp (formHeatKernel C t x x)) -
          formKernelTrace ((formHodgeStarCLMFormKernelOps o x).comp (parametrix C N₀ t x x)) =
        formKernelTrace ((formHodgeStarCLMFormKernelOps o x).comp
          (heatKernelApprox C N₀ t x x - parametrix C N₀ t x x)) := by
      change formKernelTrace ((formHodgeStarCLMFormKernelOps o x).comp
          (heatKernelApprox C N₀ t x x)) -
        formKernelTrace ((formHodgeStarCLMFormKernelOps o x).comp (parametrix C N₀ t x x)) = _
      rw [ContinuousLinearMap.comp_sub, formKernelTrace_sub]
    have h1 : |formKernelTrace ((formHodgeStarCLMFormKernelOps o x).comp (formHeatKernel C t x x)) -
        formKernelTrace ((formHodgeStarCLMFormKernelOps o x).comp (parametrix C N₀ t x x))| ≤
        Real.sqrt cdim * B₁ * t := by
      rw [htr_diff]
      have hle := abs_formKernelTrace_le ((formHodgeStarCLMFormKernelOps o x).comp
        (heatKernelApprox C N₀ t x x - parametrix C N₀ t x x))
      rw [finrank_extPow_eq_card C x, formKernelHSNorm_formHodgeStarCLM_comp] at hle
      have ht3 : t ^ 3 ≤ t := by
        have hsq : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
        nlinarith [ht.1]
      calc |formKernelTrace _|
          ≤ Real.sqrt cdim *
              formKernelHSNorm (heatKernelApprox C N₀ t x x - parametrix C N₀ t x x) := hle
        _ ≤ Real.sqrt cdim * (B₁ * t ^ 3) :=
            mul_le_mul_of_nonneg_left (hB₁ t ht x x) (Real.sqrt_nonneg _)
        _ ≤ Real.sqrt cdim * (B₁ * t) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht3 hB₁_nn) (Real.sqrt_nonneg _)
        _ = Real.sqrt cdim * B₁ * t := by ring
    have h2 := hB₂ t ht x
    have hsplit :
        formKernelTrace ((formHodgeStarCLMFormKernelOps o x).comp (formHeatKernel C t x x)) -
          hirzebruchLDensity 𝓘(ℝ, E) M k hdim o x =
        (formKernelTrace ((formHodgeStarCLMFormKernelOps o x).comp (formHeatKernel C t x x)) -
          formKernelTrace ((formHodgeStarCLMFormKernelOps o x).comp (parametrix C N₀ t x x))) +
        (formKernelTrace ((formHodgeStarCLMFormKernelOps o x).comp (parametrix C N₀ t x x)) -
          hirzebruchLDensity 𝓘(ℝ, E) M k hdim o x) := by ring
    rw [hsplit]
    calc |_| ≤
          |formKernelTrace ((formHodgeStarCLMFormKernelOps o x).comp (formHeatKernel C t x x)) -
              formKernelTrace ((formHodgeStarCLMFormKernelOps o x).comp (parametrix C N₀ t x x))| +
            |formKernelTrace ((formHodgeStarCLMFormKernelOps o x).comp (parametrix C N₀ t x x)) -
              hirzebruchLDensity 𝓘(ℝ, E) M k hdim o x| := abs_add_le _ _
      _ ≤ Real.sqrt cdim * B₁ * t + B₂ * t := add_le_add h1 h2
      _ = Btot * t := by dsimp only [Btot]; ring
  let tSeq : ℕ → ℝ := fun n ↦ (1 : ℝ) / ((n : ℝ) + 1)
  have htSeq_pos : ∀ n : ℕ, 0 < tSeq n := fun n ↦ div_pos one_pos (by positivity)
  have htSeq_le : ∀ n : ℕ, tSeq n ≤ 1 := fun n ↦
    div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
  have htSeq_tendsto : Tendsto tSeq atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let F : ℕ → M → ℝ := fun n x ↦
    formKernelTrace ((formHodgeStarCLMFormKernelOps o x).comp (formHeatKernel C (tSeq n) x x))
  have hF_meas : ∀ᶠ n in atTop, AEStronglyMeasurable (F n) vol :=
    Eventually.of_forall fun n ↦ aestronglyMeasurable_supertrace_diag b hk hμ_pos hb (htSeq_pos n)
  have hF_bound : ∃ K : ℝ, ∀ᶠ n in atTop, ∀ᵐ x ∂vol, ‖F n x‖ ≤ K := by
    refine ⟨Real.sqrt cdim * B₀ + 2 * Btot, Eventually.of_forall fun n ↦ ae_of_all _ fun x ↦ ?_⟩
    rw [Real.norm_eq_abs]
    have h1 :
        |formKernelTrace ((formHodgeStarCLMFormKernelOps o x).comp (formHeatKernel C 1 x x))| ≤
        Real.sqrt cdim * B₀ := by
      have htr := abs_formKernelTrace_le
        ((formHodgeStarCLMFormKernelOps o x).comp (formHeatKernel C 1 x x))
      rw [finrank_extPow_eq_card C x, formKernelHSNorm_formHodgeStarCLM_comp] at htr
      exact htr.trans (mul_le_mul_of_nonneg_left (hB₀ x x) (Real.sqrt_nonneg _))
    have hd0 := hdiff 1 ⟨zero_lt_one, le_rfl⟩ x
    rw [mul_one] at hd0
    have hdn := hdiff (tSeq n) ⟨htSeq_pos n, htSeq_le n⟩ x
    have hdn_le : |F n x - hirzebruchLDensity 𝓘(ℝ, E) M k hdim o x| ≤ Btot := by
      calc |F n x - hirzebruchLDensity 𝓘(ℝ, E) M k hdim o x| ≤ Btot * tSeq n := hdn
        _ ≤ Btot * 1 := mul_le_mul_of_nonneg_left (htSeq_le n) hBtot_nn
        _ = Btot := mul_one _
    have h1' := abs_le.mp h1
    have hd0' := abs_le.mp hd0
    have hdn' := abs_le.mp hdn_le
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hF_lim : ∀ᵐ x ∂vol,
      Tendsto (fun n ↦ F n x) atTop (𝓝 (hirzebruchLDensity 𝓘(ℝ, E) M k hdim o x)) :=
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
      fun _ ↦ (harmonicSignatureIndex o (by omega : 2 * k + 2 * k = 4 * k) : ℝ) :=
    funext fun n ↦ (harmonicSignatureIndex_eq_integral_supertrace C hk (htSeq_pos n)).symm
  rw [hconst] at htend
  exact tendsto_nhds_unique tendsto_const_nhds htend

end SelfModelProof

/-! ### 3. General Hirzebruch Signature Theorem -/

/-- **Hirzebruch Signature Theorem (Atiyah–Singer III, Theorem 6.6)**:
on a closed oriented smooth Riemannian manifold `(M, g, o)` of dimension `4 * k` (`1 ≤ k`), the
middle-degree harmonic signature index `harmonicSignatureIndex o _` equals the integral of the
Hirzebruch `L`-genus density `hirzebruchLDensity I M k hdim o` against `riemannianVolume I M`. -/
theorem signature_heat_proof
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [BoundarylessManifold I M]
    [T2Space M] [MeasurableSpace M] [BorelSpace M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {k : ℕ} (hk : 1 ≤ k) (hdim : Module.finrank ℝ E = 4 * k)
    (o : Manifold.Orientation I M (Fin (4 * k))) :
    (harmonicSignatureIndex o (by omega : 2 * k + 2 * k = 4 * k) : ℝ) =
      ∫ x, hirzebruchLDensity I M k hdim o x ∂riemannianVolume I M :=
  hirzebruch_signature_of_modelWithCornersSelf hdim o fun _ _ _ _ _ _ _ _ _ _ _ _ oN ↦
    signature_heat_proof_self hk hdim oN

end TauCeti
