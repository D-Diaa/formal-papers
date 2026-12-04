/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.BochnerIdentity
public import PaperLib.Analysis.PolyhedralSteklovRegularity.SmoothRobinRegularity

import Mathlib.Analysis.InnerProductSpace.Trace
import TauCeti.Analysis.InnerProductSpace.Laplacian.Trace
import TauCeti.Analysis.Sobolev.LipschitzDomain.Wkp.Density
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import TauCeti.Analysis.Sobolev.Wkp.Laplacian
import TauCeti.Topology.Algebra.Module.Trace

/-!
# Uniform Bochner–Reilly `H^2` A Priori Estimate on Smooth Convex Domains

For any smooth bounded convex domain `Ω₀ = {ψ < 0}` with `B(0, r) ⊆ Ω₀ ⊆ B(0, R)`, any Robin
parameter `σ : ℝ`, and any `W^{3,2}(Ω₀)` solution `U₀` of the shifted Robin problem
`-Δ u₀ + Λ u₀ = F_dom` in `Ω₀`, `∂_ν u₀ = σ u₀` on `∂Ω₀`, this module transfers the combined
Bochner–Reilly boundary identity from `𝓓(⊤, ℝ)` to `W^{3,2}(Ω₀)` by density, combines it with
the nonnegativity of the second fundamental form on convex boundaries
(`inner_fderiv_smoothOutwardNormal_nonneg` and `trace_fderiv_smoothOutwardNormal_nonneg`) and the
uniform radial trace inequality (`norm_frontierTrace_sq_le_of_isSmoothConvexDomain`), and derives
the universal `H^2` bound

`‖D² u₀‖² ≤ 2 ‖Λ u₀ - F_dom‖² + C(d, r, R) (1 + max σ 0)² ‖∇ u₀‖²`

with constant `bochnerReillyConst E r R` completely independent of the boundary curvature.

## Main declarations

* `TauCeti.bochnerReillyConst`: universal `H^2` constant `(4/r) (d + 4 R² / r)`.
* `TauCeti.IsSmoothConvexDomain.norm_hessian_sq_le_of_robin_w32`: uniform Bochner–Reilly `H^2`
  a priori bound for `W^{3,2}` solutions of the shifted Robin problem on smooth convex domains.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter TopologicalSpace ContinuousLinearMap Module
open scoped Topology ContDiff InnerProductSpace NNReal ENNReal Distributions Gradient Laplacian

namespace TauCeti
open PaperLib

/-! ### Section 1: Universal Bochner–Reilly constant -/

section BochnerReillyConst

/-- Universal Bochner–Reilly `H^2` constant `(4/r) (d + 4 R² / r)` for smooth convex domains
satisfying `B(0, r) ⊆ Ω₀ ⊆ B(0, R)`. -/
def bochnerReillyConst (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (r R : ℝ) : ℝ :=
  (4 / r) * ((finrank ℝ (WithLp 2 (ℝ × E)) : ℝ) + 4 * R ^ 2 / r)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

@[simp]
theorem bochnerReillyConst_def (r R : ℝ) :
    bochnerReillyConst E r R =
      (4 / r) * ((finrank ℝ (WithLp 2 (ℝ × E)) : ℝ) + 4 * R ^ 2 / r) := rfl

/-- Positivity of `bochnerReillyConst E r R` whenever `0 < r` and `0 < R`. -/
theorem bochnerReillyConst_pos {r R : ℝ} (hr : 0 < r) (hR : 0 < R) :
    0 < bochnerReillyConst E r R := by
  rw [bochnerReillyConst_def]
  have hdim : (0 : ℝ) ≤ (finrank ℝ (WithLp 2 (ℝ × E)) : ℝ) := Nat.cast_nonneg _
  positivity

end BochnerReillyConst

/-! ### Section 2: `W^{3,2}` Bochner–Reilly boundary identity by density -/

section WkpBochnerReilly

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Pointwise Bochner–Reilly boundary integrand for `U ∈ W^{3,2}(Ω₀)` and normal `ν_ext`. -/
private def bochnerReillyBdryIntegrand
    {Ω₀ : Opens (WithLp 2 (ℝ × E))} {ψ : WithLp 2 (ℝ × E) → ℝ} {r R : ℝ}
    (h : IsSmoothConvexDomain Ω₀ ψ r R) {L : ℝ≥0}
    (hΩ₀ : (Ω₀ : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L) (σ : ℝ)
    (ν_ext : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)) (U : Wkp volume Ω₀ 2 3)
    (x : WithLp 2 (ℝ × E)) : ℝ :=
  let b := stdOrthonormalBasis ℝ (WithLp 2 (ℝ × E))
  let Tr := W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ₀ h.isBounded
  let f_tr := ∑ i, ⟪ν_ext x, b i⟫_ℝ * Tr (wkpPartial1L (b i) (Wkp.lowerOrder 2 U)) x
  let gT_tr := ∑ i, (Tr (wkpPartial1L (b i) (Wkp.lowerOrder 2 U)) x -
    f_tr * ⟪ν_ext x, b i⟫_ℝ) • b i
  ⟪gT_tr, fderiv ℝ ν_ext x gT_tr⟫_ℝ +
    f_tr ^ 2 * LinearMap.trace ℝ (WithLp 2 (ℝ × E))
      (fderiv ℝ ν_ext x : WithLp 2 (ℝ × E) →ₗ[ℝ] WithLp 2 (ℝ × E)) -
    2 * σ * ‖gT_tr‖ ^ 2 +
    2 * (f_tr - σ * Tr (Wkp.firstOrder 2 U) x) *
      ((∑ i, Tr (wkpPartial2L (b i) (b i) U) x) -
        (∑ i, ∑ j, ⟪ν_ext x, b i⟫_ℝ * ⟪ν_ext x, b j⟫_ℝ *
          Tr (wkpPartial2L (b i) (b j) U) x) -
        f_tr * LinearMap.trace ℝ (WithLp 2 (ℝ × E))
          (fderiv ℝ ν_ext x : WithLp 2 (ℝ × E) →ₗ[ℝ] WithLp 2 (ℝ × E)))

/-- `L^∞` membership of `x ↦ tr(Dν_ext x)` on the frontier of a bounded smooth domain. -/
private theorem memLp_top_frontier_trace_fderiv
    {Ω₀ : Opens (WithLp 2 (ℝ × E))}
    (hb : Bornology.IsBounded (Ω₀ : Set (WithLp 2 (ℝ × E))))
    {ν_ext : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)} (hν_cd : ContDiff ℝ ∞ ν_ext) :
    MemLp (fun x ↦ LinearMap.trace ℝ (WithLp 2 (ℝ × E))
      (fderiv ℝ ν_ext x : WithLp 2 (ℝ × E) →ₗ[ℝ] WithLp 2 (ℝ × E))) ∞
      ((μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
        (frontier (Ω₀ : Set (WithLp 2 (ℝ × E))))) :=
  memLp_top_frontier_of_continuous hb (by
    simp_rw [LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℝ (WithLp 2 (ℝ × E)))]
    exact continuous_finsetSum _ fun i _ ↦
      continuous_const.inner ((hν_cd.continuous_fderiv (by simp)).clm_apply continuous_const))

/-- Auxiliary interior and normal-derivative CLMs `(trHL, tr1L, fL)` for the Bochner–Reilly
identity. -/
private theorem exists_bochner_reilly_tr_and_f_clms
    {Ω₀ : Opens (WithLp 2 (ℝ × E))} {ψ : WithLp 2 (ℝ × E) → ℝ} {r R : ℝ}
    (h : IsSmoothConvexDomain Ω₀ ψ r R) {L : ℝ≥0}
    (hΩ₀ : (Ω₀ : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    {ν_ext : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)} (hν_cd : ContDiff ℝ ∞ ν_ext) :
    let b := stdOrthonormalBasis ℝ (WithLp 2 (ℝ × E))
    let Tr := W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ₀ h.isBounded
    let μ := volume.restrict (Ω₀ : Set (WithLp 2 (ℝ × E)))
    let σm := (μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
      (frontier (Ω₀ : Set (WithLp 2 (ℝ × E))))
    ∃ (trHL : Wkp volume Ω₀ 2 3 →L[ℝ] Lp ℝ 2 μ)
      (tr1L : Fin (finrank ℝ (WithLp 2 (ℝ × E))) →
        Wkp volume Ω₀ 2 3 →L[ℝ] Lp ℝ 2 σm)
      (fL : Wkp volume Ω₀ 2 3 →L[ℝ] Lp ℝ 2 σm),
      (∀ W, (trHL W : WithLp 2 (ℝ × E) → ℝ) =ᵐ[μ]
        fun x ↦ LinearMap.trace ℝ (WithLp 2 (ℝ × E))
          (Wkp.iteratedGradient 1 (Wkp.lowerOrder 2 W) x :
            WithLp 2 (ℝ × E) →ₗ[ℝ] WithLp 2 (ℝ × E))) ∧
      (∀ W i, tr1L i W = Tr (wkpPartial1L (b i) (Wkp.lowerOrder 2 W))) ∧
      (∀ W, (fL W : WithLp 2 (ℝ × E) → ℝ) =ᵐ[σm]
        fun x ↦ ∑ i, ⟪ν_ext x, b i⟫_ℝ *
          Tr (wkpPartial1L (b i) (Wkp.lowerOrder 2 W)) x) := by
  intro b Tr μ σm
  have hν_mem : ∀ i, MemLp (fun x ↦ ⟪ν_ext x, b i⟫_ℝ) ∞ σm := fun i ↦
    memLp_top_frontier_of_continuous h.isBounded (hν_cd.continuous.inner continuous_const)
  let trHL : Wkp volume Ω₀ 2 3 →L[ℝ] Lp ℝ 2 μ :=
    ((traceCLM ℝ (WithLp 2 (ℝ × E))).compLpL 2 μ).comp
      ((Wkp.iteratedGradientL 1).comp (Wkp.lowerOrderL 2))
  let tr1L : Fin (finrank ℝ (WithLp 2 (ℝ × E))) →
      Wkp volume Ω₀ 2 3 →L[ℝ] Lp ℝ 2 σm :=
    fun i ↦ Tr.comp ((wkpPartial1L (b i)).comp (Wkp.lowerOrderL 2))
  let fL : Wkp volume Ω₀ 2 3 →L[ℝ] Lp ℝ 2 σm :=
    ∑ i, (mulL2BoundL (hν_mem i)).comp (tr1L i)
  have htr1_eq : ∀ W i, tr1L i W = Tr (wkpPartial1L (b i) (Wkp.lowerOrder 2 W)) := fun W i ↦ by
    dsimp only [tr1L]; simp only [ContinuousLinearMap.comp_apply]; rw [Wkp.lowerOrderL_apply]
  have htrH_ae : ∀ W, (trHL W : WithLp 2 (ℝ × E) → ℝ) =ᵐ[μ]
      fun x ↦ LinearMap.trace ℝ (WithLp 2 (ℝ × E))
        (Wkp.iteratedGradient 1 (Wkp.lowerOrder 2 W) x :
          WithLp 2 (ℝ × E) →ₗ[ℝ] WithLp 2 (ℝ × E)) := fun W ↦ by
    have heq : trHL W = (traceCLM ℝ (WithLp 2 (ℝ × E))).compLpL 2 μ
        (Wkp.iteratedGradient 1 (Wkp.lowerOrder 2 W)) := by
      dsimp only [trHL]
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        Wkp.lowerOrderL_apply, Wkp.iteratedGradientL_apply]
    refine (EventuallyEq.of_eq (congrArg (fun g : Lp ℝ 2 μ ↦ (g : WithLp 2 (ℝ × E) → ℝ))
      heq)).trans ?_
    exact ((traceCLM ℝ (WithLp 2 (ℝ × E))).coeFn_compLpL _).mono fun x hx ↦ by
      simpa only [traceCLM_apply] using hx
  have hfL_ae : ∀ W, (fL W : WithLp 2 (ℝ × E) → ℝ) =ᵐ[σm]
      fun x ↦ ∑ i, ⟪ν_ext x, b i⟫_ℝ *
        Tr (wkpPartial1L (b i) (Wkp.lowerOrder 2 W)) x := fun W ↦ by
    have hf_eq : fL W = ∑ i, mulL2BoundL (hν_mem i) (tr1L i W) := by
      dsimp only [fL]; rw [sum_apply]
      exact Finset.sum_congr rfl fun i _ ↦ rfl
    refine (EventuallyEq.of_eq (congrArg
      (fun g : Lp ℝ 2 σm ↦ (g : WithLp 2 (ℝ × E) → ℝ)) hf_eq)).trans ?_
    filter_upwards [coeFn_finset_sum_lp Finset.univ fun i ↦ mulL2BoundL (hν_mem i) (tr1L i W),
      ae_all_iff.2 fun i ↦ mulL2BoundL_ae (hν_mem i) (tr1L i W)] with x h1 h2
    exact h1.trans (Finset.sum_congr rfl fun i _ ↦ (h2 i).trans (by rw [htr1_eq]))
  exact ⟨trHL, tr1L, fL, htrH_ae, htr1_eq, hfL_ae⟩

/-- Pointwise a.e. formula for `A - mulL2BoundL hw B` with opaque `Lp` arguments. -/
private lemma coeFn_sub_mulL2BoundL_ae {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {w : α → ℝ} (hw : MemLp w ∞ μ) (A B : Lp ℝ 2 μ) {f g : α → ℝ}
    (hA : (A : α → ℝ) =ᵐ[μ] f) (hB : (B : α → ℝ) =ᵐ[μ] g) :
    ((A - mulL2BoundL hw B : Lp ℝ 2 μ) : α → ℝ) =ᵐ[μ] fun x ↦ f x - g x * w x := by
  filter_upwards [Lp.coeFn_sub A (mulL2BoundL hw B), mulL2BoundL_ae hw B, hA, hB]
    with x h1 h2 h3 h4
  rw [h1, Pi.sub_apply, h2, h3, h4, mul_comm]

/-- Pointwise a.e. formula for `A - c • B` with opaque `Lp` arguments. -/
private lemma coeFn_sub_smul_ae {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (A B : Lp ℝ 2 μ) (c : ℝ) {f : α → ℝ} (hA : (A : α → ℝ) =ᵐ[μ] f) :
    ((A - c • B : Lp ℝ 2 μ) : α → ℝ) =ᵐ[μ] fun x ↦ f x - c * B x := by
  filter_upwards [Lp.coeFn_sub A (c • B), Lp.coeFn_smul c B, hA] with x h1 h2 h3
  rw [h1, Pi.sub_apply, h2, Pi.smul_apply, smul_eq_mul, h3]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Quadratic form of a linear operator `A` expanded in an orthonormal basis `b`. -/
private lemma sum_mul_sum_inner_eq_inner_clm {X ι : Type*} [Fintype ι]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (b : OrthonormalBasis ι ℝ X) (A : X →L[ℝ] X) (c : ι → ℝ) :
    (∑ i, c i * ∑ j, ⟪b i, A (b j)⟫_ℝ * c j) =
      ⟪∑ i, c i • b i, A (∑ j, c j • b j)⟫_ℝ := by
  rw [sum_inner, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, inner_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, real_inner_smul_left, real_inner_smul_right]
  ring

/-- Pointwise a.e. formula for `A - B` in `L²(μ)` with opaque `Lp` arguments. -/
private lemma coeFn_sub_ae {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (A B : Lp ℝ 2 μ) {f g : α → ℝ}
    (hA : (A : α → ℝ) =ᵐ[μ] f) (hB : (B : α → ℝ) =ᵐ[μ] g) :
    ((A - B : Lp ℝ 2 μ) : α → ℝ) =ᵐ[μ] fun x ↦ f x - g x := by
  filter_upwards [Lp.coeFn_sub A B, hA, hB] with x h1 h2 h3
  rw [h1, Pi.sub_apply, h2, h3]

/-- Norm squared of any `L²` function equals the integral of its pointwise norm squared. -/
private lemma lp_norm_sq_eq_integral_norm_sq {α F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup F] (f : Lp F 2 μ) :
    ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  have hn : MemLp (fun x ↦ ‖f x‖) 2 μ := (Lp.memLp f).norm
  have hnorm_eq : ‖f‖ = ‖hn.toLp (fun x ↦ ‖f x‖)‖ := by
    rw [Lp.norm_def, Lp.norm_toLp, eLpNorm_norm (f := (f : α → F))]
    exact Lp.aestronglyMeasurable f
  rw [hnorm_eq, ← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hn.coeFn_toLp] with x hx
  rw [hx, RCLike.inner_apply, conj_trivial, sq]

/-- Upper bound `‖f‖² ≤ ∫ g` from a pointwise a.e. domination `‖f x‖² ≤ g x`. -/
private lemma lp_norm_sq_le_integral_of_ae_le {α F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup F] (f : Lp F 2 μ) {g : α → ℝ} (hg : Integrable g μ)
    (hle : ∀ᵐ x ∂μ, ‖f x‖ ^ 2 ≤ g x) :
    ‖f‖ ^ 2 ≤ ∫ x, g x ∂μ := by
  rw [lp_norm_sq_eq_integral_norm_sq]
  exact integral_mono_ae
    ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).1 (Lp.memLp f)) hg hle

/-- If `v = f - g` a.e. in `L²(μ)` and `∫ f v = ∫ g v`, then `f = g` a.e. -/
private lemma ae_eq_of_sub_eq_zero_lp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (v : Lp ℝ 2 μ) {f g : α → ℝ} (hv : (v : α → ℝ) =ᵐ[μ] fun x ↦ f x - g x)
    (hf : Integrable (fun x ↦ f x * v x) μ) (hg : Integrable (fun x ↦ g x * v x) μ)
    (heq : ∫ x, f x * v x ∂μ = ∫ x, g x * v x ∂μ) :
    f =ᵐ[μ] g := by
  have hsq : ∫ x, (v x) ^ 2 ∂μ = 0 := by
    have hsub : ∫ x, (f x * v x - g x * v x) ∂μ = 0 := by
      rw [integral_sub hf hg, sub_eq_zero]; exact heq
    refine (integral_congr_ae ?_).trans hsub
    filter_upwards [hv] with x hx
    rw [sq, hx]; ring
  have hnorm0 : ‖v‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact (integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
      rw [RCLike.inner_apply, conj_trivial, sq])).trans hsq
  have hv0 : v = 0 := norm_eq_zero.1 (sq_eq_zero_iff.1 hnorm0)
  filter_upwards [hv, (by rw [hv0]; exact Lp.coeFn_zero ℝ 2 μ : (v : α → ℝ) =ᵐ[μ] 0)]
    with x h1 h2
  exact sub_eq_zero.1 (h1.symm.trans h2)

/-- Auxiliary boundary CLMs `(gTL, wL, qL)` constructed from opaque `tr1L` and `fL`. -/
private theorem exists_bochner_reilly_g_w_q_clms
    {Ω₀ : Opens (WithLp 2 (ℝ × E))} {ψ : WithLp 2 (ℝ × E) → ℝ} {r R : ℝ}
    (h : IsSmoothConvexDomain Ω₀ ψ r R) {L : ℝ≥0}
    (hΩ₀ : (Ω₀ : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L) (σ : ℝ)
    {ν_ext : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)} (hν_cd : ContDiff ℝ ∞ ν_ext)
    (tr1L : Fin (finrank ℝ (WithLp 2 (ℝ × E))) → Wkp volume Ω₀ 2 3 →L[ℝ]
      Lp ℝ 2 ((μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
        (frontier (Ω₀ : Set (WithLp 2 (ℝ × E))))))
    (fL : Wkp volume Ω₀ 2 3 →L[ℝ]
      Lp ℝ 2 ((μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
        (frontier (Ω₀ : Set (WithLp 2 (ℝ × E))))))
    (htr1_eq : ∀ W i, tr1L i W =
      W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ₀ h.isBounded
        (wkpPartial1L (stdOrthonormalBasis ℝ (WithLp 2 (ℝ × E)) i) (Wkp.lowerOrder 2 W)))
    (hfL_ae : ∀ W, (fL W : WithLp 2 (ℝ × E) → ℝ)
      =ᵐ[(μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
        (frontier (Ω₀ : Set (WithLp 2 (ℝ × E))))]
      fun x ↦ ∑ i, ⟪ν_ext x, stdOrthonormalBasis ℝ (WithLp 2 (ℝ × E)) i⟫_ℝ *
        W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ₀ h.isBounded
          (wkpPartial1L (stdOrthonormalBasis ℝ (WithLp 2 (ℝ × E)) i) (Wkp.lowerOrder 2 W)) x) :
    let b := stdOrthonormalBasis ℝ (WithLp 2 (ℝ × E))
    let Tr := W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ₀ h.isBounded
    let σm := (μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
      (frontier (Ω₀ : Set (WithLp 2 (ℝ × E))))
    ∃ (gTL : Fin (finrank ℝ (WithLp 2 (ℝ × E))) →
        Wkp volume Ω₀ 2 3 →L[ℝ] Lp ℝ 2 σm)
      (wL : Wkp volume Ω₀ 2 3 →L[ℝ] Lp ℝ 2 σm)
      (qL : Wkp volume Ω₀ 2 3 →L[ℝ] Lp ℝ 2 σm),
      (∀ W i, (gTL i W : WithLp 2 (ℝ × E) → ℝ) =ᵐ[σm]
        fun x ↦ Tr (wkpPartial1L (b i) (Wkp.lowerOrder 2 W)) x -
          (∑ k, ⟪ν_ext x, b k⟫_ℝ * Tr (wkpPartial1L (b k) (Wkp.lowerOrder 2 W)) x) *
            ⟪ν_ext x, b i⟫_ℝ) ∧
      (∀ W, (wL W : WithLp 2 (ℝ × E) → ℝ) =ᵐ[σm]
        fun x ↦ (∑ k, ⟪ν_ext x, b k⟫_ℝ *
          Tr (wkpPartial1L (b k) (Wkp.lowerOrder 2 W)) x) -
          σ * Tr (Wkp.firstOrder 2 W) x) ∧
      (∀ W, (qL W : WithLp 2 (ℝ × E) → ℝ) =ᵐ[σm]
        fun x ↦ (∑ i, Tr (wkpPartial2L (b i) (b i) W) x) -
          (∑ i, ∑ j, ⟪ν_ext x, b i⟫_ℝ * ⟪ν_ext x, b j⟫_ℝ *
            Tr (wkpPartial2L (b i) (b j) W) x) -
          LinearMap.trace ℝ (WithLp 2 (ℝ × E))
            (fderiv ℝ ν_ext x : WithLp 2 (ℝ × E) →ₗ[ℝ] WithLp 2 (ℝ × E)) *
            (∑ k, ⟪ν_ext x, b k⟫_ℝ * Tr (wkpPartial1L (b k) (Wkp.lowerOrder 2 W)) x)) := by
  intro b Tr σm
  have hν_mem : ∀ i, MemLp (fun x ↦ ⟪ν_ext x, b i⟫_ℝ) ∞ σm := fun i ↦
    memLp_top_frontier_of_continuous h.isBounded (hν_cd.continuous.inner continuous_const)
  have hν2_mem : ∀ i j,
      MemLp (fun x ↦ ⟪ν_ext x, b i⟫_ℝ * ⟪ν_ext x, b j⟫_ℝ) ∞ σm := fun i j ↦
    memLp_top_frontier_of_continuous h.isBounded
      ((hν_cd.continuous.inner continuous_const).mul (hν_cd.continuous.inner continuous_const))
  have htrν_mem := memLp_top_frontier_trace_fderiv h.isBounded hν_cd
  let gTL : Fin (finrank ℝ (WithLp 2 (ℝ × E))) →
      Wkp volume Ω₀ 2 3 →L[ℝ] Lp ℝ 2 σm :=
    fun i ↦ tr1L i - (mulL2BoundL (hν_mem i)).comp fL
  let wL : Wkp volume Ω₀ 2 3 →L[ℝ] Lp ℝ 2 σm :=
    fL - σ • (Tr.comp (Wkp.firstOrderL 2))
  let trH_bdryL : Wkp volume Ω₀ 2 3 →L[ℝ] Lp ℝ 2 σm :=
    ∑ i, Tr.comp (wkpPartial2L (b i) (b i))
  let Hnn_bdryL : Wkp volume Ω₀ 2 3 →L[ℝ] Lp ℝ 2 σm :=
    ∑ i, ∑ j, (mulL2BoundL (hν2_mem i j)).comp (Tr.comp (wkpPartial2L (b i) (b j)))
  let qL : Wkp volume Ω₀ 2 3 →L[ℝ] Lp ℝ 2 σm :=
    trH_bdryL - Hnn_bdryL - (mulL2BoundL htrν_mem).comp fL
  have hgTL_ae : ∀ W i, (gTL i W : WithLp 2 (ℝ × E) → ℝ) =ᵐ[σm]
      fun x ↦ Tr (wkpPartial1L (b i) (Wkp.lowerOrder 2 W)) x -
        (∑ k, ⟪ν_ext x, b k⟫_ℝ * Tr (wkpPartial1L (b k) (Wkp.lowerOrder 2 W)) x) *
          ⟪ν_ext x, b i⟫_ℝ := fun W i ↦ by
    have hg_eq : gTL i W = tr1L i W - mulL2BoundL (hν_mem i) (fL W) := by
      dsimp only [gTL]
      simp only [sub_apply, ContinuousLinearMap.comp_apply]
    have htr1_ae : (tr1L i W : WithLp 2 (ℝ × E) → ℝ) =ᵐ[σm]
        (Tr (wkpPartial1L (b i) (Wkp.lowerOrder 2 W)) : WithLp 2 (ℝ × E) → ℝ) :=
      EventuallyEq.of_eq (congrArg (fun g : Lp ℝ 2 σm ↦ (g : WithLp 2 (ℝ × E) → ℝ))
        (htr1_eq W i))
    exact (EventuallyEq.of_eq (congrArg
      (fun g : Lp ℝ 2 σm ↦ (g : WithLp 2 (ℝ × E) → ℝ)) hg_eq)).trans
      (coeFn_sub_mulL2BoundL_ae (hν_mem i) (tr1L i W) (fL W) htr1_ae (hfL_ae W))
  have hwL_ae : ∀ W, (wL W : WithLp 2 (ℝ × E) → ℝ) =ᵐ[σm]
      fun x ↦ (∑ k, ⟪ν_ext x, b k⟫_ℝ * Tr (wkpPartial1L (b k) (Wkp.lowerOrder 2 W)) x) -
        σ * Tr (Wkp.firstOrder 2 W) x := fun W ↦ by
    have hw_eq : wL W = fL W - σ • Tr (Wkp.firstOrder 2 W) := by
      dsimp only [wL]
      simp only [sub_apply, smul_apply, ContinuousLinearMap.comp_apply]
      rw [Wkp.firstOrderL_apply]
    exact (EventuallyEq.of_eq (congrArg
      (fun g : Lp ℝ 2 σm ↦ (g : WithLp 2 (ℝ × E) → ℝ)) hw_eq)).trans
      (coeFn_sub_smul_ae (fL W) (Tr (Wkp.firstOrder 2 W)) σ (hfL_ae W))
  have hqL_ae : ∀ W, (qL W : WithLp 2 (ℝ × E) → ℝ) =ᵐ[σm]
      fun x ↦ (∑ i, Tr (wkpPartial2L (b i) (b i) W) x) -
        (∑ i, ∑ j, ⟪ν_ext x, b i⟫_ℝ * ⟪ν_ext x, b j⟫_ℝ *
          Tr (wkpPartial2L (b i) (b j) W) x) -
        LinearMap.trace ℝ (WithLp 2 (ℝ × E))
          (fderiv ℝ ν_ext x : WithLp 2 (ℝ × E) →ₗ[ℝ] WithLp 2 (ℝ × E)) *
          (∑ k, ⟪ν_ext x, b k⟫_ℝ *
            Tr (wkpPartial1L (b k) (Wkp.lowerOrder 2 W)) x) := fun W ↦ by
    have htrH_eq : trH_bdryL W = ∑ i, Tr (wkpPartial2L (b i) (b i) W) := by
      dsimp only [trH_bdryL]; rw [sum_apply]
      exact Finset.sum_congr rfl fun i _ ↦ rfl
    have hHnn_eq : Hnn_bdryL W =
        ∑ i, ∑ j, mulL2BoundL (hν2_mem i j) (Tr (wkpPartial2L (b i) (b j) W)) := by
      dsimp only [Hnn_bdryL]; rw [sum_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [sum_apply]
      exact Finset.sum_congr rfl fun j _ ↦ rfl
    have htrH_b_ae : (trH_bdryL W : WithLp 2 (ℝ × E) → ℝ) =ᵐ[σm]
        fun x ↦ ∑ i, Tr (wkpPartial2L (b i) (b i) W) x :=
      (EventuallyEq.of_eq (congrArg (fun g : Lp ℝ 2 σm ↦ (g : WithLp 2 (ℝ × E) → ℝ))
        htrH_eq)).trans (coeFn_finset_sum_lp Finset.univ _)
    have hHnn_b_ae : (Hnn_bdryL W : WithLp 2 (ℝ × E) → ℝ) =ᵐ[σm]
        fun x ↦ ∑ i, ∑ j, ⟪ν_ext x, b i⟫_ℝ * ⟪ν_ext x, b j⟫_ℝ *
          Tr (wkpPartial2L (b i) (b j) W) x := by
      refine (EventuallyEq.of_eq (congrArg
        (fun g : Lp ℝ 2 σm ↦ (g : WithLp 2 (ℝ × E) → ℝ)) hHnn_eq)).trans ?_
      filter_upwards [coeFn_finset_sum_lp Finset.univ fun i ↦
          ∑ j, mulL2BoundL (hν2_mem i j) (Tr (wkpPartial2L (b i) (b j) W)),
        ae_all_iff.2 fun i ↦ coeFn_finset_sum_lp Finset.univ fun j ↦
          mulL2BoundL (hν2_mem i j) (Tr (wkpPartial2L (b i) (b j) W)),
        ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦
          mulL2BoundL_ae (hν2_mem i j) (Tr (wkpPartial2L (b i) (b j) W))] with x h1 h2 h3
      exact h1.trans (Finset.sum_congr rfl fun i _ ↦
        (h2 i).trans (Finset.sum_congr rfl fun j _ ↦ h3 i j))
    have hdiff_ae := coeFn_sub_ae (trH_bdryL W) (Hnn_bdryL W) htrH_b_ae hHnn_b_ae
    have hq_eq : qL W = (trH_bdryL W - Hnn_bdryL W) - mulL2BoundL htrν_mem (fL W) := by
      dsimp only [qL]
      simp only [sub_apply, ContinuousLinearMap.comp_apply]
    exact (EventuallyEq.of_eq (congrArg
      (fun g : Lp ℝ 2 σm ↦ (g : WithLp 2 (ℝ × E) → ℝ)) hq_eq)).trans
      ((coeFn_sub_mulL2BoundL_ae htrν_mem (trH_bdryL W - Hnn_bdryL W) (fL W)
        hdiff_ae (hfL_ae W)).mono fun x hx ↦ hx.trans (congrArg _ (mul_comm _ _)))
  exact ⟨gTL, wL, qL, hgTL_ae, hwL_ae, hqL_ae⟩

/-- Curvature-weighted boundary CLMs `(DgTL, trfL)` for the Bochner–Reilly RHS. -/
private theorem exists_bochner_reilly_curv_clms
    {Ω₀ : Opens (WithLp 2 (ℝ × E))} {ψ : WithLp 2 (ℝ × E) → ℝ} {r R : ℝ}
    (h : IsSmoothConvexDomain Ω₀ ψ r R)
    {ν_ext : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)} (hν_cd : ContDiff ℝ ∞ ν_ext)
    (fL : Wkp volume Ω₀ 2 3 →L[ℝ]
      Lp ℝ 2 ((μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
        (frontier (Ω₀ : Set (WithLp 2 (ℝ × E))))))
    (gTL : Fin (finrank ℝ (WithLp 2 (ℝ × E))) → Wkp volume Ω₀ 2 3 →L[ℝ]
      Lp ℝ 2 ((μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
        (frontier (Ω₀ : Set (WithLp 2 (ℝ × E)))))) :
    let b := stdOrthonormalBasis ℝ (WithLp 2 (ℝ × E))
    let σm := (μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
      (frontier (Ω₀ : Set (WithLp 2 (ℝ × E))))
    ∃ (DgTL : Fin (finrank ℝ (WithLp 2 (ℝ × E))) →
        Wkp volume Ω₀ 2 3 →L[ℝ] Lp ℝ 2 σm)
      (trfL : Wkp volume Ω₀ 2 3 →L[ℝ] Lp ℝ 2 σm),
      (∀ W i, (DgTL i W : WithLp 2 (ℝ × E) → ℝ) =ᵐ[σm]
        fun x ↦ ∑ j, ⟪b i, fderiv ℝ ν_ext x (b j)⟫_ℝ * gTL j W x) ∧
      (∀ W, (trfL W : WithLp 2 (ℝ × E) → ℝ) =ᵐ[σm]
        fun x ↦ LinearMap.trace ℝ (WithLp 2 (ℝ × E))
          (fderiv ℝ ν_ext x : WithLp 2 (ℝ × E) →ₗ[ℝ] WithLp 2 (ℝ × E)) *
          fL W x) := by
  intro b σm
  have hDν_mem : ∀ i j,
      MemLp (fun x ↦ ⟪b i, fderiv ℝ ν_ext x (b j)⟫_ℝ) ∞ σm := fun i j ↦
    memLp_top_frontier_of_continuous h.isBounded
      (continuous_const.inner ((hν_cd.continuous_fderiv (by simp)).clm_apply continuous_const))
  have htrν_mem := memLp_top_frontier_trace_fderiv h.isBounded hν_cd
  let DgTL : Fin (finrank ℝ (WithLp 2 (ℝ × E))) →
      Wkp volume Ω₀ 2 3 →L[ℝ] Lp ℝ 2 σm :=
    fun i ↦ ∑ j, (mulL2BoundL (hDν_mem i j)).comp (gTL j)
  let trfL : Wkp volume Ω₀ 2 3 →L[ℝ] Lp ℝ 2 σm := (mulL2BoundL htrν_mem).comp fL
  refine ⟨DgTL, trfL, fun W i ↦ ?_, fun W ↦ ?_⟩
  · have hD_eq : DgTL i W = ∑ j, mulL2BoundL (hDν_mem i j) (gTL j W) := by
      dsimp only [DgTL]; rw [sum_apply]
      exact Finset.sum_congr rfl fun j _ ↦ rfl
    refine (EventuallyEq.of_eq (congrArg
      (fun g : Lp ℝ 2 σm ↦ (g : WithLp 2 (ℝ × E) → ℝ)) hD_eq)).trans ?_
    filter_upwards [coeFn_finset_sum_lp Finset.univ fun j ↦
        mulL2BoundL (hDν_mem i j) (gTL j W),
      ae_all_iff.2 fun j ↦ mulL2BoundL_ae (hDν_mem i j) (gTL j W)] with x h1 h2
    exact h1.trans (Finset.sum_congr rfl fun j _ ↦ h2 j)
  · exact mulL2BoundL_ae htrν_mem (fL W)

/-- Integral evaluation of the quadratic `L²(∂Ω₀)` Bochner–Reilly boundary functional. -/
private theorem wkp_bochner_reilly_rhs_eq
    {Ω₀ : Opens (WithLp 2 (ℝ × E))} {ψ : WithLp 2 (ℝ × E) → ℝ} {r R : ℝ}
    (h : IsSmoothConvexDomain Ω₀ ψ r R) {L : ℝ≥0}
    (hΩ₀ : (Ω₀ : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L) (σ : ℝ)
    {ν_ext : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)}
    {fL trfL wL qL : Wkp volume Ω₀ 2 3 →L[ℝ]
      Lp ℝ 2 ((μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
        (frontier (Ω₀ : Set (WithLp 2 (ℝ × E)))))}
    {gTL DgTL : Fin (finrank ℝ (WithLp 2 (ℝ × E))) → Wkp volume Ω₀ 2 3 →L[ℝ]
      Lp ℝ 2 ((μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
        (frontier (Ω₀ : Set (WithLp 2 (ℝ × E)))))}
    (hfL_ae : ∀ W, (fL W : WithLp 2 (ℝ × E) → ℝ)
      =ᵐ[(μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
        (frontier (Ω₀ : Set (WithLp 2 (ℝ × E))))]
      fun x ↦ ∑ i, ⟪ν_ext x, stdOrthonormalBasis ℝ (WithLp 2 (ℝ × E)) i⟫_ℝ *
        W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ₀ h.isBounded
          (wkpPartial1L (stdOrthonormalBasis ℝ (WithLp 2 (ℝ × E)) i) (Wkp.lowerOrder 2 W)) x)
    (hgTL_ae : ∀ W i, (gTL i W : WithLp 2 (ℝ × E) → ℝ)
      =ᵐ[(μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
        (frontier (Ω₀ : Set (WithLp 2 (ℝ × E))))]
      fun x ↦ W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ₀ h.isBounded
          (wkpPartial1L (stdOrthonormalBasis ℝ (WithLp 2 (ℝ × E)) i) (Wkp.lowerOrder 2 W)) x -
        (∑ k, ⟪ν_ext x, stdOrthonormalBasis ℝ (WithLp 2 (ℝ × E)) k⟫_ℝ *
          W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ₀ h.isBounded
            (wkpPartial1L (stdOrthonormalBasis ℝ (WithLp 2 (ℝ × E)) k)
              (Wkp.lowerOrder 2 W)) x) *
          ⟪ν_ext x, stdOrthonormalBasis ℝ (WithLp 2 (ℝ × E)) i⟫_ℝ)
    (hDgTL_ae : ∀ W i, (DgTL i W : WithLp 2 (ℝ × E) → ℝ)
      =ᵐ[(μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
        (frontier (Ω₀ : Set (WithLp 2 (ℝ × E))))]
      fun x ↦ ∑ j, ⟪stdOrthonormalBasis ℝ (WithLp 2 (ℝ × E)) i,
        fderiv ℝ ν_ext x (stdOrthonormalBasis ℝ (WithLp 2 (ℝ × E)) j)⟫_ℝ * gTL j W x)
    (htrfL_ae : ∀ W, (trfL W : WithLp 2 (ℝ × E) → ℝ)
      =ᵐ[(μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
        (frontier (Ω₀ : Set (WithLp 2 (ℝ × E))))]
      fun x ↦ LinearMap.trace ℝ (WithLp 2 (ℝ × E))
        (fderiv ℝ ν_ext x : WithLp 2 (ℝ × E) →ₗ[ℝ] WithLp 2 (ℝ × E)) * fL W x)
    (hwL_ae : ∀ W, (wL W : WithLp 2 (ℝ × E) → ℝ)
      =ᵐ[(μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
        (frontier (Ω₀ : Set (WithLp 2 (ℝ × E))))]
      fun x ↦ (∑ k, ⟪ν_ext x, stdOrthonormalBasis ℝ (WithLp 2 (ℝ × E)) k⟫_ℝ *
          W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ₀ h.isBounded
            (wkpPartial1L (stdOrthonormalBasis ℝ (WithLp 2 (ℝ × E)) k)
              (Wkp.lowerOrder 2 W)) x) -
        σ * W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ₀ h.isBounded
          (Wkp.firstOrder 2 W) x)
    (hqL_ae : ∀ W, (qL W : WithLp 2 (ℝ × E) → ℝ)
      =ᵐ[(μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
        (frontier (Ω₀ : Set (WithLp 2 (ℝ × E))))]
      fun x ↦ (∑ i, W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ₀ h.isBounded
          (wkpPartial2L (stdOrthonormalBasis ℝ (WithLp 2 (ℝ × E)) i)
            (stdOrthonormalBasis ℝ (WithLp 2 (ℝ × E)) i) W) x) -
        (∑ i, ∑ j, ⟪ν_ext x, stdOrthonormalBasis ℝ (WithLp 2 (ℝ × E)) i⟫_ℝ *
          ⟪ν_ext x, stdOrthonormalBasis ℝ (WithLp 2 (ℝ × E)) j⟫_ℝ *
          W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ₀ h.isBounded
            (wkpPartial2L (stdOrthonormalBasis ℝ (WithLp 2 (ℝ × E)) i)
              (stdOrthonormalBasis ℝ (WithLp 2 (ℝ × E)) j) W) x) -
        LinearMap.trace ℝ (WithLp 2 (ℝ × E))
          (fderiv ℝ ν_ext x : WithLp 2 (ℝ × E) →ₗ[ℝ] WithLp 2 (ℝ × E)) *
          (∑ k, ⟪ν_ext x, stdOrthonormalBasis ℝ (WithLp 2 (ℝ × E)) k⟫_ℝ *
            W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ₀ h.isBounded
              (wkpPartial1L (stdOrthonormalBasis ℝ (WithLp 2 (ℝ × E)) k)
                (Wkp.lowerOrder 2 W)) x))
    (W : Wkp volume Ω₀ 2 3) :
    (∑ i, ⟪gTL i W, DgTL i W⟫_ℝ) + ⟪fL W, trfL W⟫_ℝ -
        2 * σ * (∑ i, ‖gTL i W‖ ^ 2) + 2 * ⟪wL W, qL W⟫_ℝ =
      ∫ x in frontier (Ω₀ : Set (WithLp 2 (ℝ × E))),
        bochnerReillyBdryIntegrand h hΩ₀ σ ν_ext W x ∂μHE[finrank ℝ E] := by
  let b := stdOrthonormalBasis ℝ (WithLp 2 (ℝ × E))
  let Tr := W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ₀ h.isBounded
  let f_tr : WithLp 2 (ℝ × E) → ℝ := fun x ↦
    ∑ i, ⟪ν_ext x, b i⟫_ℝ * Tr (wkpPartial1L (b i) (Wkp.lowerOrder 2 W)) x
  let gT_tr : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E) := fun x ↦
    ∑ i, (Tr (wkpPartial1L (b i) (Wkp.lowerOrder 2 W)) x -
      f_tr x * ⟪ν_ext x, b i⟫_ℝ) • b i
  let σm := (μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
    (frontier (Ω₀ : Set (WithLp 2 (ℝ × E))))
  have hi1 : Integrable (fun x ↦ ∑ i, gTL i W x * DgTL i W x) σm :=
    integrable_finsetSum _ fun i _ ↦ (Lp.memLp (gTL i W)).integrable_mul (Lp.memLp (DgTL i W))
  have hi2 : Integrable (fun x ↦ fL W x * trfL W x) σm :=
    (Lp.memLp (fL W)).integrable_mul (Lp.memLp (trfL W))
  have hi3 : Integrable (fun x ↦ 2 * σ * ∑ i, (gTL i W x) ^ 2) σm :=
    (integrable_finsetSum _ fun i _ ↦ (Lp.memLp (gTL i W)).integrable_sq).const_mul (2 * σ)
  have hi4 : Integrable (fun x ↦ 2 * (wL W x * qL W x)) σm :=
    ((Lp.memLp (wL W)).integrable_mul (Lp.memLp (qL W))).const_mul 2
  have h1 : (∑ i, ⟪gTL i W, DgTL i W⟫_ℝ) = ∫ x, ∑ i, gTL i W x * DgTL i W x ∂σm := by
    rw [integral_finsetSum Finset.univ (f := fun i x ↦ gTL i W x * DgTL i W x) fun i _ ↦
      (Lp.memLp (gTL i W)).integrable_mul (Lp.memLp (DgTL i W))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [L2.inner_def]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
      dsimp only; rw [RCLike.inner_apply, conj_trivial, mul_comm])
  have h2 : ⟪fL W, trfL W⟫_ℝ = ∫ x, fL W x * trfL W x ∂σm := by
    rw [L2.inner_def]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
      dsimp only; rw [RCLike.inner_apply, conj_trivial, mul_comm])
  have h3 : 2 * σ * (∑ i, ‖gTL i W‖ ^ 2) =
      ∫ x, 2 * σ * ∑ i, (gTL i W x) ^ 2 ∂σm := by
    rw [integral_const_mul, integral_finsetSum Finset.univ (f := fun i x ↦ (gTL i W x) ^ 2)
      fun i _ ↦ (Lp.memLp (gTL i W)).integrable_sq]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
      dsimp only; rw [RCLike.inner_apply, conj_trivial, sq])
  have h4 : 2 * ⟪wL W, qL W⟫_ℝ = ∫ x, 2 * (wL W x * qL W x) ∂σm := by
    rw [integral_const_mul, L2.inner_def]
    congr 1
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
      dsimp only; rw [RCLike.inner_apply, conj_trivial, mul_comm])
  have hi12 : Integrable (fun x ↦ (∑ i, gTL i W x * DgTL i W x) + fL W x * trfL W x) σm :=
    hi1.add hi2
  have hi123 : Integrable (fun x ↦ ((∑ i, gTL i W x * DgTL i W x) + fL W x * trfL W x) -
      2 * σ * ∑ i, (gTL i W x) ^ 2) σm := hi12.sub hi3
  rw [h1, h2, h3, h4, ← integral_add hi1 hi2, ← integral_sub hi12 hi3,
    ← integral_add hi123 hi4]
  refine integral_congr_ae ?_
  filter_upwards [hfL_ae W, ae_all_iff.2 fun i ↦ hgTL_ae W i, ae_all_iff.2 fun i ↦ hDgTL_ae W i,
    htrfL_ae W, hwL_ae W, hqL_ae W] with x hfx hgTx hDgx htrfx hwx hqx
  have hgT_vec : ∑ i, gTL i W x • b i = gT_tr x :=
    Finset.sum_congr rfl fun i _ ↦ congrArg (· • b i) (hgTx i)
  have hD_eq : (∑ i, gTL i W x * DgTL i W x) =
      ⟪gT_tr x, fderiv ℝ ν_ext x (gT_tr x)⟫_ℝ := by
    calc ∑ i, gTL i W x * DgTL i W x
        = ∑ i, gTL i W x * ∑ j, ⟪b i, fderiv ℝ ν_ext x (b j)⟫_ℝ * gTL j W x :=
          Finset.sum_congr rfl fun i _ ↦ congrArg (gTL i W x * ·) (hDgx i)
      _ = ⟪∑ i, gTL i W x • b i, fderiv ℝ ν_ext x (∑ j, gTL j W x • b j)⟫_ℝ :=
          sum_mul_sum_inner_eq_inner_clm b (fderiv ℝ ν_ext x) (fun i ↦ gTL i W x)
      _ = ⟪gT_tr x, fderiv ℝ ν_ext x (gT_tr x)⟫_ℝ := by rw [hgT_vec]
  have hnorm_eq : (∑ i, (gTL i W x) ^ 2) = ‖gT_tr x‖ ^ 2 := by
    have hcoord : ∀ i, ⟪b i, ∑ k, gTL k W x • b k⟫_ℝ = gTL i W x := fun i ↦ by
      simp only [inner_sum, real_inner_smul_right, OrthonormalBasis.inner_eq_ite]
      simp
    rw [← hgT_vec]
    simpa [hcoord, real_inner_self_eq_norm_sq] using b.sum_sq_inner_right (∑ k, gTL k W x • b k)
  exact bochner_reilly_rhs_alg hD_eq hfx (htrfx.trans (congrArg _ hfx)) hnorm_eq hwx hqx

/-- **Full `W^{3,2}` Bochner–Reilly boundary identity** on a smooth convex domain `Ω₀`,
transferred from `testFun_bochner_reilly_eq` by density of `𝓓(⊤, ℝ)` in `W^{3,2}(Ω₀)`. -/
private theorem wkp_bochner_reilly_identity
    {Ω₀ : Opens (WithLp 2 (ℝ × E))} {ψ : WithLp 2 (ℝ × E) → ℝ} {r R : ℝ}
    (h : IsSmoothConvexDomain Ω₀ ψ r R) {L : ℝ≥0}
    (hΩ₀ : (Ω₀ : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L) (σ : ℝ)
    {ν_ext : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)} (hν_cd : ContDiff ℝ ∞ ν_ext)
    {U_nbhd : Set (WithLp 2 (ℝ × E))} (hU_open : IsOpen U_nbhd)
    (hU_sub : frontier (Ω₀ : Set (WithLp 2 (ℝ × E))) ⊆ U_nbhd)
    (hν_on : ∀ x ∈ U_nbhd, ν_ext x = smoothOutwardNormal ψ x)
    (U : Wkp volume Ω₀ 2 3) :
    let b := stdOrthonormalBasis ℝ (WithLp 2 (ℝ × E))
    (∫ x in (Ω₀ : Set (WithLp 2 (ℝ × E))),
        (LinearMap.trace ℝ (WithLp 2 (ℝ × E))
          (Wkp.iteratedGradient 1 (Wkp.lowerOrder 2 U) x :
            WithLp 2 (ℝ × E) →ₗ[ℝ] WithLp 2 (ℝ × E))) ^ 2) -
      (∑ i, ‖W1p.gradient (wkpPartial1L (b i) (Wkp.lowerOrder 2 U))‖ ^ 2) =
      ∫ x in frontier (Ω₀ : Set (WithLp 2 (ℝ × E))),
        bochnerReillyBdryIntegrand h hΩ₀ σ ν_ext U x ∂μHE[finrank ℝ E] := by
  intro b
  let μ := volume.restrict (Ω₀ : Set (WithLp 2 (ℝ × E)))
  obtain ⟨trHL, tr1L, fL, htrH_ae, htr1_eq, hfL_ae⟩ :=
    exists_bochner_reilly_tr_and_f_clms h hΩ₀ hν_cd
  obtain ⟨gTL, wL, qL, hgTL_ae, hwL_ae, hqL_ae⟩ :=
    exists_bochner_reilly_g_w_q_clms h hΩ₀ σ hν_cd tr1L fL htr1_eq hfL_ae
  obtain ⟨DgTL, trfL, hDgTL_ae, htrfL_ae⟩ := exists_bochner_reilly_curv_clms h hν_cd fL gTL
  let lhsF : Wkp volume Ω₀ 2 3 → ℝ := fun W ↦
    ‖trHL W‖ ^ 2 - ∑ i, ‖W1p.gradient (wkpPartial1L (b i) (Wkp.lowerOrder 2 W))‖ ^ 2
  let rhsF : Wkp volume Ω₀ 2 3 → ℝ := fun W ↦
    (∑ i, ⟪gTL i W, DgTL i W⟫_ℝ) + ⟪fL W, trfL W⟫_ℝ -
      2 * σ * (∑ i, ‖gTL i W‖ ^ 2) + 2 * ⟪wL W, qL W⟫_ℝ
  have hcL : Continuous lhsF := by
    have h1 : Continuous fun W : Wkp volume Ω₀ 2 3 ↦ ‖trHL W‖ ^ 2 :=
      (trHL.continuous.norm).pow 2
    have h2 : Continuous fun W : Wkp volume Ω₀ 2 3 ↦
        ∑ i, ‖W1p.gradient (wkpPartial1L (b i) (Wkp.lowerOrder 2 W))‖ ^ 2 := by
      refine continuous_finsetSum _ fun i _ ↦ ?_
      refine ((((W1p.gradientL (mu := volume) (Omega := Ω₀) (p := 2)).comp
        ((wkpPartial1L (b i)).comp (Wkp.lowerOrderL 2))).continuous.norm).pow 2).congr fun W ↦ by
          dsimp only [Pi.pow_apply]
          rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
            W1p.gradientL_apply, Wkp.lowerOrderL_apply]
    exact h1.sub h2
  have hcR : Continuous rhsF :=
    (((continuous_finsetSum _ fun i _ ↦
        (gTL i).continuous.inner (𝕜 := ℝ) (DgTL i).continuous).add
      (fL.continuous.inner (𝕜 := ℝ) trfL.continuous)).sub
      (continuous_const.mul
        (continuous_finsetSum _ fun i _ ↦ ((gTL i).continuous.norm).pow 2))).add
      (continuous_const.mul (wL.continuous.inner (𝕜 := ℝ) qL.continuous))
  have hlhs_eq : ∀ W : Wkp volume Ω₀ 2 3, lhsF W =
      (∫ x in (Ω₀ : Set (WithLp 2 (ℝ × E))),
        (LinearMap.trace ℝ (WithLp 2 (ℝ × E))
          (Wkp.iteratedGradient 1 (Wkp.lowerOrder 2 W) x :
            WithLp 2 (ℝ × E) →ₗ[ℝ] WithLp 2 (ℝ × E))) ^ 2) -
        (∑ i, ‖W1p.gradient (wkpPartial1L (b i) (Wkp.lowerOrder 2 W))‖ ^ 2) := fun W ↦ by
    dsimp only [lhsF]; congr 1
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae <| (htrH_ae W).mono fun x hx ↦ by
      dsimp only
      rw [hx, RCLike.inner_apply, conj_trivial, sq]
  have heq_test : ∀ φ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ),
      lhsF (Wkp.restrictL (le_top : Ω₀ ≤ ⊤) 3
        (Wkp.ofTestFunctionₗ (mu := volume) (Omega := ⊤) (p := 2) 3 φ)) =
      rhsF (Wkp.restrictL (le_top : Ω₀ ≤ ⊤) 3
        (Wkp.ofTestFunctionₗ (mu := volume) (Omega := ⊤) (p := 2) 3 φ)) := fun φ ↦ by
    let W := Wkp.restrictL (le_top : Ω₀ ≤ ⊤) 3
      (Wkp.ofTestFunctionₗ (mu := volume) (Omega := ⊤) (p := 2) 3 φ)
    rw [hlhs_eq W]
    dsimp only [rhsF]
    rw [wkp_bochner_reilly_rhs_eq h hΩ₀ σ hfL_ae hgTL_ae hDgTL_ae htrfL_ae hwL_ae hqL_ae W]
    have hI1 : (∫ x in (Ω₀ : Set (WithLp 2 (ℝ × E))),
          (LinearMap.trace ℝ (WithLp 2 (ℝ × E))
            (Wkp.iteratedGradient 1 (Wkp.lowerOrder 2 W) x :
              WithLp 2 (ℝ × E) →ₗ[ℝ] WithLp 2 (ℝ × E))) ^ 2) =
        ∫ x in (Ω₀ : Set (WithLp 2 (ℝ × E))),
          ((Δ (φ : WithLp 2 (ℝ × E) → ℝ) x : ℝ) ^ 2) := by
      refine integral_congr_ae ?_
      rw [lowerOrder_testFun3_eq_testFun2 φ]
      exact (testFun_iteratedGradient1_ae φ).mono fun x hx ↦ by
        dsimp only
        rw [hx, laplacian_eq_trace_iteratedGradientChain_one, iteratedGradientChain_succ,
          iteratedGradientChain_zero]
    have hI2 : (∑ i, ‖W1p.gradient (wkpPartial1L (b i) (Wkp.lowerOrder 2 W))‖ ^ 2) =
        ∑ i, ∫ x in (Ω₀ : Set (WithLp 2 (ℝ × E))),
          ‖fderiv ℝ (gradient (φ : WithLp 2 (ℝ × E) → ℝ)) x (b i)‖ ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [lowerOrder_testFun3_eq_testFun2 φ, ← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      have hH := (wkpPartial1L_gradient_ae (b i)
          (Wkp.restrictL (le_top : Ω₀ ≤ ⊤) 2
            (Wkp.ofTestFunctionₗ (mu := volume) (Omega := ⊤) (p := 2) 2 φ))).trans
        ((testFun_iteratedGradient1_ae φ).mono fun x hx ↦ congrArg (· (b i)) hx)
      exact hH.mono fun x hx ↦ by
        dsimp only
        rw [hx, real_inner_self_eq_norm_sq]
    rw [hI1, hI2]
    dsimp only [bochnerReillyBdryIntegrand]
    exact testFun_bochner_reilly_eq h hΩ₀ σ hν_cd hU_open hU_sub hν_on φ
  have hmain := congrFun ((Wkp.denseRange_restrictL_ofTestFunctionₗ_top_of_isLipschitzDomainWith
    (p := 2) ENNReal.ofNat_ne_top hΩ₀ h.isBounded 3).equalizer hcL hcR (funext heq_test)) U
  rw [hlhs_eq U] at hmain
  dsimp only [rhsF] at hmain
  rw [wkp_bochner_reilly_rhs_eq h hΩ₀ σ hfL_ae hgTL_ae hDgTL_ae
    htrfL_ae hwL_ae hqL_ae U] at hmain
  exact hmain

end WkpBochnerReilly

/-! ### Section 3: Strong PDE and Robin boundary condition for `W^{3,2}` solutions -/

section StrongRobinPDE

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- For a `W^{3,2}` solution of the shifted Robin weak problem,
`tr(D² u₀) = Λ u₀ - F_dom` a.e. -/
private theorem trace_hessian_ae_eq_of_robin
    {Ω₀ : Opens (WithLp 2 (ℝ × E))} {ψ : WithLp 2 (ℝ × E) → ℝ} {r R : ℝ}
    (h : IsSmoothConvexDomain Ω₀ ψ r R) {L : ℝ≥0}
    (hΩ₀ : (Ω₀ : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L) (σ : ℝ)
    {F_dom u₀ : W1p volume Ω₀ 2}
    (hu₀ : ∀ v : W1p volume Ω₀ 2,
      robinBilinearForm hΩ₀ h.isBounded (robinShift E r R σ) σ u₀ v =
        ⟪W1p.value F_dom, W1p.value v⟫_ℝ)
    (U₀ : Wkp volume Ω₀ 2 3) (hU₀ : Wkp.value 3 U₀ = W1p.value u₀) :
    (fun x ↦ LinearMap.trace ℝ (WithLp 2 (ℝ × E))
      (Wkp.iteratedGradient 1 (Wkp.lowerOrder 2 U₀) x :
        WithLp 2 (ℝ × E) →ₗ[ℝ] WithLp 2 (ℝ × E)))
      =ᵐ[volume.restrict (Ω₀ : Set (WithLp 2 (ℝ × E)))]
      fun x ↦ robinShift E r R σ * W1p.value u₀ x - W1p.value F_dom x := by
  have _ : IsFiniteMeasure (volume.restrict (Ω₀ : Set (WithLp 2 (ℝ × E)))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact h.isBounded.measure_lt_top⟩
  have hf_loc : LocallyIntegrableOn
      (fun x ↦ robinShift E r R σ * W1p.value u₀ x - W1p.value F_dom x) Ω₀ volume :=
    IntegrableOn.locallyIntegrableOn
      ((((Lp.memLp (W1p.value u₀)).const_mul (robinShift E r R σ)).sub
        (Lp.memLp (W1p.value F_dom))).integrable (by norm_num))
  refine (Wkp.forall_integral_laplacian_smul_value_eq_iff (Wkp.lowerOrder 2 U₀) hf_loc).1
    fun φ ↦ ?_
  let v := W1p.ofTestFunctionₗ volume Ω₀ 2 φ
  have htr0 : W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ₀ h.isBounded v = 0 :=
    W1p.w1p0Submodule_le_ker_frontierTrace ENNReal.ofNat_ne_top hΩ₀ h.isBounded
      (W1p.ofTestFunctionₗ_mem_w1p0Submodule φ)
  have hrob := hu₀ v
  rw [robinBilinearForm_apply, htr0, inner_zero_right, mul_zero, sub_zero] at hrob
  have hval_u : Wkp.value 2 (Wkp.lowerOrder 2 U₀) = W1p.value u₀ :=
    (Wkp.value_succ 2 U₀).symm.trans hU₀
  have hval_v : (W1p.value v : WithLp 2 (ℝ × E) → ℝ)
      =ᵐ[volume.restrict (Ω₀ : Set (WithLp 2 (ℝ × E)))] φ :=
    W1p.value_ofTestFunctionₗ_ae φ
  have hgrad_v : (W1p.gradient v : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E))
      =ᵐ[volume.restrict (Ω₀ : Set (WithLp 2 (ℝ × E)))]
      gradient (φ : WithLp 2 (ℝ × E) → ℝ) := by
    rw [W1p.gradient_ofTestFunctionₗ]
    exact gradientTestFunctionLp_apply_ae 2 φ
  have hΔ_eq :
      ∫ x, Δ (φ : WithLp 2 (ℝ × E) → ℝ) x • Wkp.value 2 (Wkp.lowerOrder 2 U₀) x =
      - ⟪W1p.gradient u₀, W1p.gradient v⟫_ℝ := by
    rw [hval_u, (W1p.hasWeakFDerivOn u₀).integral_laplacian_smul_eq_neg_integral_inner φ]
    congr 1
    have hsupp : ∀ x ∉ (Ω₀ : Set (WithLp 2 (ℝ × E))),
        ⟪∇ (φ : WithLp 2 (ℝ × E) → ℝ) x, W1p.gradient u₀ x⟫_ℝ = 0 := by
      intro x hx
      have hnot : x ∉ tsupport (fderiv ℝ (φ : WithLp 2 (ℝ × E) → ℝ)) :=
        fun hm ↦ hx (φ.tsupport_subset (tsupport_fderiv_subset ℝ hm))
      have hg0 : ∇ (φ : WithLp 2 (ℝ × E) → ℝ) x = 0 := by
        simp only [gradient, image_eq_zero_of_notMem_tsupport hnot, map_zero]
      rw [hg0, inner_zero_left]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hgrad_v] with x hx
    rw [real_inner_comm]
    exact congrArg (⟪W1p.gradient u₀ x, ·⟫_ℝ) hx.symm
  have hrhs : ∫ x, (φ : WithLp 2 (ℝ × E) → ℝ) x •
        (robinShift E r R σ * W1p.value u₀ x - W1p.value F_dom x) =
      robinShift E r R σ * ⟪W1p.value u₀, W1p.value v⟫_ℝ -
        ⟪W1p.value F_dom, W1p.value v⟫_ℝ := by
    have hsupp : ∀ x ∉ (Ω₀ : Set (WithLp 2 (ℝ × E))),
        (φ : WithLp 2 (ℝ × E) → ℝ) x •
          (robinShift E r R σ * W1p.value u₀ x - W1p.value F_dom x) = 0 := fun x hx ↦ by
      rw [image_eq_zero_of_notMem_tsupport (fun hm ↦ hx (φ.tsupport_subset hm)), zero_smul]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp, L2.inner_def, L2.inner_def,
      ← integral_const_mul, ← integral_sub
        ((L2.integrable_inner (W1p.value u₀) (W1p.value v)).const_mul _)
        (L2.integrable_inner (W1p.value F_dom) (W1p.value v))]
    refine integral_congr_ae ?_
    filter_upwards [hval_v] with x hx
    rw [smul_eq_mul, RCLike.inner_apply, RCLike.inner_apply, conj_trivial, conj_trivial]
    have hmul : (φ : WithLp 2 (ℝ × E) → ℝ) x = W1p.value v x := hx.symm
    rw [hmul]
    ring
  rw [hΔ_eq, hrhs]
  linarith

/-- For a `W^{3,2}` solution of the shifted Robin weak problem, the boundary normal derivative
satisfies `∑_i ⟪ν_ext, b i⟫ Tr(∂_{b i} u₀) = σ Tr(u₀)` a.e. on `∂Ω₀`. -/
private theorem robin_normalDeriv_trace_ae_eq
    {Ω₀ : Opens (WithLp 2 (ℝ × E))} {ψ : WithLp 2 (ℝ × E) → ℝ} {r R : ℝ}
    (h : IsSmoothConvexDomain Ω₀ ψ r R) {L : ℝ≥0}
    (hΩ₀ : (Ω₀ : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L) (σ : ℝ)
    {ν_ext : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)} (hν_cd : ContDiff ℝ ∞ ν_ext)
    (hν_cpt : HasCompactSupport ν_ext)
    (hν_bdry : ∀ x ∈ frontier (Ω₀ : Set (WithLp 2 (ℝ × E))),
      ν_ext x = smoothOutwardNormal ψ x)
    {F_dom u₀ : W1p volume Ω₀ 2}
    (hu₀ : ∀ v : W1p volume Ω₀ 2,
      robinBilinearForm hΩ₀ h.isBounded (robinShift E r R σ) σ u₀ v =
        ⟪W1p.value F_dom, W1p.value v⟫_ℝ)
    (U₀ : Wkp volume Ω₀ 2 3) (hU₀ : Wkp.value 3 U₀ = W1p.value u₀) :
    let b := stdOrthonormalBasis ℝ (WithLp 2 (ℝ × E))
    let Tr := W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ₀ h.isBounded
    (fun x ↦ ∑ i, ⟪ν_ext x, b i⟫_ℝ * Tr (wkpPartial1L (b i) (Wkp.lowerOrder 2 U₀)) x)
      =ᵐ[(μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
        (frontier (Ω₀ : Set (WithLp 2 (ℝ × E))))]
      fun x ↦ σ * Tr u₀ x := by
  intro b Tr
  let σm := (μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
    (frontier (Ω₀ : Set (WithLp 2 (ℝ × E))))
  have hfirst : Wkp.firstOrder 2 U₀ = u₀ :=
    W1p.ext_value ((Wkp.value_firstOrder 2 U₀).trans hU₀)
  have htrH := trace_hessian_ae_eq_of_robin h hΩ₀ σ hu₀ U₀ hU₀
  have hν_coord_cd : ∀ i, ContDiff ℝ ∞ (fun x ↦ ⟪ν_ext x, b i⟫_ℝ) :=
    fun i ↦ hν_cd.inner ℝ contDiff_const
  have hν_coord_cpt : ∀ i, HasCompactSupport (fun x ↦ ⟪ν_ext x, b i⟫_ℝ) :=
    fun i ↦ hν_cpt.comp_left (g := fun w ↦ ⟪w, b i⟫_ℝ) (inner_zero_left _)
  have hν_bd_ex : ∀ i, ∃ M : ℝ, 0 ≤ M ∧ (∀ x, |⟪ν_ext x, b i⟫_ℝ| ≤ M) ∧
      (∀ x, ‖gradient (fun y ↦ ⟪ν_ext y, b i⟫_ℝ) x‖ ≤ M) := fun i ↦
    ((hν_coord_cd i).of_le (by simp)).exists_abs_le_and_norm_gradient_le (hν_coord_cpt i)
  choose Mν hMν0 hMν_bd hMν_grad using hν_bd_ex
  let term : Fin (finrank ℝ (WithLp 2 (ℝ × E))) → W1p volume Ω₀ 2 := fun i ↦
    W1p.contDiffSMul (fun x ↦ ⟪ν_ext x, b i⟫_ℝ) (hν_coord_cd i) (hMν0 i)
      (fun x _ ↦ hMν_bd i x) (fun x _ ↦ hMν_grad i x)
      (wkpPartial1L (b i) (Wkp.lowerOrder 2 U₀))
  set S_test : W1p volume Ω₀ 2 := ∑ i, term i
  let v_test : W1p volume Ω₀ 2 := S_test - σ • u₀
  have hTr_S : (Tr S_test : WithLp 2 (ℝ × E) → ℝ) =ᵐ[σm]
      fun x ↦ ∑ i, ⟪ν_ext x, b i⟫_ℝ *
        Tr (wkpPartial1L (b i) (Wkp.lowerOrder 2 U₀)) x := by
    have hS_eq : Tr S_test = ∑ i, Tr (term i) := map_sum Tr term Finset.univ
    refine (EventuallyEq.of_eq (congrArg
      (fun g : Lp ℝ 2 σm ↦ (g : WithLp 2 (ℝ × E) → ℝ)) hS_eq)).trans ?_
    filter_upwards [coeFn_finset_sum_lp Finset.univ fun i ↦ Tr (term i),
      ae_all_iff.2 fun i ↦ W1p.frontierTrace_contDiffSMul_ae
        ENNReal.ofNat_ne_top hΩ₀ h.isBounded
        (hν_coord_cd i) (hMν0 i) (fun x _ ↦ hMν_bd i x) (fun x _ ↦ hMν_grad i x)
        (wkpPartial1L (b i) (Wkp.lowerOrder 2 U₀))] with x h1 h2
    exact h1.trans (Finset.sum_congr rfl fun i _ ↦ h2 i)
  have htr_vtest : (Tr v_test : WithLp 2 (ℝ × E) → ℝ) =ᵐ[σm]
      fun x ↦ (∑ i, ⟪ν_ext x, b i⟫_ℝ *
        Tr (wkpPartial1L (b i) (Wkp.lowerOrder 2 U₀)) x) - σ * Tr u₀ x := by
    have hmap : Tr v_test = Tr S_test - σ • Tr u₀ := by
      simp only [v_test, map_sub, map_smul]
    exact (EventuallyEq.of_eq (congrArg
      (fun g : Lp ℝ 2 σm ↦ (g : WithLp 2 (ℝ × E) → ℝ)) hmap)).trans
      (coeFn_sub_smul_ae (Tr S_test) (Tr u₀) σ hTr_S)
  have hgreen := wkp_green_identity h hΩ₀ hν_cd hν_bdry U₀ v_test
  rw [hfirst] at hgreen
  have hrob :=
    (robinBilinearForm_eq_integral hΩ₀ h.isBounded (robinShift E r R σ) σ u₀ v_test).symm.trans
      ((hu₀ v_test).trans (L2.inner_def (W1p.value F_dom) (W1p.value v_test)))
  have hinner_F : (∫ x in (Ω₀ : Set (WithLp 2 (ℝ × E))),
        ⟪W1p.value F_dom x, W1p.value v_test x⟫_ℝ) =
      ∫ x in (Ω₀ : Set (WithLp 2 (ℝ × E))), W1p.value F_dom x * W1p.value v_test x :=
    integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
      dsimp only; rw [RCLike.inner_apply, conj_trivial, mul_comm])
  have htr_vol : (∫ x in (Ω₀ : Set (WithLp 2 (ℝ × E))),
        LinearMap.trace ℝ (WithLp 2 (ℝ × E))
          (Wkp.iteratedGradient 1 (Wkp.lowerOrder 2 U₀) x :
            WithLp 2 (ℝ × E) →ₗ[ℝ] WithLp 2 (ℝ × E)) *
          W1p.value v_test x) =
      robinShift E r R σ * (∫ x in (Ω₀ : Set (WithLp 2 (ℝ × E))),
        W1p.value u₀ x * W1p.value v_test x) -
        (∫ x in (Ω₀ : Set (WithLp 2 (ℝ × E))), W1p.value F_dom x * W1p.value v_test x) := by
    have hi1 : Integrable (fun x ↦ robinShift E r R σ * (W1p.value u₀ x * W1p.value v_test x))
        (volume.restrict (Ω₀ : Set (WithLp 2 (ℝ × E)))) :=
      ((Lp.memLp (W1p.value u₀)).integrable_mul (Lp.memLp (W1p.value v_test))).const_mul _
    have hi2 : Integrable (fun x ↦ W1p.value F_dom x * W1p.value v_test x)
        (volume.restrict (Ω₀ : Set (WithLp 2 (ℝ × E)))) :=
      (Lp.memLp (W1p.value F_dom)).integrable_mul (Lp.memLp (W1p.value v_test))
    rw [← integral_const_mul, ← integral_sub hi1 hi2]
    refine integral_congr_ae ?_
    filter_upwards [htrH] with x hx
    rw [hx]; ring
  have hbdry_eq : (∫ x in frontier (Ω₀ : Set (WithLp 2 (ℝ × E))),
        (∑ i, ⟪ν_ext x, b i⟫_ℝ * Tr (wkpPartial1L (b i) (Wkp.lowerOrder 2 U₀)) x) *
          Tr v_test x ∂μHE[finrank ℝ E]) =
      σ * (∫ x in frontier (Ω₀ : Set (WithLp 2 (ℝ × E))),
        Tr u₀ x * Tr v_test x ∂μHE[finrank ℝ E]) := by
    linarith [hgreen, hrob, hinner_F, htr_vol]
  have h1 : Integrable (fun x ↦
      (∑ i, ⟪ν_ext x, b i⟫_ℝ * Tr (wkpPartial1L (b i) (Wkp.lowerOrder 2 U₀)) x) *
        Tr v_test x) σm := by
    have hmem : MemLp (fun x ↦ ∑ i, ⟪ν_ext x, b i⟫_ℝ *
        Tr (wkpPartial1L (b i) (Wkp.lowerOrder 2 U₀)) x) 2 σm := by
      refine memLp_finsetSum Finset.univ fun i _ ↦ ?_
      have hνm := memLp_top_frontier_of_continuous (μ := μHE[finrank ℝ E])
        h.isBounded (hν_coord_cd i).continuous
      exact (Lp.memLp (mulL2BoundL hνm (Tr (wkpPartial1L (b i) (Wkp.lowerOrder 2 U₀))))).ae_eq
        (mulL2BoundL_ae hνm _)
    exact hmem.integrable_mul (Lp.memLp (Tr v_test))
  have h2 : Integrable (fun x ↦ (σ * Tr u₀ x) * Tr v_test x) σm :=
    ((Lp.memLp (Tr u₀)).const_mul σ).integrable_mul (Lp.memLp (Tr v_test))
  have hbdry_eq' : (∫ x, (∑ i, ⟪ν_ext x, b i⟫_ℝ *
        Tr (wkpPartial1L (b i) (Wkp.lowerOrder 2 U₀)) x) * Tr v_test x ∂σm) =
      ∫ x, (σ * Tr u₀ x) * Tr v_test x ∂σm := by
    have h2eq : (∫ x, (σ * Tr u₀ x) * Tr v_test x ∂σm) =
        σ * ∫ x, Tr u₀ x * Tr v_test x ∂σm := by
      rw [← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
    exact hbdry_eq.trans h2eq.symm
  exact ae_eq_of_sub_eq_zero_lp (Tr v_test) htr_vtest h1 h2 hbdry_eq'

/-! ### Section 3: Boundary curvature lower bound and uniform Bochner–Reilly estimate -/

/-- Lower bound on the Bochner–Reilly boundary integral using convexity of `Ω₀` and the a.e.
Robin boundary condition `f_tr = σ Tr(u₀)`. -/
private theorem bochner_reilly_bdry_lower_bound
    {Ω₀ : Opens (WithLp 2 (ℝ × E))} {ψ : WithLp 2 (ℝ × E) → ℝ} {r R : ℝ}
    (h : IsSmoothConvexDomain Ω₀ ψ r R) {L : ℝ≥0}
    (hΩ₀ : (Ω₀ : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L) (σ : ℝ)
    {ν_ext : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)} (hν_cd : ContDiff ℝ ∞ ν_ext)
    {U_nbhd : Set (WithLp 2 (ℝ × E))} (hU_open : IsOpen U_nbhd)
    (hU_sub : frontier (Ω₀ : Set (WithLp 2 (ℝ × E))) ⊆ U_nbhd)
    (hν_on : ∀ x ∈ U_nbhd, ν_ext x = smoothOutwardNormal ψ x)
    {u₀ : W1p volume Ω₀ 2} (U₀ : Wkp volume Ω₀ 2 3)
    (hU₀ : Wkp.value 3 U₀ = W1p.value u₀)
    (hbc : (fun x ↦ ∑ i, ⟪ν_ext x, stdOrthonormalBasis ℝ (WithLp 2 (ℝ × E)) i⟫_ℝ *
        W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ₀ h.isBounded
          (wkpPartial1L (stdOrthonormalBasis ℝ (WithLp 2 (ℝ × E)) i)
            (Wkp.lowerOrder 2 U₀)) x)
      =ᵐ[(μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
        (frontier (Ω₀ : Set (WithLp 2 (ℝ × E))))]
      fun x ↦ σ * W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ₀ h.isBounded u₀ x) :
    let b := stdOrthonormalBasis ℝ (WithLp 2 (ℝ × E))
    let Tr := W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ₀ h.isBounded
    (- (2 * max σ 0)) * (∑ i, ‖Tr (wkpPartial1L (b i) (Wkp.lowerOrder 2 U₀))‖ ^ 2) ≤
      ∫ x in frontier (Ω₀ : Set (WithLp 2 (ℝ × E))),
        bochnerReillyBdryIntegrand h hΩ₀ σ ν_ext U₀ x ∂μHE[finrank ℝ E] := by
  intro b Tr
  let σm := (μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
    (frontier (Ω₀ : Set (WithLp 2 (ℝ × E))))
  let t : Fin (finrank ℝ (WithLp 2 (ℝ × E))) → Lp ℝ 2 σm :=
    fun i ↦ Tr (wkpPartial1L (b i) (Wkp.lowerOrder 2 U₀))
  let f_tr : WithLp 2 (ℝ × E) → ℝ := fun x ↦ ∑ i, ⟪ν_ext x, b i⟫_ℝ * t i x
  let a : Fin (finrank ℝ (WithLp 2 (ℝ × E))) → WithLp 2 (ℝ × E) → ℝ :=
    fun i x ↦ t i x - f_tr x * ⟪ν_ext x, b i⟫_ℝ
  let gT_tr : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E) := fun x ↦ ∑ i, a i x • b i
  have hfirst : Wkp.firstOrder 2 U₀ = u₀ :=
    W1p.ext_value ((Wkp.value_firstOrder 2 U₀).trans hU₀)
  have htr_norm : ∀ i, ‖t i‖ ^ 2 = ∫ x, (t i x) ^ 2 ∂σm := fun i ↦ by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
      dsimp only; rw [RCLike.inner_apply, conj_trivial, sq])
  have hint_L : Integrable (fun x ↦ - (2 * max σ 0) * ∑ i, (t i x) ^ 2) σm :=
    (integrable_finsetSum _ fun i _ ↦ (Lp.memLp (t i)).integrable_sq).const_mul _
  have hL_eq : - (2 * max σ 0) * (∑ i, ‖t i‖ ^ 2) =
      ∫ x, - (2 * max σ 0) * (∑ i, (t i x) ^ 2) ∂σm := by
    simp_rw [htr_norm]
    rw [← integral_finsetSum Finset.univ (f := fun i x ↦ (t i x) ^ 2) fun i _ ↦
      (Lp.memLp (t i)).integrable_sq, ← integral_const_mul]
  have hν_mem : ∀ i, MemLp (fun x ↦ ⟪ν_ext x, b i⟫_ℝ) ∞ σm := fun i ↦
    memLp_top_frontier_of_continuous h.isBounded (hν_cd.continuous.inner continuous_const)
  have hf_mem : MemLp f_tr 2 σm :=
    memLp_finsetSum Finset.univ fun i _ ↦
      (Lp.memLp (mulL2BoundL (hν_mem i) (t i))).ae_eq (mulL2BoundL_ae (hν_mem i) (t i))
  let f_lp : Lp ℝ 2 σm := hf_mem.toLp f_tr
  have hgT_coord_mem : ∀ i, MemLp (a i) 2 σm := fun i ↦
    (Lp.memLp (t i)).sub ((Lp.memLp (mulL2BoundL (hν_mem i) f_lp)).ae_eq (by
      filter_upwards [mulL2BoundL_ae (hν_mem i) f_lp, hf_mem.coeFn_toLp] with x h1 h2
      rw [h1, h2, mul_comm]))
  let gT_lp : Fin (finrank ℝ (WithLp 2 (ℝ × E))) → Lp ℝ 2 σm :=
    fun i ↦ (hgT_coord_mem i).toLp (a i)
  have hint_R0 : Integrable (fun x ↦
      ⟪gT_tr x, fderiv ℝ ν_ext x (gT_tr x)⟫_ℝ +
        (f_tr x) ^ 2 * LinearMap.trace ℝ (WithLp 2 (ℝ × E))
          (fderiv ℝ ν_ext x : WithLp 2 (ℝ × E) →ₗ[ℝ] WithLp 2 (ℝ × E)) -
        2 * σ * ‖gT_tr x‖ ^ 2) σm := by
    have hDν_mem : ∀ i j,
        MemLp (fun x ↦ ⟪b i, fderiv ℝ ν_ext x (b j)⟫_ℝ) ∞ σm := fun i j ↦
      memLp_top_frontier_of_continuous h.isBounded
        (continuous_const.inner ((hν_cd.continuous_fderiv (by simp)).clm_apply continuous_const))
    have htrν_mem := memLp_top_frontier_trace_fderiv h.isBounded hν_cd
    have hi1 : Integrable (fun x ↦ ⟪gT_tr x, fderiv ℝ ν_ext x (gT_tr x)⟫_ℝ) σm := by
      have hsum : Integrable (fun x ↦ ∑ i, a i x *
          ∑ j, ⟪b i, fderiv ℝ ν_ext x (b j)⟫_ℝ * a j x) σm := by
        refine integrable_finsetSum _ fun i _ ↦ ?_
        have h2 : MemLp (fun x ↦ ∑ j, ⟪b i, fderiv ℝ ν_ext x (b j)⟫_ℝ * a j x) 2 σm :=
          memLp_finsetSum Finset.univ fun j _ ↦
            (Lp.memLp (mulL2BoundL (hDν_mem i j) (gT_lp j))).ae_eq (by
              filter_upwards [mulL2BoundL_ae (hDν_mem i j) (gT_lp j),
                (hgT_coord_mem j).coeFn_toLp] with x h1 h2
              exact h1.trans (congrArg _ h2))
        exact (hgT_coord_mem i).integrable_mul h2
      refine hsum.congr (Filter.Eventually.of_forall fun x ↦ ?_)
      exact sum_mul_sum_inner_eq_inner_clm b (fderiv ℝ ν_ext x) (fun i ↦ a i x)
    have hi2 : Integrable (fun x ↦ (f_tr x) ^ 2 * LinearMap.trace ℝ (WithLp 2 (ℝ × E))
        (fderiv ℝ ν_ext x : WithLp 2 (ℝ × E) →ₗ[ℝ] WithLp 2 (ℝ × E))) σm := by
      have h2 : MemLp (fun x ↦ LinearMap.trace ℝ (WithLp 2 (ℝ × E))
          (fderiv ℝ ν_ext x : WithLp 2 (ℝ × E) →ₗ[ℝ] WithLp 2 (ℝ × E)) *
            f_tr x) 2 σm :=
        (Lp.memLp (mulL2BoundL htrν_mem f_lp)).ae_eq (by
          filter_upwards [mulL2BoundL_ae htrν_mem f_lp, hf_mem.coeFn_toLp]
            with x h1 h2; exact h1.trans (congrArg _ h2))
      exact (hf_mem.integrable_mul h2).congr (Filter.Eventually.of_forall fun x ↦ by
        dsimp only [Pi.mul_apply]; ring)
    have hi3 : Integrable (fun x ↦ 2 * σ * ‖gT_tr x‖ ^ 2) σm := by
      have hsum : Integrable (fun x ↦ ∑ i, (a i x) ^ 2) σm :=
        integrable_finsetSum _ fun i _ ↦ (hgT_coord_mem i).integrable_sq
      refine (hsum.const_mul (2 * σ)).congr (Filter.Eventually.of_forall fun x ↦ ?_)
      have hcoord : ∀ i, ⟪b i, gT_tr x⟫_ℝ = a i x := fun i ↦ by
        simp only [gT_tr, inner_sum, real_inner_smul_right, OrthonormalBasis.inner_eq_ite]
        simp
      exact congrArg (2 * σ * ·) (by
        simpa [hcoord, real_inner_self_eq_norm_sq] using b.sum_sq_inner_right (gT_tr x))
    exact (hi1.add hi2).sub hi3
  have hae_R : (fun x ↦ ⟪gT_tr x, fderiv ℝ ν_ext x (gT_tr x)⟫_ℝ +
        (f_tr x) ^ 2 * LinearMap.trace ℝ (WithLp 2 (ℝ × E))
          (fderiv ℝ ν_ext x : WithLp 2 (ℝ × E) →ₗ[ℝ] WithLp 2 (ℝ × E)) -
        2 * σ * ‖gT_tr x‖ ^ 2) =ᵐ[σm]
      bochnerReillyBdryIntegrand h hΩ₀ σ ν_ext U₀ := by
    have htr_first : Tr (Wkp.firstOrder 2 U₀) = Tr u₀ := congrArg Tr hfirst
    have hcancel : ∀ A B C : ℝ, C = 0 → A = A + 2 * C * B := fun A B C hC ↦ by rw [hC]; ring
    filter_upwards [hbc] with x hx
    have h0 : f_tr x - σ * Tr (Wkp.firstOrder 2 U₀) x = 0 := by
      rw [htr_first]; exact sub_eq_zero.2 hx
    exact hcancel _ _ _ h0
  rw [hL_eq]
  change ∫ x, _ ∂σm ≤ ∫ x, bochnerReillyBdryIntegrand h hΩ₀ σ ν_ext U₀ x ∂σm
  rw [← integral_congr_ae hae_R]
  refine integral_mono_ae hint_L hint_R0 ?_
  filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with x hxf
  have hfd_eq : fderiv ℝ ν_ext x = fderiv ℝ (smoothOutwardNormal ψ) x :=
    Filter.EventuallyEq.fderiv_eq (Filter.eventuallyEq_iff_exists_mem.2
      ⟨U_nbhd, hU_open.mem_nhds (hU_sub hxf), hν_on⟩)
  have hνx : ν_ext x = smoothOutwardNormal ψ x := hν_on x (hU_sub hxf)
  have hν_unit : ‖ν_ext x‖ = 1 := by
    rw [hνx]; exact norm_smoothOutwardNormal (h.gradient_ne_zero hxf)
  have hgT_orth : ⟪gT_tr x, smoothOutwardNormal ψ x⟫_ℝ = 0 := by
    rw [← hνx]
    have h1 : ⟪gT_tr x, ν_ext x⟫_ℝ = ∑ i, a i x * ⟪b i, ν_ext x⟫_ℝ := by
      simp only [gT_tr, sum_inner, real_inner_smul_left]
    rw [h1]
    have hsum_ν : ∑ i, ⟪ν_ext x, b i⟫_ℝ * ⟪b i, ν_ext x⟫_ℝ = 1 := by
      calc ∑ i, ⟪ν_ext x, b i⟫_ℝ * ⟪b i, ν_ext x⟫_ℝ
          = ∑ i, ⟪b i, ν_ext x⟫_ℝ ^ 2 :=
              Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm (ν_ext x), sq]
        _ = ‖ν_ext x‖ ^ 2 := by
              simpa [real_inner_self_eq_norm_sq] using b.sum_sq_inner_right (ν_ext x)
        _ = 1 := by rw [hν_unit, one_pow]
    have hexp : ∑ i, a i x * ⟪b i, ν_ext x⟫_ℝ =
        f_tr x - f_tr x * ∑ i, ⟪ν_ext x, b i⟫_ℝ * ⟪b i, ν_ext x⟫_ℝ := by
      rw [Finset.mul_sum]
      dsimp only [f_tr, a]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [real_inner_comm (b i) (ν_ext x)]
      ring
    rw [hexp, hsum_ν, mul_one, sub_self]
  have hcurv1 : 0 ≤ ⟪gT_tr x, fderiv ℝ ν_ext x (gT_tr x)⟫_ℝ := by
    rw [hfd_eq, real_inner_comm]
    exact h.inner_fderiv_smoothOutwardNormal_nonneg (h.gradient_ne_zero hxf) (gT_tr x) hgT_orth
  have hcurv2 : 0 ≤ (f_tr x) ^ 2 * LinearMap.trace ℝ (WithLp 2 (ℝ × E))
      (fderiv ℝ ν_ext x : WithLp 2 (ℝ × E) →ₗ[ℝ] WithLp 2 (ℝ × E)) := by
    rw [hfd_eq]
    exact mul_nonneg (sq_nonneg _)
      (h.trace_fderiv_smoothOutwardNormal_nonneg (h.gradient_ne_zero hxf))
  have hgT_le : ‖gT_tr x‖ ^ 2 ≤ ∑ i, (t i x) ^ 2 := by
    let w_tr : WithLp 2 (ℝ × E) := ∑ i, t i x • b i
    have hw_split : w_tr = gT_tr x + f_tr x • ν_ext x := by
      conv_rhs => rw [← b.sum_repr' (ν_ext x)]
      simp only [w_tr, gT_tr, a, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_smul, real_inner_comm (b i) (ν_ext x), sub_smul, sub_add_cancel]
    have hw_norm : ‖w_tr‖ ^ 2 = ∑ i, (t i x) ^ 2 := by
      have hc : ∀ i, ⟪b i, w_tr⟫_ℝ = t i x := fun i ↦ by
        simp only [w_tr, inner_sum, real_inner_smul_right, OrthonormalBasis.inner_eq_ite]
        simp
      simpa [hc, real_inner_self_eq_norm_sq] using (b.sum_sq_inner_right w_tr).symm
    rw [← hw_norm, hw_split, norm_add_sq_real, real_inner_smul_right, hνx, hgT_orth, mul_zero]
    nlinarith [sq_nonneg ‖f_tr x • smoothOutwardNormal ψ x‖]
  have hσ_le : 2 * σ * ‖gT_tr x‖ ^ 2 ≤ 2 * max σ 0 * ∑ i, (t i x) ^ 2 := by
    calc 2 * σ * ‖gT_tr x‖ ^ 2
        ≤ 2 * max σ 0 * ‖gT_tr x‖ ^ 2 := by
            nlinarith [le_max_left σ 0, sq_nonneg ‖gT_tr x‖]
      _ ≤ 2 * max σ 0 * ∑ i, (t i x) ^ 2 :=
            mul_le_mul_of_nonneg_left hgT_le (by linarith [le_max_right σ 0])
  linarith

/-- **Uniform Bochner–Reilly `H^2` a priori estimate on smooth convex domains**:
for any `W^{3,2}(Ω₀)` solution `U₀` of `-Δ u₀ + Λ u₀ = F_dom` in `Ω₀` with `∂_ν u₀ = σ u₀` on
`∂Ω₀`, the `L²` Hessian norm is bounded with universal constant `bochnerReillyConst E r R`
depending only on `dim E`, `r`, and `R`. -/
theorem IsSmoothConvexDomain.norm_hessian_sq_le_of_robin_w32
    {Ω₀ : Opens (WithLp 2 (ℝ × E))} {ψ : WithLp 2 (ℝ × E) → ℝ} {r R : ℝ}
    (h : IsSmoothConvexDomain Ω₀ ψ r R) {L : ℝ≥0}
    (hΩ₀ : (Ω₀ : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L) (σ : ℝ)
    {F_dom u₀ : W1p volume Ω₀ 2}
    (hu₀ : ∀ v : W1p volume Ω₀ 2,
      robinBilinearForm hΩ₀ h.isBounded (robinShift E r R σ) σ u₀ v =
        ⟪W1p.value F_dom, W1p.value v⟫_ℝ)
    (U₀ : Wkp volume Ω₀ 2 3) (hU₀ : Wkp.value 3 U₀ = W1p.value u₀) :
    ‖Wkp.iteratedGradient 1 (Wkp.lowerOrder 2 U₀)‖ ^ 2 ≤
      2 * ‖robinShift E r R σ • W1p.value u₀ - W1p.value F_dom‖ ^ 2 +
        bochnerReillyConst E r R * (1 + max σ 0) ^ 2 * ‖W1p.gradient u₀‖ ^ 2 := by
  let b := stdOrthonormalBasis ℝ (WithLp 2 (ℝ × E))
  let Tr := W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ₀ h.isBounded
  obtain ⟨ν_ext, hν_cd, hν_cpt, U_nbhd, hU_open, hU_sub, hν_on⟩ :=
    h.exists_smooth_unitNormal_ext
  have hν_bdry : ∀ x ∈ frontier (Ω₀ : Set (WithLp 2 (ℝ × E))),
      ν_ext x = smoothOutwardNormal ψ x := fun x hx ↦ hν_on x (hU_sub hx)
  have hbr := wkp_bochner_reilly_identity h hΩ₀ σ hν_cd hU_open hU_sub hν_on U₀
  have htrH := trace_hessian_ae_eq_of_robin h hΩ₀ σ hu₀ U₀ hU₀
  have hbc := robin_normalDeriv_trace_ae_eq h hΩ₀ σ hν_cd hν_cpt hν_bdry hu₀ U₀ hU₀
  have hbdry_ge :=
    bochner_reilly_bdry_lower_bound h hΩ₀ σ hν_cd hU_open hU_sub hν_on U₀ hU₀ hbc
  have hlow1 : Wkp.lowerOrder 1 (Wkp.lowerOrder 2 U₀) = u₀ :=
    W1p.ext_value (((Wkp.value_one _).symm.trans (Wkp.value_succ 1 _).symm).trans
      ((Wkp.value_succ 2 U₀).symm.trans hU₀))
  have hΔ_norm : (∫ x in (Ω₀ : Set (WithLp 2 (ℝ × E))),
        (LinearMap.trace ℝ (WithLp 2 (ℝ × E))
          (Wkp.iteratedGradient 1 (Wkp.lowerOrder 2 U₀) x :
            WithLp 2 (ℝ × E) →ₗ[ℝ] WithLp 2 (ℝ × E))) ^ 2) =
      ‖robinShift E r R σ • W1p.value u₀ - W1p.value F_dom‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [htrH, Lp.coeFn_sub (robinShift E r R σ • W1p.value u₀) (W1p.value F_dom),
      Lp.coeFn_smul (robinShift E r R σ) (W1p.value u₀)] with x h1 h2 h3
    rw [h1, h2, Pi.sub_apply, h3, Pi.smul_apply, smul_eq_mul, RCLike.inner_apply,
      conj_trivial, sq]
  let M : ℝ := 1 + max σ 0
  have hM1 : 1 ≤ M := by linarith [le_max_right σ 0]
  have hM0 : 0 < M := by linarith
  have hr0 : 0 < r := h.hr
  have hR0 : 0 < R := h.R_pos
  let ε : ℝ := r / (4 * R * M)
  have hε : 0 < ε := div_pos hr0 (mul_pos (mul_pos (by norm_num) hR0) hM0)
  have hsum_val : (∑ i, ‖W1p.value (wkpPartial1L (b i) (Wkp.lowerOrder 2 U₀))‖ ^ 2) =
      ‖W1p.gradient u₀‖ ^ 2 := by
    have hgrad_eq : Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 (Wkp.lowerOrder 2 U₀)) =
        W1p.gradient u₀ := by
      rw [Wkp.iteratedGradient_zero]; exact congrArg W1p.gradient hlow1
    have h1 : ∀ i, ‖W1p.value (wkpPartial1L (b i) (Wkp.lowerOrder 2 U₀))‖ ^ 2 =
        ∫ x in (Ω₀ : Set (WithLp 2 (ℝ × E))),
          ⟪b i, W1p.gradient u₀ x⟫_ℝ ^ 2 := fun i ↦ by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [wkpPartial1L_value_ae (b i) (Wkp.lowerOrder 2 U₀)] with x hx
      rw [hx, hgrad_eq, RCLike.inner_apply, conj_trivial, sq]
    simp_rw [h1]
    rw [← integral_finsetSum Finset.univ (f := fun i x ↦ ⟪b i, W1p.gradient u₀ x⟫_ℝ ^ 2)
      fun i _ ↦ by
        have hm := (Lp.memLp (W1p.value (wkpPartial1L (b i) (Wkp.lowerOrder 2 U₀)))).integrable_sq
        refine hm.congr ?_
        filter_upwards [wkpPartial1L_value_ae (b i) (Wkp.lowerOrder 2 U₀)] with x hx
        rw [hx, hgrad_eq]]
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simpa [real_inner_self_eq_norm_sq] using b.sum_sq_inner_right (W1p.gradient u₀ x)
  have htr_sum_le : r * (∑ i, ‖Tr (wkpPartial1L (b i) (Wkp.lowerOrder 2 U₀))‖ ^ 2) ≤
      ((Module.finrank ℝ (WithLp 2 (ℝ × E)) : ℝ) + R / ε) * ‖W1p.gradient u₀‖ ^ 2 +
        (R * ε) *
          (∑ i, ‖W1p.gradient (wkpPartial1L (b i) (Wkp.lowerOrder 2 U₀))‖ ^ 2) := by
    rw [Finset.mul_sum, ← hsum_val, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦
      norm_frontierTrace_sq_le_of_isSmoothConvexDomain h hΩ₀ hε
        (wkpPartial1L (b i) (Wkp.lowerOrder 2 U₀))
  let S_H : ℝ := ∑ i, ‖W1p.gradient (wkpPartial1L (b i) (Wkp.lowerOrder 2 U₀))‖ ^ 2
  have hSH_nn : 0 ≤ S_H := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hstep : S_H ≤ ‖robinShift E r R σ • W1p.value u₀ - W1p.value F_dom‖ ^ 2 +
      (2 * max σ 0 / r) *
        (((Module.finrank ℝ (WithLp 2 (ℝ × E)) : ℝ) + R / ε) * ‖W1p.gradient u₀‖ ^ 2 +
          (R * ε) * S_H) := by
    have h1 : S_H ≤ ‖robinShift E r R σ • W1p.value u₀ - W1p.value F_dom‖ ^ 2 +
        2 * max σ 0 * (∑ i, ‖Tr (wkpPartial1L (b i) (Wkp.lowerOrder 2 U₀))‖ ^ 2) := by
      linarith [hbr, hΔ_norm, hbdry_ge]
    have h2 : 2 * max σ 0 * (∑ i, ‖Tr (wkpPartial1L (b i) (Wkp.lowerOrder 2 U₀))‖ ^ 2) =
        (2 * max σ 0 / r) *
          (r * ∑ i, ‖Tr (wkpPartial1L (b i) (Wkp.lowerOrder 2 U₀))‖ ^ 2) := by
      field_simp [hr0.ne']
    have h2m : 0 ≤ 2 * max σ 0 / r :=
      div_nonneg (mul_nonneg (by norm_num) (le_max_right σ 0)) hr0.le
    have h3 := mul_le_mul_of_nonneg_left htr_sum_le h2m
    linarith
  have hcoeff_S : (2 * max σ 0 / r) * (R * ε) ≤ 1 / 2 := by
    have hRe : R * ε = r / (4 * M) := by
      dsimp only [ε]
      field_simp [hR0.ne', hM0.ne']
    rw [hRe]
    have hsimp : (2 * max σ 0 / r) * (r / (4 * M)) = max σ 0 / (2 * M) := by
      field_simp [hr0.ne', hM0.ne']; ring
    rw [hsimp, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [le_max_right σ 0]
  have hcoeff_g : (2 * max σ 0 / r) *
        ((Module.finrank ℝ (WithLp 2 (ℝ × E)) : ℝ) + R / ε) ≤
      (1 / 2) * (bochnerReillyConst E r R * M ^ 2) := by
    have hRdiv : R / ε = 4 * R ^ 2 * M / r := by
      dsimp only [ε]
      field_simp [hr0.ne', hR0.ne', hM0.ne']
    rw [hRdiv, bochnerReillyConst_def]
    have hdim_nn : (0 : ℝ) ≤ (Module.finrank ℝ (WithLp 2 (ℝ × E)) : ℝ) :=
      Nat.cast_nonneg _
    have hdim_le : (Module.finrank ℝ (WithLp 2 (ℝ × E)) : ℝ) ≤
        (Module.finrank ℝ (WithLp 2 (ℝ × E)) : ℝ) * M :=
      le_mul_of_one_le_right hdim_nn hM1
    have hbr_le : (Module.finrank ℝ (WithLp 2 (ℝ × E)) : ℝ) + 4 * R ^ 2 * M / r ≤
        ((Module.finrank ℝ (WithLp 2 (ℝ × E)) : ℝ) + 4 * R ^ 2 / r) * M := by
      have hring : ((Module.finrank ℝ (WithLp 2 (ℝ × E)) : ℝ) + 4 * R ^ 2 / r) * M =
          (Module.finrank ℝ (WithLp 2 (ℝ × E)) : ℝ) * M + 4 * R ^ 2 * M / r := by ring
      linarith
    have hms : 2 * max σ 0 / r ≤ 2 * M / r := by
      apply div_le_div_of_nonneg_right _ hr0.le
      linarith
    calc (2 * max σ 0 / r) * ((Module.finrank ℝ (WithLp 2 (ℝ × E)) : ℝ) + 4 * R ^ 2 * M / r)
        ≤ (2 * M / r) *
            (((Module.finrank ℝ (WithLp 2 (ℝ × E)) : ℝ) + 4 * R ^ 2 / r) * M) :=
          mul_le_mul hms hbr_le (by positivity) (by positivity)
      _ = (1 / 2) * ((4 / r) * ((Module.finrank ℝ (WithLp 2 (ℝ × E)) : ℝ) + 4 * R ^ 2 / r) *
            M ^ 2) := by ring
  have hSH_bound : S_H ≤ 2 * ‖robinShift E r R σ • W1p.value u₀ - W1p.value F_dom‖ ^ 2 +
      bochnerReillyConst E r R * M ^ 2 * ‖W1p.gradient u₀‖ ^ 2 := by
    have hA : (2 * max σ 0 / r) * (R * ε) * S_H ≤ (1 / 2) * S_H :=
      mul_le_mul_of_nonneg_right hcoeff_S hSH_nn
    have hB : (2 * max σ 0 / r) * ((Module.finrank ℝ (WithLp 2 (ℝ × E)) : ℝ) + R / ε) *
          ‖W1p.gradient u₀‖ ^ 2 ≤
        (1 / 2) * (bochnerReillyConst E r R * M ^ 2) * ‖W1p.gradient u₀‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hcoeff_g (sq_nonneg _)
    linarith
  have hH_le_SH : ‖Wkp.iteratedGradient 1 (Wkp.lowerOrder 2 U₀)‖ ^ 2 ≤ S_H := by
    have hint_i : ∀ i, Integrable
        (fun x ↦ ‖Wkp.iteratedGradient 1 (Wkp.lowerOrder 2 U₀) x (b i)‖ ^ 2)
        (volume.restrict (Ω₀ : Set (WithLp 2 (ℝ × E)))) := fun i ↦ by
      have hm := (memLp_two_iff_integrable_sq_norm
        (Lp.aestronglyMeasurable (W1p.gradient (wkpPartial1L (b i) (Wkp.lowerOrder 2 U₀))))).1
        (Lp.memLp _)
      refine hm.congr ?_
      filter_upwards [wkpPartial1L_gradient_ae (b i) (Wkp.lowerOrder 2 U₀)] with x hx
      rw [hx]
    have hHS_eq : S_H = ∫ x in (Ω₀ : Set (WithLp 2 (ℝ × E))),
        ∑ i, ‖Wkp.iteratedGradient 1 (Wkp.lowerOrder 2 U₀) x (b i)‖ ^ 2 := by
      have hi : ∀ i, ‖W1p.gradient (wkpPartial1L (b i) (Wkp.lowerOrder 2 U₀))‖ ^ 2 =
          ∫ x in (Ω₀ : Set (WithLp 2 (ℝ × E))),
            ‖Wkp.iteratedGradient 1 (Wkp.lowerOrder 2 U₀) x (b i)‖ ^ 2 := fun i ↦ by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [wkpPartial1L_gradient_ae (b i) (Wkp.lowerOrder 2 U₀)] with x hx
        rw [hx, real_inner_self_eq_norm_sq]
      dsimp only [S_H]
      simp_rw [hi]
      exact (integral_finsetSum Finset.univ
        (f := fun i x ↦ ‖Wkp.iteratedGradient 1 (Wkp.lowerOrder 2 U₀) x (b i)‖ ^ 2)
        fun i _ ↦ hint_i i).symm
    rw [hHS_eq]
    exact lp_norm_sq_le_integral_of_ae_le (Wkp.iteratedGradient 1 (Wkp.lowerOrder 2 U₀))
      (integrable_finsetSum _ fun i _ ↦ hint_i i)
      (Filter.Eventually.of_forall fun x ↦ opNorm_sq_le_sum_norm_sq b _)
  exact hH_le_SH.trans hSH_bound

end StrongRobinPDE

end TauCeti
