/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.BandoMabuchi.EigenOneSpace
public import PaperLib.Geometry.ComplexGeometricAnalysis.BandoMabuchi.SchauderEstimate
public import PaperLib.Geometry.ComplexGeometricAnalysis.BandoMabuchi.SmoothApprox
public import TauCeti.Analysis.Normed.Operator.Compact.RieszTheory

import PaperLib.Geometry.Riemannian.EllipticRegularity

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Operator.Banach
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem
import TauCeti.Geometry.Manifold.Riemannian.Hessian.WithMetric
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.WithMetric
import TauCeti.MeasureTheory.Integral.ContinuousMap

/-!
# Elliptic Invertibility in `C^{2,α}(M)` and Kähler Linearized Operators

Global Schauder–Fredholm invertibility of `-(1/2) Δ_g + c` on Hölder Banach spaces
`ManifoldC2Alpha A α →L[ℝ] ManifoldC0Alpha A α` (`0 < α < 1`) over a compact smooth Riemannian
manifold `(M, g)` without boundary, and Kähler specializations for the Bando–Mabuchi continuity
method (`kahlerLinearOp`, `kahlerLinearOpEquivOfContinuityEq`, `kahlerLinearOpOneOrthoEquiv`,
`bifurcationDerivEquiv`).
-/

@[expose] public section
noncomputable section

open Bundle CovariantDerivative FiberBundle Filter MeasureTheory Metric Set TopologicalSpace
open PaperLib.Geometry.Complex (IsKahlerEinstein)
open scoped BoundedContinuousFunction ContDiff InnerProductSpace Manifold Matrix NNReal
open scoped RealInnerProductSpace TauCeti.ComplexManifold Topology

namespace TauCeti
namespace BandoMabuchi

/-! ### Part 1: Fredholm Alternative and Compact-Operator Helpers -/

section FredholmHelpers

/-- **Fredholm alternative**: if `K : X →L[ℝ] X` is compact on a real normed space `X` and `id - K`
is injective, then `id - K` is bijective. -/
theorem bijective_one_sub_of_injective_of_isCompactOperator {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {K : X →L[ℝ] X}
    (hK : IsCompactOperator K) (hinj : Function.Injective (ContinuousLinearMap.id ℝ X - K)) :
    Function.Bijective (ContinuousLinearMap.id ℝ X - K) := by
  refine ⟨hinj, fun y ↦ ?_⟩
  let T : X →L[ℝ] X := 1 - K
  have hT_eq (z : X) : (T : X →ₗ[ℝ] X) z = (ContinuousLinearMap.id ℝ X - K) z := rfl
  have hT_inj : Function.Injective (T : X →ₗ[ℝ] X) := fun _ _ h ↦ hinj (by simpa [← hT_eq] using h)
  have hpow_inj (n : ℕ) : Function.Injective ((T : X →ₗ[ℝ] X) ^ n) := by
    induction n with
    | zero => simpa using Function.injective_id
    | succ n ih => rw [pow_succ, Module.End.mul_eq_comp]; exact ih.comp hT_inj
  obtain ⟨p, hp⟩ := hK.exists_range_pow_succ_eq_one_sub
  obtain ⟨x, hx⟩ : ((T : X →ₗ[ℝ] X) ^ p) y ∈ LinearMap.range ((T : X →ₗ[ℝ] X) ^ (p + 1)) := by
    rw [hp]; exact ⟨y, rfl⟩
  refine ⟨x, ?_⟩; rw [← hT_eq]
  exact hpow_inj p (by simpa only [pow_succ, Module.End.mul_eq_comp, LinearMap.comp_apply] using hx)

private theorem isCompactOperator_smulRight {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (L : X →L[ℝ] ℝ) (y : Y) :
    IsCompactOperator ⇑(L.smulRight y) := by
  have hfac : (L.smulRight y : X → Y) = (ContinuousLinearMap.toSpanSingleton ℝ y).comp L := by
    funext x; simp [ContinuousLinearMap.smulRight_apply]
  rw [hfac]
  exact (isCompactOperator_of_locallyCompactSpace_dom L).clm_comp
    (ContinuousLinearMap.toSpanSingleton ℝ y)

private theorem isCompactOperator_finset_sum {ι X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (s : Finset ι) (f : ι → X →L[ℝ] Y) (hf : ∀ i ∈ s, IsCompactOperator ⇑(f i)) :
    IsCompactOperator ⇑(∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isCompactOperator_zero (M₁ := X) (M₂ := Y)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem tendsto_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {l : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (l i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem integral_finset_sum_real {ι X : Type*} [MeasurableSpace X] {μ : Measure X}
    (s : Finset ι) (f : ι → X → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  have hint : ∀ t : Finset ι, (∀ i ∈ t, Integrable (f i) μ) →
      Integrable (fun x ↦ ∑ i ∈ t, f i x) μ := by
    intro t; induction t using Finset.induction_on with
    | empty => intro _; simp only [Finset.sum_empty]; exact integrable_zero X ℝ μ
    | insert a t ha ih =>
      intro ht; simp_rw [Finset.sum_insert ha]
      exact (ht a (Finset.mem_insert_self a t)).add
        (ih fun i hi ↦ ht i (Finset.mem_insert_of_mem hi))
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (hint s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private theorem basis_smooth_sum_apply {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] {V : Submodule ℝ C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯}
    {k : ℕ} (b : Module.Basis (Fin k) ℝ V) {v : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯} (hv : v ∈ V)
    (x : M) : v x = ∑ j : Fin k, b.repr ⟨v, hv⟩ j * (b j).1 x := by
  have hsub : v x = (∑ j : Fin k, b.repr ⟨v, hv⟩ j • b j).1 x :=
    congrArg (fun w : V ↦ w.1 x) (b.sum_repr ⟨v, hv⟩).symm
  rw [hsub]
  have haux : ∀ s : Finset (Fin k),
      (∑ j ∈ s, b.repr ⟨v, hv⟩ j • b j).1 x = ∑ j ∈ s, b.repr ⟨v, hv⟩ j * (b j).1 x := by
    classical
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Submodule.coe_add, ContMDiffMap.coe_add,
        Pi.add_apply, SetLike.val_smul, ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul, ih]
  exact haux Finset.univ

end FredholmHelpers

/-! ### Part 2: Maximum Principle, `-(1/2) Δ_g + 1` Invertibility, and Fredholm Theory -/
section GeneralRiemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

/-- The linear Schrödinger operator `u ↦ -(1/2) Δ_g u + c u` on Hölder spaces. -/
def schrodingerOp (A : PrecompactAtlas E M) (α : ℝ≥0) (hα1 : α ≤ 1) (c : ℝ) :
    ManifoldC2Alpha A α →L[ℝ] ManifoldC0Alpha A α :=
  (-(2⁻¹ : ℝ)) • laplaceBeltramiCLM A α hα1 + c • ManifoldC2Alpha.toC0Alpha A α hα1

theorem schrodingerOp_apply (A : PrecompactAtlas E M) (α : ℝ≥0) (hα1 : α ≤ 1) (c : ℝ)
    (u : ManifoldC2Alpha A α) (x : M) :
    schrodingerOp A α hα1 c u x =
      -(2⁻¹ : ℝ) * TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E) u x + c * u x := by
  change ((-(2⁻¹ : ℝ)) • laplaceBeltramiCLM A α hα1 u +
    c • ManifoldC2Alpha.toC0Alpha A α hα1 u) x = _
  rw [ManifoldC0Alpha.add_apply, ManifoldC0Alpha.smul_apply, ManifoldC0Alpha.smul_apply,
    laplaceBeltramiCLM_apply, ManifoldC2Alpha.toC0Alpha_apply]

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
/-- At an interior local maximum of a `C^2` function, the second Fréchet derivative is negative
semidefinite. -/
private theorem second_fderiv_nonpos_of_isLocalMax {U : Set E} (hU : IsOpen U) {g : E → ℝ}
    (hg : ContDiffOn ℝ 2 g U) {y : E} (hy : y ∈ U) (hmax : IsLocalMax g y) (v : E) :
    fderiv ℝ (fderiv ℝ g) y v v ≤ 0 := by
  by_contra hpos; push Not at hpos
  let γ : ℝ → E := fun t ↦ y + t • v; let h : ℝ → ℝ := fun t ↦ g (γ t)
  have hγ0 : γ 0 = y := by simp [γ]
  have hγ_tend : Tendsto γ (𝓝 (0 : ℝ)) (𝓝 y) := by
    have hc : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
    simpa only [hγ0] using (hc.continuousAt (x := (0 : ℝ))).tendsto
  have hγ_mem : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ U := hγ_tend (hU.mem_nhds hy)
  have hmax_h : IsLocalMax h 0 := by
    filter_upwards [hγ_tend.eventually hmax] with t ht; simpa only [h, hγ0] using ht
  have hγ_hasDeriv (t : ℝ) : HasDerivAt γ v t := by
    simpa only [γ, zero_add, one_smul] using (hasDerivAt_const t y).fun_add
      ((hasDerivAt_id' t).smul_const v)
  have hfd_eq (t : ℝ) (ht : γ t ∈ U) : HasDerivAt h (fderiv ℝ g (γ t) v) t :=
    (((hg.contDiffAt (hU.mem_nhds ht)).differentiableAt (by norm_num)).hasFDerivAt).comp_hasDerivAt
      t (hγ_hasDeriv t)
  let h' : ℝ → ℝ := fun t ↦ fderiv ℝ g (γ t) v
  have hh'0 : h' 0 = 0 := by simp [h', hγ0, hmax.fderiv_eq_zero]
  have hh'_deriv : HasDerivAt h' (fderiv ℝ (fderiv ℝ g) y v v) 0 := by
    have hd2 : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) y) y :=
      (((hg.fderiv_of_isOpen hU (by norm_num)).contDiffAt (hU.mem_nhds hy)).differentiableAt
        one_ne_zero).hasFDerivAt
    have hd2v : HasFDerivAt (fun z : E ↦ fderiv ℝ g z v)
        ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ g) y)) (γ 0) := by
      rw [hγ0]; exact (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp y hd2
    simpa only [h', Function.comp_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply] using hd2v.comp_hasDerivAt (0 : ℝ) (hγ_hasDeriv 0)
  have hpos_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < h' t := by
    filter_upwards [hh'_deriv.tendsto_slope_zero_right (Ioi_mem_nhds hpos),
      self_mem_nhdsWithin] with t ht ht0
    have hpos_t : 0 < t := ht0
    have ht' : 0 < t⁻¹ * h' t := by
      simpa only [mem_preimage, mem_Ioi, zero_add, hh'0, sub_zero, smul_eq_mul] using ht
    have hmul : 0 < t * (t⁻¹ * h' t) := mul_pos hpos_t ht'
    rwa [← mul_assoc, mul_inv_cancel₀ hpos_t.ne', one_mul] at hmul
  have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), γ t ∈ U := nhdsWithin_le_nhds hγ_mem
  have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), h t ≤ h 0 := nhdsWithin_le_nhds hmax_h
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 (hpos_ev.and (h1.and h2))
  let t₁ : ℝ := δ / 2; have ht₁_pos : 0 < t₁ := half_pos hδ
  have hmb : ∀ s : ℝ, 0 < s → s ≤ t₁ → s ∈ ball (0 : ℝ) δ ∩ Ioi 0 := fun s hs0 hs1 ↦
    ⟨by rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs0]; dsimp only [t₁] at hs1; linarith,
      hs0⟩
  have hIcc : ∀ s ∈ Icc (0 : ℝ) t₁, γ s ∈ U := fun s hs ↦
    (eq_or_lt_of_le hs.1).elim (fun h0 ↦ h0 ▸ hγ0.symm ▸ hy) fun hp ↦ (hball (hmb s hp hs.2)).2.1
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope h h' ht₁_pos
    (fun s hs ↦ (hfd_eq s (hIcc s hs)).continuousAt.continuousWithinAt)
    (fun s hs ↦ hfd_eq s (hIcc s (Ioo_subset_Icc_self hs)))
  have hc_pos : 0 < h' c := (hball (hmb c hc_mem.1 hc_mem.2.le)).1
  have ht₁_le : h t₁ ≤ h 0 := (hball (hmb t₁ ht₁_pos le_rfl)).2.2
  rw [sub_zero] at hc_eq
  linarith [div_nonpos_of_nonpos_of_nonneg (show h t₁ - h 0 ≤ 0 by linarith) ht₁_pos.le]

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
private theorem sum_posDef_mul_bilin_nonpos {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) (b : Fin d → E) (H : E →L[ℝ] E →L[ℝ] ℝ) (hH : ∀ v : E, H v v ≤ 0) :
    ∑ k : Fin d, ∑ j : Fin d, A k j * H (b k) (b j) ≤ 0 := by
  let U : Matrix (Fin d) (Fin d) ℝ := hA.isHermitian.eigenvectorUnitary
  let ev : Fin d → ℝ := hA.isHermitian.eigenvalues
  have hA_eq : ∀ k j : Fin d, A k j = ∑ r : Fin d, ev r * U k r * U j r := fun k j ↦ by
    have hspec := congrArg (fun N : Matrix (Fin d) (Fin d) ℝ ↦ N k j)
      hA.isHermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hspec
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_apply, star_trivial, Function.comp_apply, RCLike.ofReal_real_eq_id,
      id_eq, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hspec
    rw [hspec]; exact Finset.sum_congr rfl fun r _ ↦ by ring
  have hrew : ∑ k : Fin d, ∑ j : Fin d, A k j * H (b k) (b j) =
      ∑ r : Fin d, ev r * H (∑ k : Fin d, U k r • b k) (∑ j : Fin d, U j r • b j) :=
    calc ∑ k : Fin d, ∑ j : Fin d, A k j * H (b k) (b j)
        = ∑ k : Fin d, ∑ j : Fin d, ∑ r : Fin d, ev r * U k r * U j r * H (b k) (b j) :=
          Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by
            rw [hA_eq k j, Finset.sum_mul]
      _ = ∑ k : Fin d, ∑ r : Fin d, ∑ j : Fin d, ev r * U k r * U j r * H (b k) (b j) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ r : Fin d, ∑ k : Fin d, ∑ j : Fin d, ev r * U k r * U j r * H (b k) (b j) :=
          Finset.sum_comm
      _ = ∑ r : Fin d, ev r * H (∑ k : Fin d, U k r • b k) (∑ j : Fin d, U j r • b j) := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hrew]
  exact Finset.sum_nonpos fun r _ ↦ mul_nonpos_of_nonneg_of_nonpos (hA.eigenvalues_pos r).le (hH _)

/-- **Pointwise second-derivative maximum principle**: at any local maximum `x₀` of a `C^2`
function `u : M → ℝ`, the Laplace–Beltrami operator satisfies `Δ_g u x₀ ≤ 0`. -/
theorem laplaceBeltrami_nonpos_of_isLocalMax {u : M → ℝ}
    (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 u) {x₀ : M} (hmax : IsLocalMax u x₀) :
    TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E) u x₀ ≤ 0 := by
  let _ : IsManifold 𝓘(ℝ, E) 1 M := IsManifold.of_le (WithTop.coe_le_coe.2 le_top)
  let e := extChartAt 𝓘(ℝ, E) x₀; let y₀ : E := e x₀
  have hy₀ : y₀ ∈ e.target := mem_extChartAt_target x₀
  have he_symm_y₀ : e.symm y₀ = x₀ := e.left_inv (mem_extChartAt_source x₀)
  have hcomp := laplaceBeltrami_comp_symm_eq (E := E) x₀ hu hy₀; rw [he_symm_y₀] at hcomp
  have hg_cd : ContDiffOn ℝ 2 (u ∘ e.symm) e.target :=
    contMDiffOn_iff_contDiffOn.mp (hu.comp_contMDiffOn
      ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) x₀).of_le (WithTop.coe_le_coe.2 le_top)))
  have hmax_g : IsLocalMax (u ∘ e.symm) y₀ := by
    have hcont : ContinuousAt e.symm y₀ := (continuousOn_extChartAt_symm (I := 𝓘(ℝ, E))
      x₀).continuousAt ((isOpen_extChartAt_target x₀).mem_nhds hy₀)
    have htend : Tendsto e.symm (𝓝 y₀) (𝓝 x₀) := by simpa only [he_symm_y₀] using hcont.tendsto
    filter_upwards [htend.eventually hmax] with y hy
    simpa only [Function.comp_apply, he_symm_y₀] using hy
  have hA_pos : (Riemannian.Tensor.chartInvGramMatrix (I := 𝓘(ℝ, E)) x₀ x₀).PosDef := by
    rw [Riemannian.Tensor.chartInvGramMatrix_def]
    exact (Riemannian.Tensor.posDef_chartGramMatrix (I := 𝓘(ℝ, E)) x₀
      (by rw [TangentBundle.trivializationAt_baseSet]; exact mem_chart_source E x₀)).inv
  rw [hcomp, hmax_g.fderiv_eq_zero]
  simp only [zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
  have hA_eq (k j) : laplaceCoeffA (E := E) x₀ y₀ k j =
      Riemannian.Tensor.chartInvGramMatrix (I := 𝓘(ℝ, E)) x₀ x₀ k j := by
    change Riemannian.Tensor.chartInvGramMatrix (I := 𝓘(ℝ, E)) x₀ (e.symm y₀) k j = _
    rw [he_symm_y₀]
  simp_rw [hA_eq]
  exact sum_posDef_mul_bilin_nonpos hA_pos (Module.finBasis ℝ E)
    (fderiv ℝ (fderiv ℝ (u ∘ e.symm)) y₀)
    (second_fderiv_nonpos_of_isLocalMax (isOpen_extChartAt_target x₀) hg_cd hy₀ hmax_g)

/-- **Maximum principle for `-(1/2) Δ_g + 1`**: `|u x| ≤ c0Norm (schrodingerOp A α hα1 1 u)`. -/
theorem abs_le_c0Norm_schrodinger_one [CompactSpace M]
    (A : PrecompactAtlas E M) {α : ℝ≥0} (hα1 : α ≤ 1) (u : ManifoldC2Alpha A α) (x : M) :
    |u x| ≤ c0Norm (schrodingerOp A α hα1 1 u) := by
  obtain ⟨xMax, _, hxMax⟩ := isCompact_univ.exists_isMaxOn ⟨x, mem_univ x⟩ u.continuous.continuousOn
  obtain ⟨xMin, _, hxMin⟩ := isCompact_univ.exists_isMinOn ⟨x, mem_univ x⟩ u.continuous.continuousOn
  have hΔmax : TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E) u xMax ≤ 0 :=
    laplaceBeltrami_nonpos_of_isLocalMax u.contMDiff_two
      (Filter.Eventually.of_forall fun y ↦ hxMax (mem_univ y))
  have hΔmin : 0 ≤ TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E) u xMin := by
    have hle := laplaceBeltrami_nonpos_of_isLocalMax u.contMDiff_two.neg
      (Filter.Eventually.of_forall fun y ↦ neg_le_neg (hxMin (mem_univ y)))
    let _ : IsManifold 𝓘(ℝ, E) 2 M := IsManifold.of_le (WithTop.coe_le_coe.2 le_top)
    let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
      IsContMDiffRiemannianBundle.of_le (WithTop.coe_le_coe.2 le_top)
    have h1 := TauCeti.Manifold.laplaceBeltrami_smul (I := 𝓘(ℝ, E)) (-1 : ℝ) u.contMDiff_two xMin
    rw [show ((-1 : ℝ) • (u : M → ℝ)) = fun y ↦ -u y from funext fun _ ↦ by simp] at h1; linarith
  have hbd (y : M) : |schrodingerOp A α hα1 1 u y| ≤ c0Norm (schrodingerOp A α hα1 1 u) :=
    le_csSup ⟨‖schrodingerOp A α hα1 1 u‖, by
      rintro _ ⟨z, rfl⟩; exact (schrodingerOp A α hα1 1 u).abs_apply_le_norm z⟩ ⟨y, rfl⟩
  have h1 := (le_abs_self _).trans (hbd xMax); rw [schrodingerOp_apply] at h1
  have h2 := (neg_le_abs _).trans (hbd xMin); rw [schrodingerOp_apply] at h2
  have hleMax : u x ≤ u xMax := hxMax (mem_univ x); have hgeMin : u xMin ≤ u x := hxMin (mem_univ x)
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem c0Norm_le_c0Norm_schrodinger_one [CompactSpace M]
    (A : PrecompactAtlas E M) {α : ℝ≥0} (hα1 : α ≤ 1) (u : ManifoldC2Alpha A α) :
    c0Norm u ≤ c0Norm (schrodingerOp A α hα1 1 u) :=
  c0Norm_le_of_forall_abs_le (c0Norm_nonneg _) (abs_le_c0Norm_schrodinger_one A hα1 u)

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
/-- Interpolation of the `C^{0,α}` norm between `C^{2,α}` and `C^0` for `α < 1`. -/
private theorem exists_toC0Alpha_norm_le_eps (A : PrecompactAtlas E M) {α : ℝ≥0}
    (hα1 : α < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ManifoldC2Alpha A α,
      ‖ManifoldC2Alpha.toC0Alpha A α hα1.le u‖ ≤ ε * ‖u‖ + C * c0Norm u := by
  have h1mα : 0 < 1 - (α : ℝ) := sub_pos.2 (by exact_mod_cast hα1)
  let r : ℝ := ε ^ ((1 - (α : ℝ))⁻¹)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hε _
  have hr_pow : r ^ (1 - (α : ℝ)) = ε := by
    dsimp only [r]; rw [← Real.rpow_mul hε.le, inv_mul_cancel₀ h1mα.ne', Real.rpow_one]
  refine ⟨1 + 2 / r ^ (α : ℝ), by positivity, fun u ↦ ?_⟩
  have hu_nn := norm_nonneg u; have hc0_nn := c0Norm_nonneg u
  refine (ManifoldC0Alpha.norm_le_iff (by positivity)).2 fun i ↦ ?_
  rw [HolderSpace.norm_def]
  have hval_eq (y : ↥(A.innerClosedBall i)) :
      (ManifoldC2Alpha.toC0Alpha A α hα1.le u).chartVal i y = u.chartVal i y := by
    rw [ManifoldC0Alpha.chartVal_apply, ManifoldC2Alpha.toC0Alpha_apply,
      ManifoldC2Alpha.chartVal_apply]
  have hsup : ‖((ManifoldC2Alpha.toC0Alpha A α hα1.le u).chartVal i).toBoundedContinuousFunction‖ ≤
      c0Norm u := (BoundedContinuousFunction.norm_le hc0_nn).2 fun y ↦ by
    rw [HolderSpace.toBoundedContinuousFunction_apply, hval_eq y, ManifoldC2Alpha.chartVal_apply,
      Real.norm_eq_abs]; exact abs_apply_le_c0Norm_c2 u _
  have hhol : (nnHolderNorm α
      (((ManifoldC2Alpha.toC0Alpha A α hα1.le u).chartVal i).toBoundedContinuousFunction :
        ↥(A.innerClosedBall i) → ℝ) : ℝ) ≤ ε * ‖u‖ + (2 / r ^ (α : ℝ)) * c0Norm u := by
    refine nnHolderNorm_coe_le_of_forall (by positivity) fun y z ↦ ?_
    rw [HolderSpace.toBoundedContinuousFunction_apply,
      HolderSpace.toBoundedContinuousFunction_apply, hval_eq y, hval_eq z]
    by_cases hdist : r ≤ dist y z
    · have habs : dist (u.chartVal i y) (u.chartVal i z) ≤ 2 * c0Norm u := by
        rw [Real.dist_eq, ManifoldC2Alpha.chartVal_apply, ManifoldC2Alpha.chartVal_apply]
        linarith [abs_sub (u ((A.chart i).symm y)) (u ((A.chart i).symm z)),
          abs_apply_le_c0Norm_c2 u ((A.chart i).symm y),
          abs_apply_le_c0Norm_c2 u ((A.chart i).symm z)]
      have hpow : r ^ (α : ℝ) ≤ dist y z ^ (α : ℝ) := Real.rpow_le_rpow hr_pos.le hdist α.coe_nonneg
      have hrα_pos : 0 < r ^ (α : ℝ) := Real.rpow_pos_of_pos hr_pos _
      calc dist (u.chartVal i y) (u.chartVal i z) ≤ 2 * c0Norm u := habs
        _ = (2 / r ^ (α : ℝ)) * c0Norm u * r ^ (α : ℝ) := by field_simp [hrα_pos.ne']
        _ ≤ (2 / r ^ (α : ℝ)) * c0Norm u * dist y z ^ (α : ℝ) := by gcongr
        _ ≤ (ε * ‖u‖ + (2 / r ^ (α : ℝ)) * c0Norm u) * dist y z ^ (α : ℝ) :=
            mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)
    · push Not at hdist
      have hlip : dist (u.chartVal i y) (u.chartVal i z) ≤ ‖u‖ * dist y z :=
        ((ManifoldC2Alpha.lipschitzWith_chartVal u i).dist_le_mul y z).trans
          (mul_le_mul_of_nonneg_right (u.norm_chartFDeriv_le i) dist_nonneg)
      rcases eq_or_lt_of_le (dist_nonneg (x := y) (y := z)) with h0 | hpos
      · rw [← h0, mul_zero] at hlip; exact hlip.trans (by positivity)
      · have hsplit : dist y z = dist y z ^ (1 - (α : ℝ)) * dist y z ^ (α : ℝ) := by
          rw [← Real.rpow_add hpos, sub_add_cancel, Real.rpow_one]
        have hpow : dist y z ^ (1 - (α : ℝ)) ≤ ε :=
          hr_pow ▸ Real.rpow_le_rpow dist_nonneg hdist.le h1mα.le
        have h1 : ‖u‖ * dist y z ≤ ε * ‖u‖ * dist y z ^ (α : ℝ) := by
          conv_lhs => rw [hsplit]
          nlinarith [mul_nonneg hu_nn (Real.rpow_nonneg (dist_nonneg (x := y) (y := z)) (α : ℝ))]
        exact hlip.trans (h1.trans (mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_right (by positivity)) (by positivity)))
  linarith

/-- Global `C^{2,α}` a priori bound for `-(1/2) Δ_g + 1`. -/
theorem exists_schrodingerOne_bound [CompactSpace M]
    (A : PrecompactAtlas E M) {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ u : ManifoldC2Alpha A α,
      ‖u‖ ≤ K * ‖schrodingerOp A α hα1.le 1 u‖ := by
  obtain ⟨C, hC, hSch⟩ := exists_global_schauder_estimate A hα0 hα1
  obtain ⟨Cε, hCε, hInterp⟩ := exists_toC0Alpha_norm_le_eps A hα1 (ε := (4 * C)⁻¹) (by positivity)
  refine ⟨2 * C * (2 * Cε + 3), by positivity, fun u ↦ ?_⟩
  let f := schrodingerOp A α hα1.le 1 u
  have hΔ_eq : laplaceBeltramiCLM A α hα1.le u =
      (2 : ℝ) • (ManifoldC2Alpha.toC0Alpha A α hα1.le u - f) :=
    ManifoldC0Alpha.ext fun x ↦ by
      rw [laplaceBeltramiCLM_apply, ManifoldC0Alpha.smul_apply, ManifoldC0Alpha.sub_apply,
        ManifoldC2Alpha.toC0Alpha_apply, schrodingerOp_apply]; ring
  have hΔ_le : ‖laplaceBeltramiCLM A α hα1.le u‖ ≤
      2 * ‖ManifoldC2Alpha.toC0Alpha A α hα1.le u‖ + 2 * ‖f‖ := by
    rw [hΔ_eq, norm_smul, Real.norm_ofNat]
    linarith [norm_sub_le (ManifoldC2Alpha.toC0Alpha A α hα1.le u) f]
  have hc0_le : c0Norm u ≤ ‖f‖ :=
    (c0Norm_le_c0Norm_schrodinger_one A hα1.le u).trans f.c0Norm_le_norm
  have hstep : ‖u‖ ≤ (2⁻¹ : ℝ) * ‖u‖ + C * ((2 * Cε + 1) * ‖f‖ + 2 * ‖f‖) :=
    calc ‖u‖ ≤ C * (‖laplaceBeltramiCLM A α hα1.le u‖ + c0Norm u) := hSch u
      _ ≤ C * (2 * ((4 * C)⁻¹ * ‖u‖ + Cε * c0Norm u) + 2 * ‖f‖ + c0Norm u) := by
          gcongr; linarith [hInterp u]
      _ = (2⁻¹ : ℝ) * ‖u‖ + C * ((2 * Cε + 1) * c0Norm u + 2 * ‖f‖) := by
          field_simp [hC.ne']; ring
      _ ≤ (2⁻¹ : ℝ) * ‖u‖ + C * ((2 * Cε + 1) * ‖f‖ + 2 * ‖f‖) := by gcongr
  change ‖u‖ ≤ 2 * C * (2 * Cε + 3) * ‖f‖; linarith

section CompactInvert
variable [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]

/-- Bijectivity of `schrodingerOp A α hα1.le 1 : ManifoldC2Alpha A α →L[ℝ] ManifoldC0Alpha A α`. -/
theorem bijective_schrodingerOp_one (A : PrecompactAtlas E M) {α : ℝ≥0} (hα0 : 0 < α)
    (hα1 : α < 1) : Function.Bijective (schrodingerOp A α hα1.le 1) := by
  refine ⟨fun u v huv ↦ ?_, fun f ↦ ?_⟩
  · have hsub : schrodingerOp A α hα1.le 1 (u - v) = 0 := by rw [map_sub, huv, sub_self]
    have h0 : c0Norm (0 : ManifoldC0Alpha A α) = 0 :=
      le_antisymm (c0Norm_le_of_forall_abs_le le_rfl fun z ↦ by
        change |(0 : ManifoldC0Alpha A α) z| ≤ 0; rw [ManifoldC0Alpha.zero_apply, abs_zero])
        (c0Norm_nonneg _)
    refine ManifoldC2Alpha.ext fun x ↦ ?_
    have h1 := abs_le_c0Norm_schrodinger_one A hα1.le (u - v) x
    rw [hsub, h0, abs_nonpos_iff, ManifoldC2Alpha.sub_apply, sub_eq_zero] at h1; exact h1
  · obtain ⟨K, hK, hBound⟩ := exists_schrodingerOne_bound A hα0 hα1
    obtain ⟨B, fseq, hf_bd, hf_c0⟩ := exists_smooth_approx_c0Alpha A hα0 hα1.le f
    choose useq huseq using fun k ↦
      PaperLib.Geometry.Riemannian.exists_smooth_solution_schrodinger
        (by norm_num : (0 : ℝ) < 2⁻¹) one_pos (fseq k)
    let uk : ℕ → ManifoldC2Alpha A α := fun k ↦ ManifoldC2Alpha.ofSmooth A α hα1.le (useq k)
    have huk_op (k : ℕ) : schrodingerOp A α hα1.le 1 (uk k) =
        ManifoldC0Alpha.ofSmooth A α hα1.le (fseq k) := ManifoldC0Alpha.ext fun x ↦ by
      rw [schrodingerOp_apply, ManifoldC0Alpha.ofSmooth_apply, one_mul]
      have hfn : (uk k : M → ℝ) = (useq k : M → ℝ) :=
        funext fun y ↦ ManifoldC2Alpha.ofSmooth_apply A α hα1.le (useq k) y
      rw [hfn]; simpa only [one_mul] using huseq k x
    have huk_bd (k : ℕ) : ‖uk k‖ ≤ K * max B 0 := (hBound (uk k)).trans (by
      rw [huk_op k]; exact mul_le_mul_of_nonneg_left ((hf_bd k).trans (le_max_left B 0)) hK.le)
    obtain ⟨φ, uLim, hφ_mono, _, hlim⟩ :=
      exists_subseq_c2_tendsto_of_bounded_c2Alpha A hα0 uk huk_bd
    refine ⟨uLim, ManifoldC0Alpha.ext fun x ↦ ?_⟩
    let i := A.chartIndex x
    let y : ↥(A.innerClosedBall i) := ⟨A.chart i x, A.mem_innerClosedBall_chartIndex x⟩
    have hsymm : (A.chart i).symm y = x := (A.chart i).left_inv (A.mem_source_chartIndex x)
    have hval_lim : Tendsto (fun k ↦ (uk (φ k)) x) atTop (𝓝 (uLim x)) := by
      have hpt (v : ManifoldC2Alpha A α) : v.chartVal i y = v x := by
        rw [ManifoldC2Alpha.chartVal_apply, hsymm]
      simpa only [hpt] using
        (BoundedContinuousFunction.tendsto_iff_tendstoUniformly.1 (hlim i).1).tendsto_at y
    have hfd_lim : Tendsto (fun k ↦ fderiv ℝ (uk (φ k) ∘ (A.chart i).symm) y) atTop
        (𝓝 (fderiv ℝ (uLim ∘ (A.chart i).symm) y)) := by
      simpa only [ManifoldC2Alpha.chartFDeriv_apply] using
        (BoundedContinuousFunction.tendsto_iff_tendstoUniformly.1 (hlim i).2.1).tendsto_at y
    have hd2_lim : Tendsto (fun k ↦ fderiv ℝ (fderiv ℝ (uk (φ k) ∘ (A.chart i).symm)) y) atTop
        (𝓝 (fderiv ℝ (fderiv ℝ (uLim ∘ (A.chart i).symm)) y)) := by
      simpa only [HolderSpace.toBoundedContinuousFunction_apply,
        ManifoldC2Alpha.chartSecondFDeriv_apply] using
        (BoundedContinuousFunction.tendsto_iff_tendstoUniformly.1 (hlim i).2.2).tendsto_at y
    have hΔ_lim : Tendsto (fun k ↦ TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E) (uk (φ k)) x) atTop
        (𝓝 (TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E) uLim x)) := by
      have hform (v : ManifoldC2Alpha A α) : TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E) v x =
          ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
            laplaceCoeffA (E := E) (A.pt i) y a b * fderiv ℝ (fderiv ℝ (v ∘ (A.chart i).symm)) y
              (Module.finBasis ℝ E a) (Module.finBasis ℝ E b) +
          ∑ b : Fin (Module.finrank ℝ E), laplaceCoeffB (E := E) (A.pt i) y b *
            fderiv ℝ (v ∘ (A.chart i).symm) y (Module.finBasis ℝ E b) := by
        simpa only [hsymm] using laplaceBeltrami_comp_symm_eq (E := E) (A.pt i) v.contMDiff_two
          (A.innerClosedBall_subset_target i y.2)
      simp_rw [hform]
      exact (tendsto_finset_sum_real _ fun a _ ↦ tendsto_finset_sum_real _ fun b _ ↦
        tendsto_const_nhds.mul (((ContinuousLinearMap.apply ℝ ℝ
          (Module.finBasis ℝ E b)).continuous.comp (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ)
          (Module.finBasis ℝ E a)).continuous).tendsto _ |>.comp hd2_lim)).add
        (tendsto_finset_sum_real _ fun b _ ↦ tendsto_const_nhds.mul
          (((ContinuousLinearMap.apply ℝ ℝ (Module.finBasis ℝ E b)).continuous).tendsto _ |>.comp
            hfd_lim))
    have hlhs : Tendsto (fun k ↦ schrodingerOp A α hα1.le 1 (uk (φ k)) x) atTop
        (𝓝 (schrodingerOp A α hα1.le 1 uLim x)) := by
      simp_rw [schrodingerOp_apply, one_mul]; exact (tendsto_const_nhds.mul hΔ_lim).add hval_lim
    have hrhs : Tendsto (fun k ↦ schrodingerOp A α hα1.le 1 (uk (φ k)) x) atTop (𝓝 (f x)) := by
      have hdist : Tendsto (fun k ↦ |fseq (φ k) x - f x|) atTop (𝓝 0) :=
        squeeze_zero (fun _ ↦ abs_nonneg _) (fun k ↦ by
          change |fseq (φ k) x - f x| ≤ sSup (range fun z : M ↦ |fseq (φ k) z - f z|)
          refine le_csSup ⟨‖ManifoldC0Alpha.ofSmooth A α hα1.le (fseq (φ k))‖ + ‖f‖, ?_⟩ ⟨x, rfl⟩
          rintro _ ⟨z, rfl⟩
          have hfz : |fseq (φ k) z| ≤ ‖ManifoldC0Alpha.ofSmooth A α hα1.le (fseq (φ k))‖ := by
            rw [← ManifoldC0Alpha.ofSmooth_apply A α hα1.le (fseq (φ k)) z]
            exact (ManifoldC0Alpha.ofSmooth A α hα1.le (fseq (φ k))).abs_apply_le_norm z
          linarith [abs_sub (fseq (φ k) z) (f z), f.abs_apply_le_norm z])
          (hf_c0.comp hφ_mono.tendsto_atTop)
      exact ((tendsto_iff_norm_sub_tendsto_zero.2 (by simpa only [Real.norm_eq_abs] using hdist))
        : Tendsto (fun k ↦ fseq (φ k) x) atTop (𝓝 (f x))).congr fun k ↦ by
          rw [huk_op (φ k), ManifoldC0Alpha.ofSmooth_apply]
    exact tendsto_nhds_unique hlhs hrhs

/-- **Global `C^{2,α}` invertibility of `-(1/2) Δ_g + 1` on a compact Riemannian manifold**. -/
def schrodingerOneEquiv (A : PrecompactAtlas E M) (α : ℝ≥0) (hα0 : 0 < α) (hα1 : α < 1) :
    ManifoldC2Alpha A α ≃L[ℝ] ManifoldC0Alpha A α :=
  (LinearEquiv.ofBijective (schrodingerOp A α hα1.le 1).toLinearMap
    (bijective_schrodingerOp_one A hα0 hα1)).toContinuousLinearEquivOfContinuous
    (schrodingerOp A α hα1.le 1).continuous

theorem schrodingerOneEquiv_apply (A : PrecompactAtlas E M) (α : ℝ≥0) (hα0 : 0 < α) (hα1 : α < 1)
    (u : ManifoldC2Alpha A α) :
    schrodingerOneEquiv A α hα0 hα1 u = schrodingerOp A α hα1.le 1 u := rfl

/-- **Fredholm invertibility of `-(1/2) Δ_g + c`**: if `schrodingerOp A α hα1.le c` is injective,
then it is a continuous linear equivalence `ManifoldC2Alpha A α ≃L[ℝ] ManifoldC0Alpha A α`. -/
def schrodingerOpEquivOfInjective (A : PrecompactAtlas E M) (α : ℝ≥0) (hα0 : 0 < α)
    (hα1 : α < 1) (c : ℝ) (hinj : Function.Injective (schrodingerOp A α hα1.le c)) :
    ManifoldC2Alpha A α ≃L[ℝ] ManifoldC0Alpha A α :=
  (LinearEquiv.ofBijective (schrodingerOp A α hα1.le c).toLinearMap (by
    let S₁ := schrodingerOneEquiv A α hα0 hα1
    let K : ManifoldC2Alpha A α →L[ℝ] ManifoldC2Alpha A α :=
      (1 - c) • (S₁.symm.toContinuousLinearMap.comp (ManifoldC2Alpha.toC0Alpha A α hα1.le))
    have hK_comp : IsCompactOperator K :=
      ((ManifoldC2Alpha.isCompactOperator_toC0Alpha A hα1).clm_comp
        S₁.symm.toContinuousLinearMap).smul (1 - c)
    have hfac : schrodingerOp A α hα1.le c =
        S₁.toContinuousLinearMap.comp (ContinuousLinearMap.id ℝ (ManifoldC2Alpha A α) - K) := by
      ext u x
      have h1 : S₁ (u - K u) = S₁ u - (1 - c) • ManifoldC2Alpha.toC0Alpha A α hα1.le u := by
        rw [map_sub, smul_apply, ContinuousLinearMap.comp_apply, map_smul,
          ContinuousLinearEquiv.coe_coe, S₁.apply_symm_apply]
      change schrodingerOp A α hα1.le c u x = S₁ (u - K u) x
      rw [h1, ManifoldC0Alpha.sub_apply, ManifoldC0Alpha.smul_apply, schrodingerOneEquiv_apply,
        schrodingerOp_apply, schrodingerOp_apply, ManifoldC2Alpha.toC0Alpha_apply]; ring
    have hid_inj : Function.Injective (ContinuousLinearMap.id ℝ (ManifoldC2Alpha A α) - K) :=
      fun u v huv ↦ hinj (by rw [hfac, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply, huv])
    rw [hfac]
    exact S₁.bijective.comp (bijective_one_sub_of_injective_of_isCompactOperator hK_comp hid_inj))
  ).toContinuousLinearEquivOfContinuous (schrodingerOp A α hα1.le c).continuous

theorem schrodingerOpEquivOfInjective_apply (A : PrecompactAtlas E M) (α : ℝ≥0) (hα0 : 0 < α)
    (hα1 : α < 1) (c : ℝ) (hinj : Function.Injective (schrodingerOp A α hα1.le c))
    (u : ManifoldC2Alpha A α) :
    schrodingerOpEquivOfInjective A α hα0 hα1 c hinj u = schrodingerOp A α hα1.le c u := rfl

/-- **Smooth-kernel criterion for invertibility of `-(1/2) Δ_g + c`**. -/
def schrodingerOpEquivOfSmoothKer (A : PrecompactAtlas E M) (α : ℝ≥0) (hα0 : 0 < α)
    (hα1 : α < 1) (c : ℝ) (hker : ∀ u : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯,
      (∀ x, -(2⁻¹ : ℝ) * TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E) u x + c * u x = 0) → u = 0) :
    ManifoldC2Alpha A α ≃L[ℝ] ManifoldC0Alpha A α :=
  schrodingerOpEquivOfInjective A α hα0 hα1 c fun u v huv ↦ by
    have hsub : schrodingerOp A α hα1.le c (u - v) = 0 := by rw [map_sub, huv, sub_self]
    have heq : ∀ x : M, -(2⁻¹ : ℝ) * TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E) (u - v) x +
        c * (u - v) x = 0 := fun x ↦ by
      have hx := congrArg (fun f : ManifoldC0Alpha A α ↦ f x) hsub
      rw [schrodingerOp_apply, ManifoldC0Alpha.zero_apply] at hx; exact hx
    have hsm : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (u - v : M → ℝ) :=
      PaperLib.Geometry.Riemannian.contMDiff_of_c2_laplace_add_eq_smooth
        (2 * c) 0 (u - v).contMDiff_two fun x ↦ by
        have hx := heq x
        change -TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E) (u - v) x + (2 * c) * (u - v) x = 0
        linarith
    have h0 := hker ⟨(u - v : M → ℝ), hsm⟩ heq
    apply ManifoldC2Alpha.ext; intro x
    have hx := congrArg (fun f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ ↦ f x) h0
    change (u - v) x = 0 at hx; rw [ManifoldC2Alpha.sub_apply, sub_eq_zero] at hx; exact hx

theorem schrodingerOpEquivOfSmoothKer_apply (A : PrecompactAtlas E M) (α : ℝ≥0) (hα0 : 0 < α)
    (hα1 : α < 1) (c : ℝ) (hker : ∀ u : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯,
      (∀ x, -(2⁻¹ : ℝ) * TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E) u x + c * u x = 0) → u = 0)
    (u : ManifoldC2Alpha A α) :
    schrodingerOpEquivOfSmoothKer A α hα0 hα1 c hker u = schrodingerOp A α hα1.le c u := rfl

end CompactInvert

/-! ### Part 3: Perturbed Fredholm Theorem on `L²`-Orthogonal Complements -/
section OrthoSubmodules
variable [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

private def l2PairOn {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (eval : X → M → ℝ) (hadd : ∀ u₁ u₂ x, eval (u₁ + u₂) x = eval u₁ x + eval u₂ x)
    (hsmul : ∀ (r : ℝ) u x, eval (r • u) x = r * eval u x)
    (hcont : ∀ u, Continuous (eval u)) (hle : ∀ u x, |eval u x| ≤ ‖u‖)
    (v : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) : X →L[ℝ] ℝ := by
  let _ : IsManifold 𝓘(ℝ, E) 1 M := IsManifold.of_le (WithTop.coe_le_coe.2 le_top)
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, E)) (n := ∞)
  let μ := riemannianVolume 𝓘(ℝ, E) M
  refine LinearMap.mkContinuous
    { toFun u := ∫ x, eval u x * v x ∂μ
      map_add' u₁ u₂ := by
        simp_rw [hadd, add_mul]
        exact integral_add ((hcont u₁).mul (map_continuous v)).integrable_of_compactSpace
          ((hcont u₂).mul (map_continuous v)).integrable_of_compactSpace
      map_smul' r u := by
        simp_rw [hsmul, mul_assoc, RingHom.id_apply]; exact integral_const_mul r _ }
    (∫ x, |v x| ∂μ) fun u ↦ (norm_integral_le_integral_norm _).trans <|
      (integral_mono (((hcont u).mul (map_continuous v)).norm).integrable_of_compactSpace
        (continuous_const.mul (map_continuous v).abs).integrable_of_compactSpace fun x ↦ by
          change ‖eval u x * v x‖ ≤ ‖u‖ * |v x|; rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right (hle u x) (abs_nonneg _)).trans_eq
        (by change ∫ x : M, ‖u‖ * |v x| ∂μ = _; rw [integral_const_mul, mul_comm])

private def l2PairC2 (A : PrecompactAtlas E M) (α : ℝ≥0) (v : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    ManifoldC2Alpha A α →L[ℝ] ℝ :=
  l2PairOn (fun u x ↦ u x) ManifoldC2Alpha.add_apply ManifoldC2Alpha.smul_apply
    ManifoldC2Alpha.continuous ManifoldC2Alpha.abs_apply_le_norm v

/-- The `L²`-orthogonal complement of a smooth subspace `V` inside `ManifoldC2Alpha A α`. -/
def orthoC2Alpha (A : PrecompactAtlas E M) (α : ℝ≥0)
    (V : Submodule ℝ C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) : Submodule ℝ (ManifoldC2Alpha A α) :=
  let _ : IsManifold 𝓘(ℝ, E) 1 M := IsManifold.of_le (WithTop.coe_le_coe.2 le_top)
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, E)) (n := ∞)
  { carrier := { u | ∀ v ∈ V, ∫ x, u x * v x ∂riemannianVolume 𝓘(ℝ, E) M = 0 }
    zero_mem' v _ := by simp_rw [ManifoldC2Alpha.zero_apply, zero_mul, integral_zero]
    add_mem' {u₁ u₂} h₁ h₂ v hv := by
      simp_rw [ManifoldC2Alpha.add_apply, add_mul]
      rw [integral_add (f := fun x ↦ u₁ x * v x) (g := fun x ↦ u₂ x * v x)
        (u₁.continuous.mul (map_continuous v)).integrable_of_compactSpace
        (u₂.continuous.mul (map_continuous v)).integrable_of_compactSpace,
        h₁ v hv, h₂ v hv, add_zero]
    smul_mem' r {u} hu v hv := by
      simp_rw [ManifoldC2Alpha.smul_apply, mul_assoc]; rw [integral_const_mul, hu v hv, mul_zero] }

@[simp]
theorem mem_orthoC2Alpha_iff (A : PrecompactAtlas E M) (α : ℝ≥0)
    (V : Submodule ℝ C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (u : ManifoldC2Alpha A α) :
    u ∈ orthoC2Alpha A α V ↔
      let _ : IsManifold 𝓘(ℝ, E) 1 M := IsManifold.of_le (WithTop.coe_le_coe.2 le_top)
      let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
        IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, E)) (n := ∞)
      ∀ v ∈ V, ∫ x, u x * v x ∂riemannianVolume 𝓘(ℝ, E) M = 0 := Iff.rfl

/-- The `L²`-orthogonal complement of a smooth subspace `V` inside `ManifoldC0Alpha A α`. -/
def orthoC0Alpha (A : PrecompactAtlas E M) (α : ℝ≥0)
    (V : Submodule ℝ C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) : Submodule ℝ (ManifoldC0Alpha A α) :=
  let _ : IsManifold 𝓘(ℝ, E) 1 M := IsManifold.of_le (WithTop.coe_le_coe.2 le_top)
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, E)) (n := ∞)
  { carrier := { f | ∀ v ∈ V, ∫ x, f x * v x ∂riemannianVolume 𝓘(ℝ, E) M = 0 }
    zero_mem' v _ := by simp_rw [ManifoldC0Alpha.zero_apply, zero_mul, integral_zero]
    add_mem' {f₁ f₂} h₁ h₂ v hv := by
      simp_rw [ManifoldC0Alpha.add_apply, add_mul]
      rw [integral_add (f := fun x ↦ f₁ x * v x) (g := fun x ↦ f₂ x * v x)
        (f₁.continuous.mul (map_continuous v)).integrable_of_compactSpace
        (f₂.continuous.mul (map_continuous v)).integrable_of_compactSpace,
        h₁ v hv, h₂ v hv, add_zero]
    smul_mem' r {f} hf v hv := by
      simp_rw [ManifoldC0Alpha.smul_apply, mul_assoc]; rw [integral_const_mul, hf v hv, mul_zero] }

@[simp]
theorem mem_orthoC0Alpha_iff (A : PrecompactAtlas E M) (α : ℝ≥0)
    (V : Submodule ℝ C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (f : ManifoldC0Alpha A α) :
    f ∈ orthoC0Alpha A α V ↔
      let _ : IsManifold 𝓘(ℝ, E) 1 M := IsManifold.of_le (WithTop.coe_le_coe.2 le_top)
      let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
        IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, E)) (n := ∞)
      ∀ v ∈ V, ∫ x, f x * v x ∂riemannianVolume 𝓘(ℝ, E) M = 0 := Iff.rfl

theorem isClosed_orthoC2Alpha (A : PrecompactAtlas E M) (α : ℝ≥0)
    (V : Submodule ℝ C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    IsClosed (orthoC2Alpha A α V : Set (ManifoldC2Alpha A α)) := by
  have heq : (orthoC2Alpha A α V : Set (ManifoldC2Alpha A α)) =
      ⋂ v : ↥V, (l2PairC2 A α v.1) ⁻¹' {0} := by
    ext u; simp only [SetLike.mem_coe, mem_iInter, mem_preimage, mem_singleton_iff, Subtype.forall]
    rfl
  rw [heq]; exact isClosed_iInter fun v ↦ isClosed_singleton.preimage (l2PairC2 A α v.1).continuous

theorem isClosed_orthoC0Alpha (A : PrecompactAtlas E M) (α : ℝ≥0)
    (V : Submodule ℝ C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    IsClosed (orthoC0Alpha A α V : Set (ManifoldC0Alpha A α)) := by
  let pair : ↥V → ManifoldC0Alpha A α →L[ℝ] ℝ := fun v ↦
    l2PairOn (fun f x ↦ f x) ManifoldC0Alpha.add_apply ManifoldC0Alpha.smul_apply
      ManifoldC0Alpha.continuous ManifoldC0Alpha.abs_apply_le_norm v.1
  have heq : (orthoC0Alpha A α V : Set (ManifoldC0Alpha A α)) = ⋂ v : ↥V, (pair v) ⁻¹' {0} := by
    ext f; simp only [SetLike.mem_coe, mem_iInter, mem_preimage, mem_singleton_iff, Subtype.forall]
    rfl
  rw [heq]; exact isClosed_iInter fun v ↦ isClosed_singleton.preimage (pair v).continuous

private theorem eq_zero_of_integral_sq_zero {f : M → ℝ} (hf : Continuous f)
    (h0 : let _ : IsManifold 𝓘(ℝ, E) 1 M := IsManifold.of_le (WithTop.coe_le_coe.2 le_top)
      let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
        IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, E)) (n := ∞)
      ∫ x, f x ^ 2 ∂riemannianVolume 𝓘(ℝ, E) M = 0) (x : M) : f x = 0 := by
  let _ : IsManifold 𝓘(ℝ, E) 1 M := IsManifold.of_le (WithTop.coe_le_coe.2 le_top)
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, E)) (n := ∞)
  have hae : (fun y : M ↦ f y ^ 2) =ᵐ[riemannianVolume 𝓘(ℝ, E) M] (fun _ ↦ (0 : ℝ)) :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
      (hf.pow 2).integrable_of_compactSpace).1 h0
  exact sq_eq_zero_iff.1 (Measure.eqOn_open_of_ae_eq (by rwa [Measure.restrict_univ])
    isOpen_univ (hf.pow 2).continuousOn continuousOn_const (mem_univ x))

private theorem exists_l2_orthonormal_basis (V : Submodule ℝ C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯)
    [FiniteDimensional ℝ V] :
    let _ : IsManifold 𝓘(ℝ, E) 1 M := IsManifold.of_le (WithTop.coe_le_coe.2 le_top)
    let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, E)) (n := ∞)
    ∃ (k : ℕ) (b : Module.Basis (Fin k) ℝ V),
      ∀ i j : Fin k, ∫ x, (b i).1 x * (b j).1 x ∂riemannianVolume 𝓘(ℝ, E) M =
        if i = j then 1 else 0 := by
  let _ : IsManifold 𝓘(ℝ, E) 1 M := IsManifold.of_le (WithTop.coe_le_coe.2 le_top)
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, E)) (n := ∞)
  let μ := riemannianVolume 𝓘(ℝ, E) M
  let core : InnerProductSpace.Core ℝ V :=
    { inner u v := ∫ x, u.1 x * v.1 x ∂μ
      conj_inner_symm u v := by
        simp only [conj_trivial]
        exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)
      re_inner_nonneg u := by
        simp only [RCLike.re_to_real]; exact integral_nonneg fun _ ↦ mul_self_nonneg _
      add_left u v w := by
        rw [← integral_add (f := fun x ↦ u.1 x * w.1 x) (g := fun x ↦ v.1 x * w.1 x)
          ((map_continuous u.1).mul (map_continuous w.1)).integrable_of_compactSpace
          ((map_continuous v.1).mul (map_continuous w.1)).integrable_of_compactSpace]
        exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
          change (u.1 x + v.1 x) * w.1 x = u.1 x * w.1 x + v.1 x * w.1 x; ring)
      smul_left u v r := by
        simp only [conj_trivial]; rw [← integral_const_mul]
        exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
          change (r * u.1 x) * v.1 x = r * (u.1 x * v.1 x); ring)
      definite u hu := Subtype.ext <| ContMDiffMap.ext fun x ↦
        eq_zero_of_integral_sq_zero (map_continuous u.1) (by simpa only [sq] using hu) x }
  let _ : NormedAddCommGroup V := core.toNormedAddCommGroup
  let _ : InnerProductSpace ℝ V := InnerProductSpace.ofCore core.toCore
  let ob := stdOrthonormalBasis ℝ V
  refine ⟨Module.finrank ℝ V, ob.toBasis, fun i j ↦ ?_⟩
  have h := (orthonormal_iff_ite.1 ob.orthonormal) i j
  change ∫ x, (ob i).1 x * (ob j).1 x ∂μ = _ at h
  simpa only [OrthonormalBasis.coe_toBasis] using h

end OrthoSubmodules
section OrthoFredholm
variable [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]

/-- Green's orthogonality: `schrodingerOp` maps into the `L²`-orthogonal complement of `V`. -/
theorem schrodingerOp_mem_orthoC0Alpha (A : PrecompactAtlas E M) {α : ℝ≥0} (hα1 : α ≤ 1)
    (c : ℝ) (V : Submodule ℝ C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯)
    (hV : ∀ u : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯,
      (∀ x, -(2⁻¹ : ℝ) * TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E) u x + c * u x = 0) ↔ u ∈ V)
    (u : ManifoldC2Alpha A α) : schrodingerOp A α hα1 c u ∈ orthoC0Alpha A α V := by
  let _ : IsManifold 𝓘(ℝ, E) 1 M := IsManifold.of_le (WithTop.coe_le_coe.2 le_top)
  let _ : IsManifold 𝓘(ℝ, E) 2 M := IsManifold.of_le (WithTop.coe_le_coe.2 le_top)
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    IsContMDiffRiemannianBundle.of_le (WithTop.coe_le_coe.2 le_top)
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, E)) (n := ∞)
  let μ := riemannianVolume 𝓘(ℝ, E) M
  intro v hv
  have hΔu := TauCeti.Manifold.continuous_laplaceBeltrami u.contMDiff_two
  have hΔv := TauCeti.Manifold.continuous_laplaceBeltrami (v.contMDiff.of_le (by simp))
  have h1 : ∫ x, schrodingerOp A α hα1 c u x * v x ∂μ =
      -(2⁻¹ : ℝ) * ∫ x, TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E) u x * v x ∂μ +
      c * ∫ x, u x * v x ∂μ := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add
      (f := fun x ↦ -(2⁻¹ : ℝ) * (TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E) u x * v x))
      (g := fun x ↦ c * (u x * v x))
      (continuous_const.mul (hΔu.mul (map_continuous v))).integrable_of_compactSpace
      (continuous_const.mul (u.continuous.mul (map_continuous v))).integrable_of_compactSpace]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      have hsc := schrodingerOp_apply A α hα1 c u x
      change schrodingerOp A α hα1 c u x * v x = _; rw [hsc]; ring)
  rw [h1, ← TauCeti.Manifold.integral_mul_laplaceBeltrami_right_eq_left u.contMDiff_two
    (HasCompactSupport.of_compactSpace _) (v.contMDiff.of_le (by simp)), ← integral_const_mul,
    ← integral_const_mul, ← integral_add
    (f := fun x ↦ -(2⁻¹ : ℝ) * (u x * TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E) v x))
    (g := fun x ↦ c * (u x * v x))
    (continuous_const.mul (u.continuous.mul hΔv)).integrable_of_compactSpace
    (continuous_const.mul (u.continuous.mul (map_continuous v))).integrable_of_compactSpace]
  have hzero : (fun x : M ↦ -(2⁻¹ : ℝ) * (u x * TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E) v x) +
      c * (u x * v x)) = fun _ ↦ (0 : ℝ) := funext fun x ↦ by
    calc -(2⁻¹ : ℝ) * (u x * TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E) v x) + c * (u x * v x)
        = u x * (-(2⁻¹ : ℝ) * TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E) v x + c * v x) := by ring
      _ = 0 := by rw [(hV v).2 hv x, mul_zero]
  rw [hzero, integral_zero]

/-- Restricted Schrödinger operator `↥(orthoC2Alpha A α V) →L[ℝ] ↥(orthoC0Alpha A α V)`. -/
def schrodingerOpOrthoCLM (A : PrecompactAtlas E M) (α : ℝ≥0) (hα1 : α ≤ 1) (c : ℝ)
    (V : Submodule ℝ C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯)
    (hV : ∀ u : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯,
      (∀ x, -(2⁻¹ : ℝ) * TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E) u x + c * u x = 0) ↔ u ∈ V) :
    ↥(orthoC2Alpha A α V) →L[ℝ] ↥(orthoC0Alpha A α V) :=
  ((schrodingerOp A α hα1 c).comp (orthoC2Alpha A α V).subtypeL).codRestrict
    (orthoC0Alpha A α V) fun u ↦ schrodingerOp_mem_orthoC0Alpha A hα1 c V hV u.1

theorem bijective_schrodingerOpOrthoCLM (A : PrecompactAtlas E M) {α : ℝ≥0} (hα0 : 0 < α)
    (hα1 : α < 1) (c : ℝ) (V : Submodule ℝ C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) [FiniteDimensional ℝ V]
    (hV : ∀ u : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯,
      (∀ x, -(2⁻¹ : ℝ) * TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E) u x + c * u x = 0) ↔ u ∈ V) :
    Function.Bijective (schrodingerOpOrthoCLM A α hα1.le c V hV) := by
  let _ : IsManifold 𝓘(ℝ, E) 1 M := IsManifold.of_le (WithTop.coe_le_coe.2 le_top)
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, E)) (n := ∞)
  let μ := riemannianVolume 𝓘(ℝ, E) M
  obtain ⟨k, b, hb_orth⟩ := exists_l2_orthonormal_basis (E := E) (M := M) V
  let P : ManifoldC2Alpha A α →L[ℝ] ManifoldC0Alpha A α :=
    ∑ i : Fin k, (l2PairC2 A α (b i).1).smulRight (ManifoldC0Alpha.ofSmooth A α hα1.le (b i).1)
  let T : ManifoldC2Alpha A α →L[ℝ] ManifoldC0Alpha A α := schrodingerOp A α hα1.le c + P
  have hP_eval (u : ManifoldC2Alpha A α) (x : M) :
      P u x = ∑ i : Fin k, (∫ z, u z * (b i).1 z ∂μ) * (b i).1 x := by
    have hsum : ∀ s : Finset (Fin k), (∑ i ∈ s, (l2PairC2 A α (b i).1).smulRight
        (ManifoldC0Alpha.ofSmooth A α hα1.le (b i).1)) u x =
        ∑ i ∈ s, (∫ z, u z * (b i).1 z ∂μ) * (b i).1 x := fun s ↦ by
      classical
      induction s using Finset.induction_on with
      | empty => simp only [Finset.sum_empty, zero_apply, ManifoldC0Alpha.zero_apply]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ManifoldC0Alpha.add_apply, ih,
          ContinuousLinearMap.smulRight_apply, ManifoldC0Alpha.smul_apply,
          ManifoldC0Alpha.ofSmooth_apply]; rfl
    exact hsum Finset.univ
  have hP_zero {u : ManifoldC2Alpha A α} (hu : ∀ i : Fin k, ∫ z, u z * (b i).1 z ∂μ = 0) :
      P u = 0 := ManifoldC0Alpha.ext fun x ↦ by
    rw [hP_eval u x, ManifoldC0Alpha.zero_apply]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [hu i, zero_mul]
  have hT_pair (u : ManifoldC2Alpha A α) (j : Fin k) :
      ∫ x, T u x * (b j).1 x ∂μ = ∫ x, u x * (b j).1 x ∂μ := by
    have h1 : ∫ x, T u x * (b j).1 x ∂μ =
        ∫ x, schrodingerOp A α hα1.le c u x * (b j).1 x ∂μ + ∫ x, P u x * (b j).1 x ∂μ := by
      rw [← integral_add (f := fun x ↦ schrodingerOp A α hα1.le c u x * (b j).1 x)
        (g := fun x ↦ P u x * (b j).1 x)
        ((schrodingerOp A α hα1.le c u).continuous.mul
          (map_continuous (b j).1)).integrable_of_compactSpace
        ((P u).continuous.mul (map_continuous (b j).1)).integrable_of_compactSpace]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
        change (schrodingerOp A α hα1.le c u x + P u x) * (b j).1 x = _; ring)
    rw [h1, schrodingerOp_mem_orthoC0Alpha A hα1.le c V hV u (b j).1 (b j).2, zero_add]
    have h2 : (fun x : M ↦ P u x * (b j).1 x) =
        fun x ↦ ∑ i : Fin k, (∫ z, u z * (b i).1 z ∂μ) * ((b i).1 x * (b j).1 x) :=
      funext fun x ↦ by
        rw [hP_eval u x, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ mul_assoc _ _ _
    rw [h2, integral_finset_sum_real Finset.univ
      (fun i x ↦ (∫ z, u z * (b i).1 z ∂μ) * ((b i).1 x * (b j).1 x)) fun i _ ↦
        (continuous_const.mul ((map_continuous (b i).1).mul
          (map_continuous (b j).1))).integrable_of_compactSpace]
    dsimp only [μ]
    simp only [integral_const_mul, hb_orth, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
  have hmem_c2 (u : ManifoldC2Alpha A α) :
      u ∈ orthoC2Alpha A α V ↔ ∀ j : Fin k, ∫ x, u x * (b j).1 x ∂μ = 0 :=
    ⟨fun hu j ↦ hu (b j).1 (b j).2, fun h v hv ↦ by
      have hfun : (fun x : M ↦ u x * v x) =
          fun x ↦ ∑ j : Fin k, b.repr ⟨v, hv⟩ j * (u x * (b j).1 x) :=
        funext fun x ↦ by
          rw [basis_smooth_sum_apply b hv x, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hfun, integral_finset_sum_real Finset.univ
        (fun j x ↦ b.repr ⟨v, hv⟩ j * (u x * (b j).1 x)) fun j _ ↦ (continuous_const.mul
          (u.continuous.mul (map_continuous (b j).1))).integrable_of_compactSpace]
      exact Finset.sum_eq_zero fun j _ ↦ by rw [integral_const_mul, h j, mul_zero]⟩
  have hT_inj : Function.Injective T := fun u₁ u₂ hEq ↦ by
    let u := u₁ - u₂; have hTu : T u = 0 := by rw [map_sub, hEq, sub_self]
    have hu_orth_j (j : Fin k) : ∫ x, u x * (b j).1 x ∂μ = 0 := by
      rw [← hT_pair u j, hTu]; simp_rw [ManifoldC0Alpha.zero_apply, zero_mul, integral_zero]
    have hSu : schrodingerOp A α hα1.le c u = 0 := by
      have : schrodingerOp A α hα1.le c u + P u = 0 := hTu
      rwa [hP_zero hu_orth_j, add_zero] at this
    have heq_u (x : M) :
        -(2⁻¹ : ℝ) * TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E) u x + c * u x = 0 := by
      have hx := congrArg (fun f : ManifoldC0Alpha A α ↦ f x) hSu
      rw [schrodingerOp_apply, ManifoldC0Alpha.zero_apply] at hx; exact hx
    have hu_sm : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (u : M → ℝ) :=
      PaperLib.Geometry.Riemannian.contMDiff_of_c2_laplace_add_eq_smooth
        (2 * c) 0 u.contMDiff_two fun x ↦ by
        have hx := heq_u x
        change -TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E) u x + (2 * c) * u x = 0; linarith
    have hu_sq : ∫ x, u x ^ 2 ∂μ = 0 := by
      have h0 : ∫ x, u x * u x ∂μ = 0 :=
        ((hmem_c2 u).2 hu_orth_j) ⟨(u : M → ℝ), hu_sm⟩ ((hV _).1 heq_u)
      simpa only [sq] using h0
    refine ManifoldC2Alpha.ext fun x ↦ ?_
    have hx := eq_zero_of_integral_sq_zero u.continuous hu_sq x
    change (u₁ - u₂) x = 0 at hx; rw [ManifoldC2Alpha.sub_apply, sub_eq_zero] at hx; exact hx
  have hT_bij : Function.Bijective T := by
    let S₁ := schrodingerOneEquiv A α hα0 hα1
    let K' : ManifoldC2Alpha A α →L[ℝ] ManifoldC2Alpha A α :=
      S₁.symm.toContinuousLinearMap.comp ((1 - c) • ManifoldC2Alpha.toC0Alpha A α hα1.le - P)
    have hK'_comp : IsCompactOperator K' :=
      (((ManifoldC2Alpha.isCompactOperator_toC0Alpha A hα1).smul (1 - c)).sub
        (isCompactOperator_finset_sum Finset.univ _ fun _ _ ↦ isCompactOperator_smulRight _ _)
      ).clm_comp S₁.symm.toContinuousLinearMap
    have hfac : T = S₁.toContinuousLinearMap.comp
        (ContinuousLinearMap.id ℝ (ManifoldC2Alpha A α) - K') := by
      ext u x
      have h1 : S₁ (u - K' u) =
          S₁ u - ((1 - c) • ManifoldC2Alpha.toC0Alpha A α hα1.le u - P u) := by
        rw [map_sub, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
          S₁.apply_symm_apply]; rfl
      change (schrodingerOp A α hα1.le c u + P u) x = S₁ (u - K' u) x
      rw [h1, ManifoldC0Alpha.add_apply, ManifoldC0Alpha.sub_apply, ManifoldC0Alpha.sub_apply,
        ManifoldC0Alpha.smul_apply, schrodingerOneEquiv_apply, schrodingerOp_apply,
        schrodingerOp_apply, ManifoldC2Alpha.toC0Alpha_apply]; ring
    rw [hfac]
    exact S₁.bijective.comp (bijective_one_sub_of_injective_of_isCompactOperator hK'_comp
      fun u v huv ↦ hT_inj (by rw [hfac, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply, huv]))
  refine ⟨fun u v huv ↦ Subtype.ext <| hT_inj (by
      change schrodingerOp A α hα1.le c u.1 + P u.1 = schrodingerOp A α hα1.le c v.1 + P v.1
      rw [hP_zero fun i ↦ u.2 (b i).1 (b i).2, hP_zero fun i ↦ v.2 (b i).1 (b i).2, add_zero,
        add_zero]; exact congrArg Subtype.val huv), fun f ↦ ?_⟩
  obtain ⟨u, hu⟩ := hT_bij.2 f.1
  have hu_orth_j (j : Fin k) : ∫ x, u x * (b j).1 x ∂μ = 0 := by
    rw [← hT_pair u j, hu]; exact f.2 (b j).1 (b j).2
  refine ⟨⟨u, (hmem_c2 u).2 hu_orth_j⟩, Subtype.ext ?_⟩
  change schrodingerOp A α hα1.le c u = f.1
  have : schrodingerOp A α hα1.le c u + P u = f.1 := hu; rwa [hP_zero hu_orth_j, add_zero] at this

/-- **Perturbed Fredholm invertibility on `L²`-orthogonal complements**. -/
def schrodingerOpOrthoEquiv (A : PrecompactAtlas E M) (α : ℝ≥0) (hα0 : 0 < α) (hα1 : α < 1)
    (c : ℝ) (V : Submodule ℝ C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) [FiniteDimensional ℝ V]
    (hV : ∀ u : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯,
      (∀ x, -(2⁻¹ : ℝ) * TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E) u x + c * u x = 0) ↔ u ∈ V) :
    ↥(orthoC2Alpha A α V) ≃L[ℝ] ↥(orthoC0Alpha A α V) :=
  let _ : CompleteSpace ↥(orthoC2Alpha A α V) := (isClosed_orthoC2Alpha A α V).completeSpace_coe
  let _ : CompleteSpace ↥(orthoC0Alpha A α V) := (isClosed_orthoC0Alpha A α V).completeSpace_coe
  (LinearEquiv.ofBijective (schrodingerOpOrthoCLM A α hα1.le c V hV).toLinearMap
    (bijective_schrodingerOpOrthoCLM A hα0 hα1 c V hV)).toContinuousLinearEquivOfContinuous
    (schrodingerOpOrthoCLM A α hα1.le c V hV).continuous

theorem schrodingerOpOrthoEquiv_apply (A : PrecompactAtlas E M) (α : ℝ≥0) (hα0 : 0 < α)
    (hα1 : α < 1) (c : ℝ) (V : Submodule ℝ C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) [FiniteDimensional ℝ V]
    (hV : ∀ u : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯,
      (∀ x, -(2⁻¹ : ℝ) * TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E) u x + c * u x = 0) ↔ u ∈ V)
    (u : ↥(orthoC2Alpha A α V)) :
    (schrodingerOpOrthoEquiv A α hα0 hα1 c V hV u).1 = schrodingerOp A α hα1.le c u.1 := rfl

end OrthoFredholm
end GeneralRiemannian

/-! ### Part 4: Kähler Specializations for the Bando–Mabuchi Continuity Method -/
section KahlerEllipticInvert

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

@[instance_reducible]
private def kahlerRB {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E) :
    RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
  ⟨hσ.toContMDiffRiemannianMetric.toRiemannianMetric⟩

private theorem kahlerCMDRB {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E) :
    let _ := kahlerRB hσ
    IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
  let _ := kahlerRB hσ
  Bundle.instIsContMDiffRiemannianBundle hσ.toContMDiffRiemannianMetric

private theorem kahler_isKahlerStructure {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E) :
    have : FiniteDimensional ℝ E := .trans ℝ ℂ E
    let _ := kahlerRB hσ; let _ := kahlerCMDRB hσ
    (SmoothAlmostComplexStructure.ofComplexManifold E M).IsKahlerStructure := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let _ := kahlerRB hσ; let _ := kahlerCMDRB hσ
  let J := SmoothAlmostComplexStructure.ofComplexManifold E M
  have hHerm : J.IsRiemannianHermitian := fun x a b ↦ by
    change hσ.toContMDiffRiemannianMetric.inner x _ _ = hσ.toContMDiffRiemannianMetric.inner x a b
    simp only [SmoothTwoForm.IsKahler.toContMDiffRiemannianMetric_inner]
    exact SmoothTwoForm.invariant_iff.mp hσ.invariant x a _
  rw [SmoothAlmostComplexStructure.isKahlerStructure_ofComplexManifold_iff hHerm]
  have hfund : J.fundamentalTwoForm = σ := SmoothBundleForm.ext_eval₂ fun x a b ↦ by
    rw [hHerm.fundamentalTwoForm_eval₂_eq]
    change hσ.toContMDiffRiemannianMetric.inner x _ b = σ.eval₂ x a b
    rw [SmoothTwoForm.IsKahler.toContMDiffRiemannianMetric_inner]
    exact SmoothTwoForm.invariant_iff.mp hσ.invariant x a b
  rwa [hfund]

private theorem kahler_laplaceBeltrami_eq_c2 {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E)
    {u : M → ℝ} (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 u) (x : M) :
    have : FiniteDimensional ℝ E := .trans ℝ ℂ E
    let _ := kahlerRB hσ; let _ := kahlerCMDRB hσ
    let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
    TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E) u x = kahlerLaplacian hσ u x := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let _ := kahlerRB hσ; let _ := kahlerCMDRB hσ
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E
      (fun y : KahlerSpace hσ ↦ TangentSpace 𝓘(ℝ, E) y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let g := hσ.toContMDiffRiemannianMetric; let x' := WithMetric.toWithMetric g x
  let dTo := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (WithMetric.toWithMetric g) x
  let dOf := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (WithMetric.ofWithMetric (g := g)) x'
  let b := stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, E) x)
  let e : TangentSpace 𝓘(ℝ, E) x ≃ₗᵢ[ℝ] TangentSpace 𝓘(ℝ, E) x' :=
    { toLinearEquiv := LinearEquiv.ofLinearMap dTo.toLinearMap dOf.toLinearMap
        (LinearMap.ext fun v ↦ WithMetric.mfderiv_toWithMetric_mfderiv_ofWithMetric _ v)
        (LinearMap.ext fun v ↦ WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric x v)
      norm_map' v := by
        have hsq : inner ℝ (dTo v) (dTo v) = inner ℝ v v := by
          rw [WithMetric.inner_def, WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric]; rfl
        rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hsq
        change ‖dTo v‖ = ‖v‖; nlinarith [norm_nonneg (dTo v), norm_nonneg v] }
  change TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E) u x =
    TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E) (u ∘ WithMetric.ofWithMetric : KahlerSpace hσ → ℝ) x'
  rw [TauCeti.Manifold.laplaceBeltrami_eq_sum_hessian 𝓘(ℝ, E) _ _ b,
    TauCeti.Manifold.laplaceBeltrami_eq_sum_hessian 𝓘(ℝ, E) _ _ (b.map e)]
  exact Finset.sum_congr rfl fun i _ ↦
    (WithMetric.hessian_comp_ofWithMetric (g := g) (by simp) hu.contMDiffAt (b i) (b i)).symm

private theorem kahler_mgradient_eq {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E)
    (u : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (x : M) :
    have : FiniteDimensional ℝ E := .trans ℝ ℂ E
    let _ := kahlerRB hσ
    TauCeti.Manifold.mgradient 𝓘(ℝ, E) u x = kahlerGradient hσ u x := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E; let _ := kahlerRB hσ
  apply ext_inner_right ℝ; intro w
  rw [TauCeti.Manifold.inner_mgradient (I := 𝓘(ℝ, E)) (f := ⇑u) w]
  let g := hσ.toContMDiffRiemannianMetric; let x' : KahlerSpace hσ := WithMetric.toWithMetric g x
  let dTo := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (WithMetric.toWithMetric g) x
  let dOf := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) WithMetric.ofWithMetric x'
  have h1 : inner ℝ (kahlerGradient hσ u x) w = inner ℝ (TauCeti.Manifold.mgradient 𝓘(ℝ, E)
      (⇑u ∘ WithMetric.ofWithMetric : KahlerSpace hσ → ℝ) x') (dTo w) := by
    change g.inner x (dOf _) w = _
    rw [WithMetric.inner_def, WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric]
  rw [h1, TauCeti.Manifold.inner_mgradient (I := 𝓘(ℝ, E))
    (f := (⇑u ∘ WithMetric.ofWithMetric : KahlerSpace hσ → ℝ)) (dTo w)]
  have hof : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (WithMetric.ofWithMetric : KahlerSpace hσ → M) :=
    WithMetric.contMDiff_ofWithMetric
  have hcomp : mvfderiv 𝓘(ℝ, E) (⇑u ∘ WithMetric.ofWithMetric : KahlerSpace hσ → ℝ) x' (dTo w) =
      mvfderiv 𝓘(ℝ, E) u x (dOf (dTo w)) :=
    congrArg (fun L : TangentSpace 𝓘(ℝ, E) x' →L[ℝ] ℝ ↦ L (dTo w))
      (mfderiv_comp (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E)) (I'' := 𝓘(ℝ)) x'
        (u.contMDiff.mdifferentiable (by simp) _) (hof.mdifferentiable (by simp) x'))
  rw [hcomp, WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric]

/-- The Kähler linearized Monge–Ampère operator `u ↦ (1/2) Δ_σ u + t u` on Hölder spaces. -/
def kahlerLinearOp {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E)
    (A : PrecompactAtlas E M) (α : ℝ≥0) (hα1 : α ≤ 1) (t : ℝ) :
    ManifoldC2Alpha A α →L[ℝ] ManifoldC0Alpha A α :=
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    ⟨hσ.toContMDiffRiemannianMetric.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    Bundle.instIsContMDiffRiemannianBundle hσ.toContMDiffRiemannianMetric
  (2⁻¹ : ℝ) • laplaceBeltramiCLM A α hα1 + t • ManifoldC2Alpha.toC0Alpha A α hα1

theorem kahlerLinearOp_apply {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E)
    (A : PrecompactAtlas E M) (α : ℝ≥0) (hα1 : α ≤ 1) (t : ℝ)
    (u : ManifoldC2Alpha A α) (x : M) :
    kahlerLinearOp hσ A α hα1 t u x = (2⁻¹ : ℝ) * kahlerLaplacian hσ u x + t * u x := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let _ := kahlerRB hσ; let _ := kahlerCMDRB hσ
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  change ((2⁻¹ : ℝ) • laplaceBeltramiCLM A α hα1 u +
    t • ManifoldC2Alpha.toC0Alpha A α hα1 u) x = _
  rw [ManifoldC0Alpha.add_apply, ManifoldC0Alpha.smul_apply, ManifoldC0Alpha.smul_apply,
    laplaceBeltramiCLM_apply, ManifoldC2Alpha.toC0Alpha_apply,
    kahler_laplaceBeltrami_eq_c2 hσ u.contMDiff_two x]

private theorem kahlerLinearOp_eq_neg_schrodingerOp {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsKahler E) (A : PrecompactAtlas E M) (α : ℝ≥0) (hα1 : α ≤ 1) (t : ℝ) :
    have : FiniteDimensional ℝ E := .trans ℝ ℂ E
    let _ := kahlerRB hσ; let _ := kahlerCMDRB hσ
    kahlerLinearOp hσ A α hα1 t = -schrodingerOp A α hα1 (-t) := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let _ := kahlerRB hσ; let _ := kahlerCMDRB hσ
  ext u x
  rw [neg_apply, ManifoldC0Alpha.neg_apply, schrodingerOp_apply]
  change ((2⁻¹ : ℝ) • laplaceBeltramiCLM A α hα1 u +
    t • ManifoldC2Alpha.toC0Alpha A α hα1 u) x = _
  rw [ManifoldC0Alpha.add_apply, ManifoldC0Alpha.smul_apply, ManifoldC0Alpha.smul_apply,
    laplaceBeltramiCLM_apply, ManifoldC2Alpha.toC0Alpha_apply]; ring

section ContinuityPath
variable [CompactSpace M] [T2Space M]

/-- Bijectivity of `kahlerLinearOp` along the continuity path (`0 < t₀ < 1`). -/
theorem bijective_kahlerLinearOp_of_continuity_eq {σ₁ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ₁ : σ₁.IsKahler E) {n : ℕ} (hn : Module.finrank ℂ E = n) (hKE₁ : IsKahlerEinstein hσ₁ 1)
    {t₀ : ℝ} (ht₀_pos : 0 < t₀) (ht₀_lt : t₀ < 1) {φ₀ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯}
    (hφ₀ : φ₀ ∈ σ₁.kahlerPotentials)
    (hMA : ∀ x, volumeRatioFun σ₁ (σ₁.perturbedForm φ₀) hn x = Real.exp (-t₀ * φ₀ x))
    (A : PrecompactAtlas E M) {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1) :
    Function.Bijective
      (kahlerLinearOp ((hσ₁.isKahler_perturbedForm_iff φ₀).mpr hφ₀) A α hα1.le t₀) := by
  let _ : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let _ : MeasurableSpace M := borel M; have _ : BorelSpace M := ⟨rfl⟩
  let hτ₀ : (σ₁.perturbedForm φ₀).IsKahler E := (hσ₁.isKahler_perturbedForm_iff φ₀).mpr hφ₀
  let _ := kahlerRB hτ₀; let _ := kahlerCMDRB hτ₀
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let _ : IsContinuousRiemannianBundle E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, E)) (n := ∞)
  have hRicForm := ricciForm_of_continuity_mongeAmpere hσ₁ hn hKE₁ hφ₀ hMA
  have hJ := kahler_isKahlerStructure hτ₀
  let J := SmoothAlmostComplexStructure.ofComplexManifold E M
  have hRic_gt (x : M) (v : TangentSpace 𝓘(ℝ, E) x) (hv : v ≠ 0) :
      t₀ * ‖v‖ ^ 2 < (leviCivitaConnection 𝓘(ℝ, E) M).ricciTensor x v v := by
    have heval : hτ₀.ricciForm.eval₂ x v (J x v) =
        t₀ * (σ₁.perturbedForm φ₀).eval₂ x v (J x v) + (1 - t₀) * σ₁.eval₂ x v (J x v) := by
      simpa only [SmoothBundleForm.eval₂_add, SmoothForm.eval₂_smul, smul_eq_mul] using
        congrArg (fun η : SmoothTwoForm 𝓘(ℝ, E) M ↦ η.eval₂ x v (J x v)) hRicForm
    have hlhs : hτ₀.ricciForm.eval₂ x v (J x v) =
        (leviCivitaConnection 𝓘(ℝ, E) M).ricciTensor x v v := by
      rw [hτ₀.ricciForm_eval₂, hτ₀.ricciTensor_eq_leviCivitaConnection, hJ.ricciTensor_apply_apply]
    have hτ_norm : (σ₁.perturbedForm φ₀).eval₂ x v (J x v) = ‖v‖ ^ 2 := by
      rw [← hτ₀.toContMDiffRiemannianMetric_inner, ← real_inner_self_eq_norm_sq]; rfl
    have hσ₁_pos : 0 < σ₁.eval₂ x v (J x v) := by
      rw [← hσ₁.toContMDiffRiemannianMetric_inner]
      let _ := kahlerRB hσ₁; exact real_inner_self_pos.2 hv
    rw [hlhs, hτ_norm] at heval; nlinarith
  have hker (u : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯)
      (hu : ∀ x, -(2⁻¹ : ℝ) * TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E) u x + (-t₀) * u x = 0) :
      u = 0 := ContMDiffMap.ext fun x ↦
    eq_zero_of_laplaceBeltrami_eq_neg_two_mul_of_ricci_gt hJ ht₀_pos hRic_gt u
      (fun y ↦ by linarith [hu y]) x
  rw [kahlerLinearOp_eq_neg_schrodingerOp hτ₀ A α hα1.le t₀]
  exact neg_involutive.bijective.comp
    (schrodingerOpEquivOfSmoothKer A α hα0 hα1 (-t₀) hker).bijective

/-- **Invertibility along the continuity path (`0 < t₀ < 1`)**. -/
def kahlerLinearOpEquivOfContinuityEq {σ₁ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ₁ : σ₁.IsKahler E)
    {n : ℕ} (hn : Module.finrank ℂ E = n) (hKE₁ : IsKahlerEinstein hσ₁ 1)
    {t₀ : ℝ} (ht₀_pos : 0 < t₀) (ht₀_lt : t₀ < 1) {φ₀ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯}
    (hφ₀ : φ₀ ∈ σ₁.kahlerPotentials)
    (hMA : ∀ x, volumeRatioFun σ₁ (σ₁.perturbedForm φ₀) hn x = Real.exp (-t₀ * φ₀ x))
    (A : PrecompactAtlas E M) (α : ℝ≥0) (hα0 : 0 < α) (hα1 : α < 1) :
    ManifoldC2Alpha A α ≃L[ℝ] ManifoldC0Alpha A α :=
  (LinearEquiv.ofBijective
    (kahlerLinearOp ((hσ₁.isKahler_perturbedForm_iff φ₀).mpr hφ₀) A α hα1.le t₀).toLinearMap
    (bijective_kahlerLinearOp_of_continuity_eq hσ₁ hn hKE₁ ht₀_pos ht₀_lt hφ₀ hMA A hα0 hα1)
  ).toContinuousLinearEquivOfContinuous
    (kahlerLinearOp ((hσ₁.isKahler_perturbedForm_iff φ₀).mpr hφ₀) A α hα1.le t₀).continuous

theorem kahlerLinearOpEquivOfContinuityEq_apply {σ₁ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ₁ : σ₁.IsKahler E) {n : ℕ} (hn : Module.finrank ℂ E = n) (hKE₁ : IsKahlerEinstein hσ₁ 1)
    {t₀ : ℝ} (ht₀_pos : 0 < t₀) (ht₀_lt : t₀ < 1) {φ₀ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯}
    (hφ₀ : φ₀ ∈ σ₁.kahlerPotentials)
    (hMA : ∀ x, volumeRatioFun σ₁ (σ₁.perturbedForm φ₀) hn x = Real.exp (-t₀ * φ₀ x))
    (A : PrecompactAtlas E M) (α : ℝ≥0) (hα0 : 0 < α) (hα1 : α < 1) (u : ManifoldC2Alpha A α) :
    kahlerLinearOpEquivOfContinuityEq hσ₁ hn hKE₁ ht₀_pos ht₀_lt hφ₀ hMA A α hα0 hα1 u =
      kahlerLinearOp ((hσ₁.isKahler_perturbedForm_iff φ₀).mpr hφ₀) A α hα1.le t₀ u := rfl

end ContinuityPath
section KahlerEigenOne
variable [CompactSpace M]

/-- `L²(dV_{σ₂})`-orthogonal complement of `Λ₁(σ₂)` in `ManifoldC2Alpha A α`. -/
def kahlerEigenOneOrthoC2 {σ₂ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ₂ : σ₂.IsKahler E)
    (A : PrecompactAtlas E M) (α : ℝ≥0) : Submodule ℝ (ManifoldC2Alpha A α) where
  carrier := { u | ∀ v ∈ kahlerEigenOneSpace hσ₂,
    ∫ x : KahlerSpace hσ₂, u x.ofWithMetric * v x.ofWithMetric ∂kahlerVolume hσ₂ = 0 }
  zero_mem' v _ := by simp_rw [ManifoldC2Alpha.zero_apply, zero_mul, integral_zero]
  add_mem' {u₁ u₂} h₁ h₂ v hv := by
    have : FiniteDimensional ℝ E := .trans ℝ ℂ E
    have hof : Continuous (WithMetric.ofWithMetric : KahlerSpace hσ₂ → M) :=
      (WithMetric.contMDiff_ofWithMetric :
        ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (WithMetric.ofWithMetric : KahlerSpace hσ₂ → M)).continuous
    simp_rw [ManifoldC2Alpha.add_apply, add_mul]
    rw [integral_add (f := fun x : KahlerSpace hσ₂ ↦ u₁ x.ofWithMetric * v x.ofWithMetric)
      (g := fun x : KahlerSpace hσ₂ ↦ u₂ x.ofWithMetric * v x.ofWithMetric)
      ((u₁.continuous.comp hof).mul ((map_continuous v).comp hof)).integrable_of_compactSpace
      ((u₂.continuous.comp hof).mul ((map_continuous v).comp hof)).integrable_of_compactSpace,
      h₁ v hv, h₂ v hv, add_zero]
  smul_mem' r {u} hu v hv := by
    simp_rw [ManifoldC2Alpha.smul_apply, mul_assoc]; rw [integral_const_mul, hu v hv, mul_zero]

@[simp]
theorem mem_kahlerEigenOneOrthoC2_iff {σ₂ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ₂ : σ₂.IsKahler E)
    (A : PrecompactAtlas E M) (α : ℝ≥0) (u : ManifoldC2Alpha A α) :
    u ∈ kahlerEigenOneOrthoC2 hσ₂ A α ↔ ∀ v ∈ kahlerEigenOneSpace hσ₂,
      ∫ x : KahlerSpace hσ₂, u x.ofWithMetric * v x.ofWithMetric ∂kahlerVolume hσ₂ = 0 := Iff.rfl

/-- `L²(dV_{σ₂})`-orthogonal complement of `Λ₁(σ₂)` in `ManifoldC0Alpha A α`. -/
def kahlerEigenOneOrthoC0 {σ₂ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ₂ : σ₂.IsKahler E)
    (A : PrecompactAtlas E M) (α : ℝ≥0) : Submodule ℝ (ManifoldC0Alpha A α) where
  carrier := { f | ∀ v ∈ kahlerEigenOneSpace hσ₂,
    ∫ x : KahlerSpace hσ₂, f x.ofWithMetric * v x.ofWithMetric ∂kahlerVolume hσ₂ = 0 }
  zero_mem' v _ := by simp_rw [ManifoldC0Alpha.zero_apply, zero_mul, integral_zero]
  add_mem' {f₁ f₂} h₁ h₂ v hv := by
    have : FiniteDimensional ℝ E := .trans ℝ ℂ E
    have hof : Continuous (WithMetric.ofWithMetric : KahlerSpace hσ₂ → M) :=
      (WithMetric.contMDiff_ofWithMetric :
        ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (WithMetric.ofWithMetric : KahlerSpace hσ₂ → M)).continuous
    simp_rw [ManifoldC0Alpha.add_apply, add_mul]
    rw [integral_add (f := fun x : KahlerSpace hσ₂ ↦ f₁ x.ofWithMetric * v x.ofWithMetric)
      (g := fun x : KahlerSpace hσ₂ ↦ f₂ x.ofWithMetric * v x.ofWithMetric)
      ((f₁.continuous.comp hof).mul ((map_continuous v).comp hof)).integrable_of_compactSpace
      ((f₂.continuous.comp hof).mul ((map_continuous v).comp hof)).integrable_of_compactSpace,
      h₁ v hv, h₂ v hv, add_zero]
  smul_mem' r {f} hf v hv := by
    simp_rw [ManifoldC0Alpha.smul_apply, mul_assoc]; rw [integral_const_mul, hf v hv, mul_zero]

@[simp]
theorem mem_kahlerEigenOneOrthoC0_iff {σ₂ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ₂ : σ₂.IsKahler E)
    (A : PrecompactAtlas E M) (α : ℝ≥0) (f : ManifoldC0Alpha A α) :
    f ∈ kahlerEigenOneOrthoC0 hσ₂ A α ↔ ∀ v ∈ kahlerEigenOneSpace hσ₂,
      ∫ x : KahlerSpace hσ₂, f x.ofWithMetric * v x.ofWithMetric ∂kahlerVolume hσ₂ = 0 := Iff.rfl

private theorem kahlerEigenOneOrthoC2_eq {σ₂ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ₂ : σ₂.IsKahler E)
    (A : PrecompactAtlas E M) (α : ℝ≥0) :
    let _ : FiniteDimensional ℝ E := .trans ℝ ℂ E
    let _ : MeasurableSpace M := borel M; have _ : BorelSpace M := ⟨rfl⟩
    let _ := kahlerRB hσ₂; let _ := kahlerCMDRB hσ₂
    kahlerEigenOneOrthoC2 hσ₂ A α = orthoC2Alpha A α (kahlerEigenOneSpace hσ₂) := by
  let _ : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let _ : MeasurableSpace M := borel M; have _ : BorelSpace M := ⟨rfl⟩
  let _ := kahlerRB hσ₂; let _ := kahlerCMDRB hσ₂
  let _ : IsManifold 𝓘(ℝ, E) 1 M := IsManifold.of_le (WithTop.coe_le_coe.2 le_top)
  let _ : IsContinuousRiemannianBundle E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, E)) (n := ∞)
  ext u; simp only [mem_kahlerEigenOneOrthoC2_iff, mem_orthoC2Alpha_iff]
  exact forall₂_congr fun v _ ↦ by
    rw [← WithMetric.integral_comp_ofWithMetric hσ₂.toContMDiffRiemannianMetric
      (fun x : M ↦ u x * v x)]

private theorem kahlerEigenOneOrthoC0_eq {σ₂ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ₂ : σ₂.IsKahler E)
    (A : PrecompactAtlas E M) (α : ℝ≥0) :
    let _ : FiniteDimensional ℝ E := .trans ℝ ℂ E
    let _ : MeasurableSpace M := borel M; have _ : BorelSpace M := ⟨rfl⟩
    let _ := kahlerRB hσ₂; let _ := kahlerCMDRB hσ₂
    kahlerEigenOneOrthoC0 hσ₂ A α = orthoC0Alpha A α (kahlerEigenOneSpace hσ₂) := by
  let _ : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let _ : MeasurableSpace M := borel M; have _ : BorelSpace M := ⟨rfl⟩
  let _ := kahlerRB hσ₂; let _ := kahlerCMDRB hσ₂
  let _ : IsManifold 𝓘(ℝ, E) 1 M := IsManifold.of_le (WithTop.coe_le_coe.2 le_top)
  let _ : IsContinuousRiemannianBundle E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, E)) (n := ∞)
  ext f; simp only [mem_kahlerEigenOneOrthoC0_iff, mem_orthoC0Alpha_iff]
  exact forall₂_congr fun v _ ↦ by
    rw [← WithMetric.integral_comp_ofWithMetric hσ₂.toContMDiffRiemannianMetric
      (fun x : M ↦ f x * v x)]

theorem isClosed_kahlerEigenOneOrthoC2 {σ₂ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ₂ : σ₂.IsKahler E)
    (A : PrecompactAtlas E M) (α : ℝ≥0) :
    IsClosed (kahlerEigenOneOrthoC2 hσ₂ A α : Set (ManifoldC2Alpha A α)) := by
  let _ : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let _ : MeasurableSpace M := borel M; have _ : BorelSpace M := ⟨rfl⟩
  let _ := kahlerRB hσ₂; let _ := kahlerCMDRB hσ₂
  rw [kahlerEigenOneOrthoC2_eq hσ₂ A α]; exact isClosed_orthoC2Alpha A α (kahlerEigenOneSpace hσ₂)

theorem isClosed_kahlerEigenOneOrthoC0 {σ₂ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ₂ : σ₂.IsKahler E)
    (A : PrecompactAtlas E M) (α : ℝ≥0) :
    IsClosed (kahlerEigenOneOrthoC0 hσ₂ A α : Set (ManifoldC0Alpha A α)) := by
  let _ : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let _ : MeasurableSpace M := borel M; have _ : BorelSpace M := ⟨rfl⟩
  let _ := kahlerRB hσ₂; let _ := kahlerCMDRB hσ₂
  rw [kahlerEigenOneOrthoC0_eq hσ₂ A α]; exact isClosed_orthoC0Alpha A α (kahlerEigenOneSpace hσ₂)

theorem kahlerLinearOp_one_mem_orthoC0 [T2Space M] {σ₂ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ₂ : σ₂.IsKahler E) (A : PrecompactAtlas E M) {α : ℝ≥0} (hα1 : α ≤ 1)
    (u : ManifoldC2Alpha A α) :
    kahlerLinearOp hσ₂ A α hα1 1 u ∈ kahlerEigenOneOrthoC0 hσ₂ A α := by
  let _ : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let _ : MeasurableSpace M := borel M; have _ : BorelSpace M := ⟨rfl⟩
  let _ := kahlerRB hσ₂; let _ := kahlerCMDRB hσ₂
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  rw [kahlerLinearOp_eq_neg_schrodingerOp hσ₂ A α hα1 1, neg_apply,
    kahlerEigenOneOrthoC0_eq hσ₂ A α]
  refine Submodule.neg_mem _ (schrodingerOp_mem_orthoC0Alpha A hα1 (-1)
    (kahlerEigenOneSpace hσ₂) (fun w ↦ forall_congr' fun x ↦ by
      rw [kahler_laplaceBeltrami_eq_c2 hσ₂ (w.contMDiff.of_le (by simp)) x]
      constructor <;> intro h <;> linarith) u)

/-- Restricted Kähler linearized operator at `t = 1` on `Λ₁(σ₂)^⊥`. -/
def kahlerLinearOpOneOrthoCLM [T2Space M] {σ₂ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ₂ : σ₂.IsKahler E)
    (A : PrecompactAtlas E M) (α : ℝ≥0) (hα1 : α ≤ 1) :
    ↥(kahlerEigenOneOrthoC2 hσ₂ A α) →L[ℝ] ↥(kahlerEigenOneOrthoC0 hσ₂ A α) :=
  ((kahlerLinearOp hσ₂ A α hα1 1).comp (kahlerEigenOneOrthoC2 hσ₂ A α).subtypeL).codRestrict
    (kahlerEigenOneOrthoC0 hσ₂ A α) fun u ↦ kahlerLinearOp_one_mem_orthoC0 hσ₂ A hα1 u.1

end KahlerEigenOne

theorem contMDiff_bifurcationFlowDeriv {σ₂ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ₂ : σ₂.IsKahler E)
    (φ₀ v : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞
      (fun x : M ↦ v x - (2⁻¹ : ℝ) * mvfderiv 𝓘(ℝ, E) φ₀ x (kahlerGradient hσ₂ v x)) := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E; let _ := kahlerRB hσ₂; let _ := kahlerCMDRB hσ₂
  let _ : IsManifold 𝓘(ℝ, E) (∞ + 1) M := by simpa using (inferInstance : IsManifold 𝓘(ℝ, E) ∞ M)
  have heq : (fun x : M ↦ mvfderiv 𝓘(ℝ, E) φ₀ x (kahlerGradient hσ₂ v x)) =
      fun x : M ↦ inner ℝ (TauCeti.Manifold.mgradient 𝓘(ℝ, E) φ₀ x)
        (TauCeti.Manifold.mgradient 𝓘(ℝ, E) v x) := funext fun x ↦ by
    rw [← kahler_mgradient_eq hσ₂ v x, TauCeti.Manifold.inner_mgradient (I := 𝓘(ℝ, E)) (f := ⇑φ₀)]
  refine v.contMDiff.sub (contMDiff_const.mul ?_)
  rw [heq]; exact TauCeti.Manifold.contMDiff_inner_mgradient (n := ∞) φ₀.contMDiff v.contMDiff

/-- Smooth function `x ↦ v x - (1/2) (dφ₀)_x(∇_{σ₂} v x)` matching the `Aut₀(M)` flow
derivative of `flowPotential`. -/
def bifurcationFlowDeriv {σ₂ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ₂ : σ₂.IsKahler E)
    (φ₀ v : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ :=
  ⟨fun x ↦ v x - (2⁻¹ : ℝ) * mvfderiv 𝓘(ℝ, E) φ₀ x (kahlerGradient hσ₂ v x),
    contMDiff_bifurcationFlowDeriv hσ₂ φ₀ v⟩

theorem bifurcationFlowDeriv_apply {σ₂ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ₂ : σ₂.IsKahler E)
    (φ₀ v : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (x : M) :
    bifurcationFlowDeriv hσ₂ φ₀ v x =
      v x - (2⁻¹ : ℝ) * mvfderiv 𝓘(ℝ, E) φ₀ x (kahlerGradient hσ₂ v x) := rfl

section EigenOneAndBifurcation
variable [CompactSpace M] [ConnectedSpace M] [T2Space M]

theorem bijective_kahlerLinearOpOneOrthoCLM {σ₂ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ₂ : σ₂.IsKahler E)
    (hKE₂ : IsKahlerEinstein hσ₂ 1) (A : PrecompactAtlas E M) {α : ℝ≥0} (hα0 : 0 < α)
    (hα1 : α < 1) : Function.Bijective (kahlerLinearOpOneOrthoCLM hσ₂ A α hα1.le) := by
  let _ : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let _ : MeasurableSpace M := borel M; have _ : BorelSpace M := ⟨rfl⟩
  let _ := kahlerRB hσ₂; let _ := kahlerCMDRB hσ₂
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let _ : FiniteDimensional ℝ (kahlerEigenOneSpace hσ₂) :=
    finiteDimensional_kahlerEigenOneSpace hσ₂ hKE₂
  have hV (u : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
      (∀ x, -(2⁻¹ : ℝ) * TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E) u x + (-1 : ℝ) * u x = 0) ↔
      u ∈ kahlerEigenOneSpace hσ₂ := forall_congr' fun x ↦ by
    rw [kahler_laplaceBeltrami_eq_c2 hσ₂ (u.contMDiff.of_le (by simp)) x]
    constructor <;> intro h <;> linarith
  let eOrtho := schrodingerOpOrthoEquiv A α hα0 hα1 (-1) (kahlerEigenOneSpace hσ₂) hV
  have hC2 := kahlerEigenOneOrthoC2_eq hσ₂ A α; have hC0 := kahlerEigenOneOrthoC0_eq hσ₂ A α
  refine ⟨fun u v huv ↦ Subtype.ext ?_, fun f ↦ ?_⟩
  · have hEq : eOrtho ⟨u.1, hC2 ▸ u.2⟩ = eOrtho ⟨v.1, hC2 ▸ v.2⟩ := Subtype.ext <| by
      rw [schrodingerOpOrthoEquiv_apply, schrodingerOpOrthoEquiv_apply]
      have h1 : kahlerLinearOp hσ₂ A α hα1.le 1 u.1 = kahlerLinearOp hσ₂ A α hα1.le 1 v.1 :=
        congrArg Subtype.val huv
      rw [kahlerLinearOp_eq_neg_schrodingerOp hσ₂ A α hα1.le 1] at h1
      simpa only [neg_apply, neg_inj] using h1
    exact congrArg (Subtype.val : ↥(orthoC2Alpha A α (kahlerEigenOneSpace hσ₂)) → _)
      (eOrtho.injective hEq)
  · obtain ⟨w, hw⟩ := eOrtho.surjective ⟨-f.1, hC0 ▸ (Submodule.neg_mem _ f.2)⟩
    refine ⟨⟨w.1, hC2.symm ▸ w.2⟩, Subtype.ext ?_⟩
    change kahlerLinearOp hσ₂ A α hα1.le 1 w.1 = f.1
    rw [kahlerLinearOp_eq_neg_schrodingerOp hσ₂ A α hα1.le 1, neg_apply,
      show schrodingerOp A α hα1.le (-1) w.1 = -f.1 from congrArg Subtype.val hw, neg_neg]

/-- **Invertibility of `(1/2) Δ_{σ₂} + 1` on `Λ₁(σ₂)^⊥`**. -/
def kahlerLinearOpOneOrthoEquiv {σ₂ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ₂ : σ₂.IsKahler E)
    (hKE₂ : IsKahlerEinstein hσ₂ 1) (A : PrecompactAtlas E M) (α : ℝ≥0) (hα0 : 0 < α)
    (hα1 : α < 1) : ↥(kahlerEigenOneOrthoC2 hσ₂ A α) ≃L[ℝ] ↥(kahlerEigenOneOrthoC0 hσ₂ A α) :=
  let _ : CompleteSpace ↥(kahlerEigenOneOrthoC2 hσ₂ A α) :=
    (isClosed_kahlerEigenOneOrthoC2 hσ₂ A α).completeSpace_coe
  let _ : CompleteSpace ↥(kahlerEigenOneOrthoC0 hσ₂ A α) :=
    (isClosed_kahlerEigenOneOrthoC0 hσ₂ A α).completeSpace_coe
  (LinearEquiv.ofBijective (kahlerLinearOpOneOrthoCLM hσ₂ A α hα1.le).toLinearMap
    (bijective_kahlerLinearOpOneOrthoCLM hσ₂ hKE₂ A hα0 hα1)).toContinuousLinearEquivOfContinuous
    (kahlerLinearOpOneOrthoCLM hσ₂ A α hα1.le).continuous

theorem kahlerLinearOpOneOrthoEquiv_apply {σ₂ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ₂ : σ₂.IsKahler E)
    (hKE₂ : IsKahlerEinstein hσ₂ 1) (A : PrecompactAtlas E M) (α : ℝ≥0) (hα0 : 0 < α)
    (hα1 : α < 1) (u : ↥(kahlerEigenOneOrthoC2 hσ₂ A α)) :
    (kahlerLinearOpOneOrthoEquiv hσ₂ hKE₂ A α hα0 hα1 u).1 =
      kahlerLinearOp hσ₂ A α hα1.le 1 u.1 := rfl

omit [ConnectedSpace M] [T2Space M] in
/-- The combined bifurcation Fréchet derivative CLM at `t = 1`. -/
def bifurcationDerivCLM {σ₂ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ₂ : σ₂.IsKahler E)
    (φ₀ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) {k : ℕ}
    (b : Module.Basis (Fin k) ℝ (kahlerEigenOneSpace hσ₂))
    (A : PrecompactAtlas E M) (α : ℝ≥0) (hα1 : α ≤ 1) :
    ((Fin k → ℝ) × ↥(kahlerEigenOneOrthoC2 hσ₂ A α)) →L[ℝ] ManifoldC0Alpha A α :=
  let _ : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let Lc : (Fin k → ℝ) →L[ℝ] ManifoldC0Alpha A α :=
    ∑ j : Fin k, (ContinuousLinearMap.proj (R := ℝ) j).smulRight
      (ManifoldC0Alpha.ofSmooth A α hα1 (bifurcationFlowDeriv hσ₂ φ₀ (b j).1))
  let Lw : ↥(kahlerEigenOneOrthoC2 hσ₂ A α) →L[ℝ] ManifoldC0Alpha A α :=
    (kahlerLinearOp hσ₂ A α hα1 1).comp (kahlerEigenOneOrthoC2 hσ₂ A α).subtypeL
  Lw.comp (ContinuousLinearMap.snd ℝ _ _) - Lc.comp (ContinuousLinearMap.fst ℝ _ _)

omit [ConnectedSpace M] [T2Space M] in
theorem bifurcationDerivCLM_apply {σ₂ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ₂ : σ₂.IsKahler E)
    (φ₀ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) {k : ℕ}
    (b : Module.Basis (Fin k) ℝ (kahlerEigenOneSpace hσ₂))
    (A : PrecompactAtlas E M) (α : ℝ≥0) (hα1 : α ≤ 1)
    (p : (Fin k → ℝ) × ↥(kahlerEigenOneOrthoC2 hσ₂ A α)) :
    bifurcationDerivCLM hσ₂ φ₀ b A α hα1 p =
      kahlerLinearOp hσ₂ A α hα1 1 p.2.1 -
        ∑ j : Fin k, p.1 j • ManifoldC0Alpha.ofSmooth A α hα1
          (bifurcationFlowDeriv hσ₂ φ₀ (b j).1) := by
  let _ : FiniteDimensional ℝ E := .trans ℝ ℂ E
  change kahlerLinearOp hσ₂ A α hα1 1 p.2.1 -
    (∑ j : Fin k, (ContinuousLinearMap.proj (R := ℝ) j).smulRight
      (ManifoldC0Alpha.ofSmooth A α hα1 (bifurcationFlowDeriv hσ₂ φ₀ (b j).1))) p.1 = _
  simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply]

theorem bijective_bifurcationDerivCLM {σ₁ σ₂ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ₁ : σ₁.IsKahler E)
    (hσ₂ : σ₂.IsKahler E) (hKE₂ : IsKahlerEinstein hσ₂ 1) {φ₀ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯}
    (hφ₀ : σ₂ = σ₁.perturbedForm φ₀) {k : ℕ} (b : Module.Basis (Fin k) ℝ (kahlerEigenOneSpace hσ₂))
    (A : PrecompactAtlas E M) {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1) :
    Function.Bijective (bifurcationDerivCLM hσ₂ φ₀ b A α hα1.le) := by
  let _ : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let hj : Fin k → ManifoldC0Alpha A α := fun j ↦
    ManifoldC0Alpha.ofSmooth A α hα1.le (bifurcationFlowDeriv hσ₂ φ₀ (b j).1)
  let projB : ManifoldC0Alpha A α → Fin k → ℝ := fun f i ↦
    ∫ x : KahlerSpace hσ₂, f x.ofWithMetric * (b i).1 x.ofWithMetric ∂kahlerVolume hσ₂
  let Mmat := bifurcationMatrixEquiv hσ₁ hσ₂ hKE₂ hφ₀ b
  let eOrtho := kahlerLinearOpOneOrthoEquiv hσ₂ hKE₂ A α hα0 hα1
  have hof : Continuous (WithMetric.ofWithMetric : KahlerSpace hσ₂ → M) :=
    (WithMetric.contMDiff_ofWithMetric :
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (WithMetric.ofWithMetric : KahlerSpace hσ₂ → M)).continuous
  have hint (f : ManifoldC0Alpha A α) (i : Fin k) :
      Integrable (fun x : KahlerSpace hσ₂ ↦ f x.ofWithMetric * (b i).1 x.ofWithMetric)
        (kahlerVolume hσ₂) :=
    ((f.continuous.comp hof).mul ((map_continuous (b i).1).comp hof)).integrable_of_compactSpace
  have hproj_add (f g : ManifoldC0Alpha A α) (i : Fin k) :
      projB (f + g) i = projB f i + projB g i := by
    simp only [projB, ManifoldC0Alpha.add_apply, add_mul]; exact integral_add (hint f i) (hint g i)
  have hproj_sub (f g : ManifoldC0Alpha A α) (i : Fin k) :
      projB (f - g) i = projB f i - projB g i := by
    simp only [projB, ManifoldC0Alpha.sub_apply, sub_mul]; exact integral_sub (hint f i) (hint g i)
  have hproj_Lc (δc : Fin k → ℝ) (i : Fin k) : projB (∑ j : Fin k, δc j • hj j) i = Mmat δc i := by
    have hsum_pt (x : M) : (∑ j : Fin k, δc j • hj j) x =
        ∑ j : Fin k, δc j * bifurcationFlowDeriv hσ₂ φ₀ (b j).1 x := by
      have haux : ∀ s : Finset (Fin k), (∑ j ∈ s, δc j • hj j) x =
          ∑ j ∈ s, δc j * bifurcationFlowDeriv hσ₂ φ₀ (b j).1 x := fun s ↦ by
        classical
        induction s using Finset.induction_on with
        | empty => simp only [Finset.sum_empty, ManifoldC0Alpha.zero_apply]
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, ManifoldC0Alpha.add_apply,
            ManifoldC0Alpha.smul_apply, ManifoldC0Alpha.ofSmooth_apply, ih]
      exact haux Finset.univ
    have hfun : (fun x : KahlerSpace hσ₂ ↦
          (∑ j : Fin k, δc j • hj j) x.ofWithMetric * (b i).1 x.ofWithMetric) =
        fun x ↦ ∑ j : Fin k, δc j *
          (bifurcationFlowDeriv hσ₂ φ₀ (b j).1 x.ofWithMetric * (b i).1 x.ofWithMetric) :=
      funext fun x ↦ by
        rw [hsum_pt x.ofWithMetric, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
    simp only [projB, hfun]
    rw [integral_finset_sum_real Finset.univ
      (fun j (x : KahlerSpace hσ₂) ↦ δc j *
        (bifurcationFlowDeriv hσ₂ φ₀ (b j).1 x.ofWithMetric * (b i).1 x.ofWithMetric))
      fun j _ ↦ (continuous_const.mul (((map_continuous (bifurcationFlowDeriv hσ₂ φ₀
        (b j).1)).comp hof).mul ((map_continuous (b i).1).comp hof))).integrable_of_compactSpace,
      bifurcationMatrixEquiv_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [integral_const_mul, mul_comm]; rfl
  have hproj_Lw (δw : ↥(kahlerEigenOneOrthoC2 hσ₂ A α)) (i : Fin k) :
      projB (kahlerLinearOp hσ₂ A α hα1.le 1 δw.1) i = 0 := (eOrtho δw).2 (b i).1 (b i).2
  have hmem_ortho (g : ManifoldC0Alpha A α) (hg : ∀ i : Fin k, projB g i = 0) :
      g ∈ kahlerEigenOneOrthoC0 hσ₂ A α := fun v hv ↦ by
    have hfun : (fun x : KahlerSpace hσ₂ ↦ g x.ofWithMetric * v x.ofWithMetric) =
        fun x ↦ ∑ i : Fin k, b.repr ⟨v, hv⟩ i * (g x.ofWithMetric * (b i).1 x.ofWithMetric) :=
      funext fun x ↦ by
        rw [basis_smooth_sum_apply b hv x.ofWithMetric, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hfun, integral_finset_sum_real Finset.univ
      (fun i (x : KahlerSpace hσ₂) ↦ b.repr ⟨v, hv⟩ i * (g x.ofWithMetric * (b i).1 x.ofWithMetric))
      fun i _ ↦ (hint g i).const_mul _]
    dsimp only [projB] at hg
    exact Finset.sum_eq_zero fun i _ ↦ by rw [integral_const_mul, hg i, mul_zero]
  refine ⟨fun p q hpq ↦ ?_, fun f ↦ ?_⟩
  · have hsub : bifurcationDerivCLM hσ₂ φ₀ b A α hα1.le (p - q) = 0 := by
      rw [map_sub, hpq, sub_self]
    have hM0 : Mmat (p - q).1 = 0 := funext fun i ↦ by
      have h1 : projB (bifurcationDerivCLM hσ₂ φ₀ b A α hα1.le (p - q)) i = 0 := by
        rw [hsub]; dsimp only [projB]; simp_rw [ManifoldC0Alpha.zero_apply, zero_mul, integral_zero]
      rw [bifurcationDerivCLM_apply, hproj_sub, hproj_Lw, hproj_Lc, zero_sub, neg_eq_zero] at h1
      exact h1
    have hc0 : (p - q).1 = 0 := Mmat.injective (by rwa [map_zero])
    have hw0 : (p - q).2 = 0 := eOrtho.injective <| Subtype.ext <| by
      rw [kahlerLinearOpOneOrthoEquiv_apply, map_zero, ZeroMemClass.coe_zero]
      have h1 := hsub; rw [bifurcationDerivCLM_apply, hc0] at h1
      simpa only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, sub_zero] using h1
    exact sub_eq_zero.1 (Prod.ext hc0 hw0)
  · let δc : Fin k → ℝ := Mmat.symm (-projB f)
    let g : ManifoldC0Alpha A α := f + ∑ j : Fin k, δc j • hj j
    have hg_mem : g ∈ kahlerEigenOneOrthoC0 hσ₂ A α := hmem_ortho g fun i ↦ by
      rw [hproj_add, hproj_Lc]
      have hinv : Mmat δc i = -projB f i := congrFun (Mmat.apply_symm_apply (-projB f)) i
      linarith
    refine ⟨(δc, eOrtho.symm ⟨g, hg_mem⟩), ?_⟩
    rw [bifurcationDerivCLM_apply]
    have hw_eq : kahlerLinearOp hσ₂ A α hα1.le 1 (eOrtho.symm ⟨g, hg_mem⟩).1 = g :=
      congrArg Subtype.val (eOrtho.apply_symm_apply ⟨g, hg_mem⟩)
    rw [hw_eq]; dsimp only [g]; abel

/-- **Invertibility of the bifurcation Fréchet derivative at `t = 1`**: for a Kähler–Einstein(1)
metric `σ₂ = σ₁.perturbedForm φ₀` and any basis `b` of `Λ₁(σ₂)`,
`(δc, δw) ↦ ((1/2) Δ_{σ₂} + 1) δw - ∑ j, δc j • (b_j - (1/2) dφ₀(∇_{σ₂} b_j))`
is a continuous linear equivalence
`((Fin k → ℝ) × ↥(kahlerEigenOneOrthoC2 hσ₂ A α)) ≃L[ℝ] ManifoldC0Alpha A α`. -/
def bifurcationDerivEquiv {σ₁ σ₂ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ₁ : σ₁.IsKahler E)
    (hσ₂ : σ₂.IsKahler E) (hKE₂ : IsKahlerEinstein hσ₂ 1) {φ₀ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯}
    (hφ₀ : σ₂ = σ₁.perturbedForm φ₀) {k : ℕ} (b : Module.Basis (Fin k) ℝ (kahlerEigenOneSpace hσ₂))
    (A : PrecompactAtlas E M) (α : ℝ≥0) (hα0 : 0 < α) (hα1 : α < 1) :
    ((Fin k → ℝ) × ↥(kahlerEigenOneOrthoC2 hσ₂ A α)) ≃L[ℝ] ManifoldC0Alpha A α :=
  let _ : CompleteSpace ↥(kahlerEigenOneOrthoC2 hσ₂ A α) :=
    (isClosed_kahlerEigenOneOrthoC2 hσ₂ A α).completeSpace_coe
  (LinearEquiv.ofBijective (bifurcationDerivCLM hσ₂ φ₀ b A α hα1.le).toLinearMap
    (bijective_bifurcationDerivCLM hσ₁ hσ₂ hKE₂ hφ₀ b A hα0 hα1)
  ).toContinuousLinearEquivOfContinuous (bifurcationDerivCLM hσ₂ φ₀ b A α hα1.le).continuous

theorem bifurcationDerivEquiv_apply {σ₁ σ₂ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ₁ : σ₁.IsKahler E)
    (hσ₂ : σ₂.IsKahler E) (hKE₂ : IsKahlerEinstein hσ₂ 1) {φ₀ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯}
    (hφ₀ : σ₂ = σ₁.perturbedForm φ₀) {k : ℕ} (b : Module.Basis (Fin k) ℝ (kahlerEigenOneSpace hσ₂))
    (A : PrecompactAtlas E M) (α : ℝ≥0) (hα0 : 0 < α) (hα1 : α < 1)
    (p : (Fin k → ℝ) × ↥(kahlerEigenOneOrthoC2 hσ₂ A α)) :
    bifurcationDerivEquiv hσ₁ hσ₂ hKE₂ hφ₀ b A α hα0 hα1 p =
      kahlerLinearOp hσ₂ A α hα1.le 1 p.2.1 -
        ∑ j : Fin k, p.1 j • ManifoldC0Alpha.ofSmooth A α hα1.le
          (bifurcationFlowDeriv hσ₂ φ₀ (b j).1) :=
  bifurcationDerivCLM_apply hσ₂ φ₀ b A α hα1.le p

end EigenOneAndBifurcation
end KahlerEllipticInvert
end BandoMabuchi
end TauCeti
end
