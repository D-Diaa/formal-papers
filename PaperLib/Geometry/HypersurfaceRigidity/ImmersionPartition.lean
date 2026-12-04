module

public import PaperLib.Geometry.HypersurfaceRigidity.ImmersionChartCalculus

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-!
# Chart Transitions, Intrinsic Gradients, and Compact Partitions of Unity on Immersions

Establishes global differential and measure-theoretic tools on coupled `C^2` oriented hypersurface
immersions `(ι, N) : M → ℝ^{n+1}`:
1. `C^2` smoothness of transition maps `ψ₂ ∘ φ₁` on overlaps `U₁ ∩ φ₁ ⁻¹' V₂` via the inverse
   function theorem applied to dual-frame projections, and global continuity of `H` and `A2`.
2. Intrinsic `C^1` functions (`IsImmersionC1`) and the chart-independent ambient intrinsic gradient
   vector field `immersionGrad : M → ℝ^{n+1}` satisfying `HasImmersionGradSq`.
3. Smooth compactly supported chart cutoffs, `C^1` partitions of unity on compact Hausdorff
   immersions, and global integrability and strict positivity of `IsImmersionAreaMeasure`.

## Main declarations

* `HypersurfaceRigidity.contDiffOn_chart_transition`,
  `HypersurfaceRigidity.continuous_of_hasImmersionCurvature`:
  `C^2` chart transition maps and continuity of `H` and `A2`.
* `HypersurfaceRigidity.IsImmersionC1`,
  `HypersurfaceRigidity.immersionGrad`,
  `HypersurfaceRigidity.immersionGrad_eq_on_chart`,
  `HypersurfaceRigidity.continuous_and_hasImmersionGradSq_immersionGrad`:
  intrinsic `C^1` functions and ambient intrinsic gradient vector field.
* `HypersurfaceRigidity.exists_immersion_partition_of_unity`,
  `HypersurfaceRigidity.integrable_of_isImmersionAreaMeasure`,
  `HypersurfaceRigidity.eq_zero_of_integral_eq_zero_of_nonneg_of_isImmersionAreaMeasure`:
  compact `C^1` partitions of unity and global `IsImmersionAreaMeasure` integration lemmas.
-/

public section

namespace HypersurfaceRigidity

open MeasureTheory Metric Set
open scoped Topology

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "e[" i "]" => EuclideanSpace.single i (1 : ℝ)

private lemma sum_smul_single_apply {n : ℕ} (c : Fin n → ℝ) (j : Fin n) :
    (∑ i : Fin n, c i • e[i]) j = c j := by
  simp [Pi.single_apply]

private lemma clm_finset_sum_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {ι : Type*} (s : Finset ι)
    (L : ι → E →L[ℝ] F) (v : E) :
    (∑ i ∈ s, L i) v = ∑ i ∈ s, L i v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, add_apply, ih, Finset.sum_insert ha]

private lemma contDiffOn_finset_sum_part {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {ι : Type*} (s : Finset ι) {k : WithTop ℕ∞}
    {U : Set E} {g : ι → E → F} (hg : ∀ i ∈ s, ContDiffOn ℝ k (g i) U) :
    ContDiffOn ℝ k (fun y ↦ ∑ i ∈ s, g i y) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using contDiffOn_const (c := (0 : F))
  | insert a s ha ih =>
    have h := (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
    exact h.congr fun y _ ↦ Finset.sum_insert ha

private lemma continuousOn_finset_sum_fn {X F : Type*} [TopologicalSpace X] [AddCommMonoid F]
    [TopologicalSpace F] [ContinuousAdd F] {ι : Type*} (s : Finset ι) {U : Set X}
    {g : ι → X → F} (hg : ∀ i ∈ s, ContinuousOn (g i) U) :
    ContinuousOn (fun y ↦ ∑ i ∈ s, g i y) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    have h := (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
    exact h.congr fun y _ ↦ Finset.sum_insert ha

private lemma integrable_finset_sum_fn {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {ι : Type*} (s : Finset ι) {g : ι → X → ℝ} (hg : ∀ i ∈ s, Integrable (g i) μ) :
    Integrable (fun y ↦ ∑ i ∈ s, g i y) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

/-! ### Section 1: `C^2` Chart Transitions and Continuity of Curvature -/

/-- Any overlap `U₁ ∩ φ₁ ⁻¹' V₂` between two `IsC2ImmersionChart`s is open and has `C^2` transition
map `ψ₂ ∘ φ₁`. -/
theorem contDiffOn_chart_transition {n : ℕ} {M : Type*} [TopologicalSpace M]
    {ι N : M → Euc[n + 1]}
    {U₁ U₂ : Set Euc[n]} {V₁ V₂ : Set M} {φ₁ φ₂ : Euc[n] → M} {ψ₁ ψ₂ : M → Euc[n]}
    (h₁ : IsC2ImmersionChart n ι N U₁ V₁ φ₁ ψ₁)
    (h₂ : IsC2ImmersionChart n ι N U₂ V₂ φ₂ ψ₂) :
    IsOpen (U₁ ∩ φ₁ ⁻¹' V₂) ∧ ContDiffOn ℝ 2 (ψ₂ ∘ φ₁) (U₁ ∩ φ₁ ⁻¹' V₂) := by
  let W : Set Euc[n] := U₁ ∩ φ₁ ⁻¹' V₂
  have hW_open : IsOpen W := isOpen_iff_mem_nhds.mpr fun u ⟨hu₁, hu₂⟩ ↦ by
    have hφ₁_at : ContinuousAt φ₁ u :=
      (h₁.2.2.2.2.2.2.1 u hu₁).continuousAt (h₁.1.mem_nhds hu₁)
    exact Filter.inter_mem (h₁.1.mem_nhds hu₁) (hφ₁_at.preimage_mem_nhds (h₂.2.1.mem_nhds hu₂))
  refine ⟨hW_open, fun u₁ hu₁ ↦ ?_⟩
  let p : M := φ₁ u₁
  have hp₂ : p ∈ V₂ := hu₁.2
  let u₂ : Euc[n] := ψ₂ p
  have hu₂ : u₂ ∈ U₂ := h₂.2.2.2.1 hp₂
  have hφ₂u₂ : φ₂ u₂ = p := h₂.2.2.2.2.2.1 hp₂
  have hinj₂ : Function.Injective (fderiv ℝ (ι ∘ φ₂) u₂) :=
    h₂.2.2.2.2.2.2.2.2.2.2.1 u₂ hu₂
  let P : Euc[n + 1] →L[ℝ] Euc[n] :=
    ∑ i : Fin n, (innerSL ℝ (chartDualFrame (ι ∘ φ₂) u₂ i)).smulRight e[i]
  have hPL₂ : P.comp (fderiv ℝ (ι ∘ φ₂) u₂) = ContinuousLinearMap.id ℝ Euc[n] := by
    ext v j
    have hv := euc_eq_sum_single v
    have hPj : P (fderiv ℝ (ι ∘ φ₂) u₂ v) =
        ∑ i : Fin n, inner ℝ (chartDualFrame (ι ∘ φ₂) u₂ i) (fderiv ℝ (ι ∘ φ₂) u₂ v) • e[i] := by
      dsimp [P]
      rw [clm_finset_sum_apply]
      rfl
    change (P (fderiv ℝ (ι ∘ φ₂) u₂ v)) j = v j
    rw [hPj, sum_smul_single_apply]
    conv_lhs => rw [hv, map_sum, inner_sum]
    simp_rw [map_smul, real_inner_smul_right, inner_chartDualFrame_fderiv hinj₂, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  let g : Euc[n] → Euc[n] := P ∘ (ι ∘ φ₂)
  have hg_cd : ContDiffAt ℝ 2 g u₂ :=
    P.contDiff.contDiffAt.comp u₂ (h₂.2.2.2.2.2.2.2.2.1.contDiffAt (h₂.1.mem_nhds hu₂))
  have hf₂_diff : DifferentiableAt ℝ (ι ∘ φ₂) u₂ :=
    (h₂.2.2.2.2.2.2.2.2.1.contDiffAt (h₂.1.mem_nhds hu₂)).differentiableAt (by norm_num)
  have hg_fd : HasFDerivAt g (ContinuousLinearEquiv.refl ℝ Euc[n] : Euc[n] →L[ℝ] Euc[n]) u₂ :=
    (P.hasFDerivAt.comp u₂ hf₂_diff.hasFDerivAt).congr_fderiv hPL₂
  let eloc := hg_cd.toOpenPartialHomeomorph g hg_fd (by norm_num)
  have hu₂_src : u₂ ∈ eloc.source := hg_cd.mem_toOpenPartialHomeomorph_source hg_fd (by norm_num)
  have hinv_cd : ContDiffAt ℝ 2 (hg_cd.localInverse hg_fd (by norm_num)) (g u₂) :=
    hg_cd.to_localInverse hg_fd (by norm_num)
  have hφ₁_at : ContinuousAt φ₁ u₁ :=
    (h₁.2.2.2.2.2.2.1 u₁ hu₁.1).continuousAt (h₁.1.mem_nhds hu₁.1)
  have hψ₂_at : ContinuousAt ψ₂ p :=
    (h₂.2.2.2.2.2.2.2.1 p hp₂).continuousAt (h₂.2.1.mem_nhds hp₂)
  have hcomp_at : ContinuousAt (ψ₂ ∘ φ₁) u₁ := hψ₂_at.comp hφ₁_at
  have hev_src : ∀ᶠ u in 𝓝 u₁, u ∈ W ∧ (ψ₂ ∘ φ₁) u ∈ eloc.source :=
    Filter.inter_mem (hW_open.mem_nhds hu₁)
      (hcomp_at.preimage_mem_nhds (eloc.open_source.mem_nhds hu₂_src))
  have hev_eq : (fun u ↦ hg_cd.localInverse hg_fd (by norm_num) (P ((ι ∘ φ₁) u))) =ᶠ[𝓝 u₁]
      ψ₂ ∘ φ₁ := by
    filter_upwards [hev_src] with u ⟨huW, husrc⟩
    have hφ₂_inv : φ₂ (ψ₂ (φ₁ u)) = φ₁ u := h₂.2.2.2.2.2.1 huW.2
    have hgu : P ((ι ∘ φ₁) u) = eloc (ψ₂ (φ₁ u)) := by
      change P (ι (φ₁ u)) = P (ι (φ₂ (ψ₂ (φ₁ u))))
      rw [hφ₂_inv]
    rw [hgu]
    exact eloc.left_inv husrc
  have hgu₂_eq : P ((ι ∘ φ₁) u₁) = g u₂ := by
    dsimp [g, p]; rw [hφ₂u₂]
  have hcomp_cd : ContDiffAt ℝ 2
      (fun u ↦ hg_cd.localInverse hg_fd (by norm_num) (P ((ι ∘ φ₁) u))) u₁ :=
    (hgu₂_eq ▸ hinv_cd).comp u₁
      (P.contDiff.contDiffAt.comp u₁ (h₁.2.2.2.2.2.2.2.2.1.contDiffAt (h₁.1.mem_nhds hu₁.1)))
  exact (hcomp_cd.congr_of_eventuallyEq hev_eq.symm).contDiffWithinAt

/-- Both `H` and `A2` of a `HasImmersionCurvature` witness are continuous on `M`. -/
theorem continuous_of_hasImmersionCurvature {n : ℕ} {M : Type*} [TopologicalSpace M]
    {ι N : M → Euc[n + 1]} {H A2 : M → ℝ}
    (hcurv : HasImmersionCurvature n ι N H A2) :
    Continuous H ∧ Continuous A2 := by
  have hloc : ∀ p₀ : M, ContinuousAt H p₀ ∧ ContinuousAt A2 p₀ := fun p₀ ↦ by
    rcases hcurv.1.2.2.2 p₀ with ⟨U, V, φ, ψ, hp₀V, hchart⟩
    let f := ι ∘ φ
    have hU : IsOpen U := hchart.1
    have hV : IsOpen V := hchart.2.1
    have hf : ContDiffOn ℝ 2 f U := hchart.2.2.2.2.2.2.2.2.1
    have hN : ContDiffOn ℝ 1 (N ∘ φ) U := hchart.2.2.2.2.2.2.2.2.2.1
    have hinj : ∀ u ∈ U, Function.Injective (fderiv ℝ f u) := hchart.2.2.2.2.2.2.2.2.2.2.1
    let sEntry : Euc[n] → Fin n → Fin n → ℝ :=
      fun u i j ↦ inner ℝ (chartDualFrame f u i) (fderiv ℝ (N ∘ φ) u e[j])
    have hs_cont : ∀ i j : Fin n, ContinuousOn (fun u ↦ sEntry u i j) U := fun i j ↦
      (contDiffOn_chartDualFrame hU hf hinj i).continuousOn.inner
        (((ContinuousLinearMap.apply ℝ Euc[n + 1] e[j]).continuous.comp_continuousOn
          (hN.continuousOn_fderiv_of_isOpen hU le_rfl)))
    have hS_mat : ∀ u ∈ U, ∀ S : Euc[n] →L[ℝ] Euc[n],
        (∀ v, fderiv ℝ (N ∘ φ) u v = fderiv ℝ f u (S v)) →
        ∀ i j : Fin n, (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
          (EuclideanSpace.basisFun (Fin n) ℝ).toBasis S.toLinearMap) i j = sEntry u i j := by
      intro u hu S hS i j
      have hv : S e[j] = ∑ m : Fin n, ((S e[j]) m) • e[m] := euc_eq_sum_single (S e[j])
      have hinner : sEntry u i j = (S e[j]) i := by
        dsimp [sEntry]
        conv_lhs => rw [hS e[j], hv, map_sum, inner_sum]
        simp_rw [map_smul, real_inner_smul_right, inner_chartDualFrame_fderiv (hinj u hu),
          mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      rw [hinner]
      simp [LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply]
    have hH_eq : ∀ u ∈ U, H (φ u) = ∑ i : Fin n, sEntry u i i := fun u hu ↦ by
      rcases hcurv.2 U V φ ψ hchart u hu with ⟨S, hS, hH, -⟩
      rw [hH, LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun (Fin n) ℝ).toBasis]
      exact Finset.sum_congr rfl fun i _ ↦ hS_mat u hu S hS i i
    have hA2_eq : ∀ u ∈ U, A2 (φ u) = ∑ i : Fin n, ∑ j : Fin n, sEntry u i j * sEntry u j i :=
      fun u hu ↦ by
        rcases hcurv.2 U V φ ψ hchart u hu with ⟨S, hS, -, hA2⟩
        let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
        rw [hA2, LinearMap.trace_eq_matrix_trace ℝ b, LinearMap.toMatrix_comp b b b]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Matrix.diag_apply, Matrix.mul_apply]
        exact Finset.sum_congr rfl fun j _ ↦ by
          rw [hS_mat u hu S hS i j, hS_mat u hu S hS j i]
    have hψ_at : ContinuousAt ψ p₀ :=
      (hchart.2.2.2.2.2.2.2.1 p₀ hp₀V).continuousAt (hV.mem_nhds hp₀V)
    have hH_u : ContinuousAt (fun u ↦ ∑ i : Fin n, sEntry u i i) (ψ p₀) :=
      (continuousOn_finset_sum_fn Finset.univ fun i _ ↦ hs_cont i i).continuousAt
        (hU.mem_nhds (hchart.2.2.2.1 hp₀V))
    have hA2_u : ContinuousAt (fun u ↦ ∑ i : Fin n, ∑ j : Fin n, sEntry u i j * sEntry u j i)
        (ψ p₀) :=
      (continuousOn_finset_sum_fn Finset.univ fun i _ ↦
        continuousOn_finset_sum_fn Finset.univ fun j _ ↦
          (hs_cont i j).mul (hs_cont j i)).continuousAt
        (hU.mem_nhds (hchart.2.2.2.1 hp₀V))
    have hev_H : (fun p ↦ ∑ i : Fin n, sEntry (ψ p) i i) =ᶠ[𝓝 p₀] H := by
      filter_upwards [hV.mem_nhds hp₀V] with p hpV
      rw [← hH_eq (ψ p) (hchart.2.2.2.1 hpV), hchart.2.2.2.2.2.1 hpV]
    have hev_A2 : (fun p ↦ ∑ i : Fin n, ∑ j : Fin n, sEntry (ψ p) i j * sEntry (ψ p) j i) =ᶠ[𝓝 p₀]
        A2 := by
      filter_upwards [hV.mem_nhds hp₀V] with p hpV
      rw [← hA2_eq (ψ p) (hchart.2.2.2.1 hpV), hchart.2.2.2.2.2.1 hpV]
    exact ⟨(hH_u.comp hψ_at).congr hev_H, (hA2_u.comp hψ_at).congr hev_A2⟩
  exact ⟨continuous_iff_continuousAt.mpr fun p ↦ (hloc p).1,
    continuous_iff_continuousAt.mpr fun p ↦ (hloc p).2⟩

/-! ### Section 2: Intrinsic `C^1` Functions and Ambient Gradient Vector Field -/

/-- Predicate that `g : M → ℝ` is `C^1` in every `IsC2ImmersionChart` of `(ι, N)`. -/
def IsImmersionC1 (n : ℕ) {M : Type*} [TopologicalSpace M] (ι N : M → Euc[n + 1])
    (g : M → ℝ) : Prop :=
  ∀ U V φ ψ, IsC2ImmersionChart n ι N U V φ ψ → ContDiffOn ℝ 1 (g ∘ φ) U

lemma isImmersionC1_iff (n : ℕ) {M : Type*} [TopologicalSpace M] (ι N : M → Euc[n + 1])
    (g : M → ℝ) :
    IsImmersionC1 n ι N g ↔
      ∀ U V φ ψ, IsC2ImmersionChart n ι N U V φ ψ → ContDiffOn ℝ 1 (g ∘ φ) U := by
  unfold IsImmersionC1; rfl

/-- Every `IsImmersionC1` function on a `C^2` oriented immersion is continuous on `M`. -/
theorem IsImmersionC1.continuous {n : ℕ} {M : Type*} [TopologicalSpace M]
    {ι N : M → Euc[n + 1]} (himm : IsC2OrientedImmersion n ι N) {g : M → ℝ}
    (hg : IsImmersionC1 n ι N g) : Continuous g := by
  refine continuous_iff_continuousAt.mpr fun p₀ ↦ ?_
  rcases himm.2.2.2 p₀ with ⟨U, V, φ, ψ, hp₀V, hchart⟩
  have hψ_at : ContinuousAt ψ p₀ :=
    (hchart.2.2.2.2.2.2.2.1 p₀ hp₀V).continuousAt (hchart.2.1.mem_nhds hp₀V)
  have hgφ_at : ContinuousAt (g ∘ φ) (ψ p₀) :=
    (hg U V φ ψ hchart).continuousOn.continuousAt (hchart.1.mem_nhds (hchart.2.2.2.1 hp₀V))
  have hev : (g ∘ φ) ∘ ψ =ᶠ[𝓝 p₀] g := by
    filter_upwards [hchart.2.1.mem_nhds hp₀V] with p hpV
    simp [Function.comp_apply, hchart.2.2.2.2.2.1 hpV]
  exact (hgφ_at.comp hψ_at).congr hev

/-- Constant functions satisfy `IsImmersionC1`. -/
theorem isImmersionC1_const (n : ℕ) {M : Type*} [TopologicalSpace M] (ι N : M → Euc[n + 1])
    (c : ℝ) : IsImmersionC1 n ι N (fun _ ↦ c) :=
  fun _ _ _ _ _ ↦ contDiffOn_const

/-- Sums of `IsImmersionC1` functions satisfy `IsImmersionC1`. -/
theorem IsImmersionC1.add {n : ℕ} {M : Type*} [TopologicalSpace M] {ι N : M → Euc[n + 1]}
    {g₁ g₂ : M → ℝ} (h₁ : IsImmersionC1 n ι N g₁) (h₂ : IsImmersionC1 n ι N g₂) :
    IsImmersionC1 n ι N (fun p ↦ g₁ p + g₂ p) :=
  fun U V φ ψ hc ↦ (h₁ U V φ ψ hc).add (h₂ U V φ ψ hc)

/-- Products of `IsImmersionC1` functions satisfy `IsImmersionC1`. -/
theorem IsImmersionC1.mul {n : ℕ} {M : Type*} [TopologicalSpace M] {ι N : M → Euc[n + 1]}
    {g₁ g₂ : M → ℝ} (h₁ : IsImmersionC1 n ι N g₁) (h₂ : IsImmersionC1 n ι N g₂) :
    IsImmersionC1 n ι N (fun p ↦ g₁ p * g₂ p) :=
  fun U V φ ψ hc ↦ (h₁ U V φ ψ hc).mul (h₂ U V φ ψ hc)

/-- Scalar multiples of `IsImmersionC1` functions satisfy `IsImmersionC1`. -/
theorem IsImmersionC1.const_mul {n : ℕ} {M : Type*} [TopologicalSpace M] {ι N : M → Euc[n + 1]}
    {g : M → ℝ} (hg : IsImmersionC1 n ι N g) (c : ℝ) :
    IsImmersionC1 n ι N (fun p ↦ c * g p) :=
  (isImmersionC1_const n ι N c).mul hg

/-- Differences of `IsImmersionC1` functions satisfy `IsImmersionC1`. -/
theorem IsImmersionC1.sub {n : ℕ} {M : Type*} [TopologicalSpace M] {ι N : M → Euc[n + 1]}
    {g₁ g₂ : M → ℝ} (h₁ : IsImmersionC1 n ι N g₁) (h₂ : IsImmersionC1 n ι N g₂) :
    IsImmersionC1 n ι N (fun p ↦ g₁ p - g₂ p) :=
  fun U V φ ψ hc ↦ (h₁ U V φ ψ hc).sub (h₂ U V φ ψ hc)

/-- Support function `p ↦ ⟨ι p, N p⟩` satisfies `IsImmersionC1`. -/
theorem isImmersionC1_inner_pos_normal (n : ℕ) {M : Type*} [TopologicalSpace M]
    (ι N : M → Euc[n + 1]) :
    IsImmersionC1 n ι N (fun p ↦ inner ℝ (ι p) (N p)) :=
  fun _ _ _ _ hc ↦ (hc.2.2.2.2.2.2.2.2.1.of_le one_le_two).inner ℝ hc.2.2.2.2.2.2.2.2.2.1

/-- Ambient intrinsic gradient vector field `∇_M g : M → ℝ^{n+1}` of `g : M → ℝ` along `(ι, N)`. -/
noncomputable def immersionGrad (n : ℕ) {M : Type*} [TopologicalSpace M]
    (ι N : M → Euc[n + 1]) (g : M → ℝ) (p : M) : Euc[n + 1] := by
  classical
  exact if h : ∃ U V φ ψ, p ∈ V ∧ IsC2ImmersionChart n ι N U V φ ψ then
    let φ := h.choose_spec.choose_spec.choose
    let ψ := h.choose_spec.choose_spec.choose_spec.choose
    ∑ i : Fin n, fderiv ℝ (g ∘ φ) (ψ p) e[i] • chartDualFrame (ι ∘ φ) (ψ p) i
  else 0

/-- Chart-independence formula for `immersionGrad n ι N g (φ u)` on any `IsC2ImmersionChart`. -/
theorem immersionGrad_eq_on_chart {n : ℕ} {M : Type*} [TopologicalSpace M]
    {ι N : M → Euc[n + 1]} (himm : IsC2OrientedImmersion n ι N)
    {g : M → ℝ} (hg : IsImmersionC1 n ι N g)
    {U : Set Euc[n]} {V : Set M} {φ : Euc[n] → M} {ψ : M → Euc[n]}
    (hchart : IsC2ImmersionChart n ι N U V φ ψ) {u : Euc[n]} (hu : u ∈ U) :
    immersionGrad n ι N g (φ u) =
      ∑ i : Fin n, fderiv ℝ (g ∘ φ) u e[i] • chartDualFrame (ι ∘ φ) u i := by
  classical
  let p := φ u
  have hex : ∃ U' V' φ' ψ', p ∈ V' ∧ IsC2ImmersionChart n ι N U' V' φ' ψ' := himm.2.2.2 p
  have hdef : immersionGrad n ι N g p =
      ∑ i : Fin n, fderiv ℝ (g ∘ hex.choose_spec.choose_spec.choose)
        (hex.choose_spec.choose_spec.choose_spec.choose p) e[i] •
        chartDualFrame (ι ∘ hex.choose_spec.choose_spec.choose)
          (hex.choose_spec.choose_spec.choose_spec.choose p) i := by
    unfold immersionGrad
    simp only [hex, ↓reduceDIte]
  let U' := hex.choose
  let V' := hex.choose_spec.choose
  let φ' := hex.choose_spec.choose_spec.choose
  let ψ' := hex.choose_spec.choose_spec.choose_spec.choose
  have hpV' : p ∈ V' := hex.choose_spec.choose_spec.choose_spec.choose_spec.1
  have hchart' : IsC2ImmersionChart n ι N U' V' φ' ψ' :=
    hex.choose_spec.choose_spec.choose_spec.choose_spec.2
  change immersionGrad n ι N g p = _
  rw [hdef]
  let u' := ψ' p
  have hu' : u' ∈ U' := hchart'.2.2.2.1 hpV'
  have hφ'u' : φ' u' = p := hchart'.2.2.2.2.2.1 hpV'
  rcases contDiffOn_chart_transition hchart hchart' with ⟨hW_open, hτ_cd⟩
  have huW : u ∈ U ∩ φ ⁻¹' V' := ⟨hu, hpV'⟩
  have hτ_diff : DifferentiableAt ℝ (ψ' ∘ φ) u :=
    (hτ_cd.contDiffAt (hW_open.mem_nhds huW)).differentiableAt (by norm_num)
  have hτ_u : (ψ' ∘ φ) u = u' := rfl
  have hg'_diff : DifferentiableAt ℝ (g ∘ φ') u' :=
    ((hg U' V' φ' ψ' hchart').contDiffAt (hchart'.1.mem_nhds hu')).differentiableAt one_ne_zero
  have hf'_diff : DifferentiableAt ℝ (ι ∘ φ') u' :=
    (hchart'.2.2.2.2.2.2.2.2.1.contDiffAt (hchart'.1.mem_nhds hu')).differentiableAt (by norm_num)
  have hg_ev : (g ∘ φ') ∘ (ψ' ∘ φ) =ᶠ[𝓝 u] g ∘ φ := by
    filter_upwards [hW_open.mem_nhds huW] with w hw
    simp [Function.comp_apply, hchart'.2.2.2.2.2.1 hw.2]
  have hf_ev : (ι ∘ φ') ∘ (ψ' ∘ φ) =ᶠ[𝓝 u] ι ∘ φ := by
    filter_upwards [hW_open.mem_nhds huW] with w hw
    simp [Function.comp_apply, hchart'.2.2.2.2.2.1 hw.2]
  have hg_chain : fderiv ℝ (g ∘ φ) u = (fderiv ℝ (g ∘ φ') u').comp (fderiv ℝ (ψ' ∘ φ) u) := by
    rw [← hg_ev.fderiv_eq]
    exact ((hτ_u.symm ▸ hg'_diff.hasFDerivAt).comp u hτ_diff.hasFDerivAt).fderiv
  have hf_chain : fderiv ℝ (ι ∘ φ) u = (fderiv ℝ (ι ∘ φ') u').comp (fderiv ℝ (ψ' ∘ φ) u) := by
    rw [← hf_ev.fderiv_eq]
    exact ((hτ_u.symm ▸ hf'_diff.hasFDerivAt).comp u hτ_diff.hasFDerivAt).fderiv
  let W₁ := ∑ i : Fin n, fderiv ℝ (g ∘ φ') u' e[i] • chartDualFrame (ι ∘ φ') u' i
  let W₂ := ∑ i : Fin n, fderiv ℝ (g ∘ φ) u e[i] • chartDualFrame (ι ∘ φ) u i
  change W₁ = W₂
  have hW₁_tan : ∀ m : Fin n, inner ℝ W₁ (fderiv ℝ (ι ∘ φ) u e[m]) = fderiv ℝ (g ∘ φ) u e[m] := by
    intro m
    let v' := fderiv ℝ (ψ' ∘ φ) u e[m]
    have hv' := euc_eq_sum_single v'
    rw [hf_chain, hg_chain, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    change inner ℝ W₁ (fderiv ℝ (ι ∘ φ') u' v') = fderiv ℝ (g ∘ φ') u' v'
    rw [hv', map_sum, map_sum, inner_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, map_smul, real_inner_smul_right, smul_eq_mul]
    have hk : inner ℝ W₁ (fderiv ℝ (ι ∘ φ') u' e[k]) = fderiv ℝ (g ∘ φ') u' e[k] := by
      dsimp [W₁]
      rw [sum_inner]
      simp_rw [real_inner_smul_left,
        inner_chartDualFrame_fderiv (hchart'.2.2.2.2.2.2.2.2.2.2.1 u' hu'), mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hk, mul_comm]
  have hW₂_tan : ∀ m : Fin n, inner ℝ W₂ (fderiv ℝ (ι ∘ φ) u e[m]) = fderiv ℝ (g ∘ φ) u e[m] := by
    intro m
    dsimp [W₂]
    rw [sum_inner]
    simp_rw [real_inner_smul_left, inner_chartDualFrame_fderiv (hchart.2.2.2.2.2.2.2.2.2.2.1 u hu),
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hW₁_norm : inner ℝ W₁ (N (φ u)) = 0 := by
    dsimp [W₁]
    rw [show φ u = φ' u' from hφ'u'.symm, sum_inner]
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [real_inner_smul_left, inner_chartDualFrame_normal hchart' hu' i, mul_zero]
  have hW₂_norm : inner ℝ W₂ (N (φ u)) = 0 := by
    dsimp [W₂]
    rw [sum_inner]
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [real_inner_smul_left, inner_chartDualFrame_normal hchart hu i, mul_zero]
  have h₁ := (eq_sum_chartDualFrame_and_normal himm.2.2.1 hchart hu W₁).2
  have h₂ := (eq_sum_chartDualFrame_and_normal himm.2.2.1 hchart hu W₂).2
  rw [hW₁_norm, zero_smul, add_zero] at h₁
  rw [hW₂_norm, zero_smul, add_zero] at h₂
  rw [h₁, h₂]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [hW₁_tan m, hW₂_tan m]

/-- Continuity and `HasImmersionGradSq` characterization of `immersionGrad`. -/
theorem continuous_and_hasImmersionGradSq_immersionGrad {n : ℕ} {M : Type*} [TopologicalSpace M]
    {ι N : M → Euc[n + 1]} (himm : IsC2OrientedImmersion n ι N)
    {g : M → ℝ} (hg : IsImmersionC1 n ι N g) :
    Continuous (immersionGrad n ι N g) ∧
      HasImmersionGradSq n ι N g (fun p ↦ ‖immersionGrad n ι N g p‖ ^ 2) := by
  constructor
  · refine continuous_iff_continuousAt.mpr fun p₀ ↦ ?_
    rcases himm.2.2.2 p₀ with ⟨U, V, φ, ψ, hp₀V, hchart⟩
    have hU : IsOpen U := hchart.1
    have hV : IsOpen V := hchart.2.1
    have hf : ContDiffOn ℝ 2 (ι ∘ φ) U := hchart.2.2.2.2.2.2.2.2.1
    have hinj : ∀ u ∈ U, Function.Injective (fderiv ℝ (ι ∘ φ) u) :=
      hchart.2.2.2.2.2.2.2.2.2.2.1
    have hg_cd : ContDiffOn ℝ 1 (g ∘ φ) U := hg U V φ ψ hchart
    have hu_cont : ContinuousOn
        (fun u ↦ ∑ i : Fin n, fderiv ℝ (g ∘ φ) u e[i] • chartDualFrame (ι ∘ φ) u i) U :=
      continuousOn_finset_sum_fn Finset.univ fun i _ ↦
        (((ContinuousLinearMap.apply ℝ ℝ e[i]).continuous.comp_continuousOn
          (hg_cd.continuousOn_fderiv_of_isOpen hU le_rfl)).smul
          (contDiffOn_chartDualFrame hU hf hinj i).continuousOn)
    have hψ_at : ContinuousAt ψ p₀ :=
      (hchart.2.2.2.2.2.2.2.1 p₀ hp₀V).continuousAt (hV.mem_nhds hp₀V)
    have hev : (fun p ↦ ∑ i : Fin n, fderiv ℝ (g ∘ φ) (ψ p) e[i] •
        chartDualFrame (ι ∘ φ) (ψ p) i) =ᶠ[𝓝 p₀] immersionGrad n ι N g := by
      filter_upwards [hV.mem_nhds hp₀V] with p hpV
      rw [← immersionGrad_eq_on_chart himm hg hchart (hchart.2.2.2.1 hpV),
        hchart.2.2.2.2.2.1 hpV]
    exact ((hu_cont.continuousAt (hU.mem_nhds (hchart.2.2.2.1 hp₀V))).comp hψ_at).congr hev
  · rw [hasImmersionGradSq_iff]
    intro U V φ ψ hchart
    refine ⟨hg U V φ ψ hchart, fun u hu ↦ ?_⟩
    let v₀ : Euc[n] :=
      ∑ j : Fin n, (∑ i : Fin n, (chartGramMatrix (ι ∘ φ) u)⁻¹ i j * fderiv ℝ (g ∘ φ) u e[i]) •
        e[j]
    have hLv₀ : fderiv ℝ (ι ∘ φ) u v₀ = immersionGrad n ι N g (φ u) := by
      rw [immersionGrad_eq_on_chart himm hg hchart hu]
      dsimp [v₀]
      rw [map_sum]
      simp_rw [map_smul, Finset.sum_smul, chartDualFrame_def, Finset.smul_sum, smul_smul,
        mul_comm ((chartGramMatrix (ι ∘ φ) u)⁻¹ _ _)]
      exact Finset.sum_comm
    refine ⟨v₀, fun v ↦ ?_, by rw [hLv₀]⟩
    rw [hLv₀, immersionGrad_eq_on_chart himm hg hchart hu, euc_eq_sum_single v, map_sum,
      map_sum, inner_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [map_smul, map_smul, real_inner_smul_right, smul_eq_mul, sum_inner]
    simp_rw [real_inner_smul_left,
      inner_chartDualFrame_fderiv (hchart.2.2.2.2.2.2.2.2.2.2.1 u hu), mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Constant rule for `immersionGrad`. -/
theorem immersionGrad_const {n : ℕ} {M : Type*} [TopologicalSpace M]
    {ι N : M → Euc[n + 1]} (himm : IsC2OrientedImmersion n ι N) (c : ℝ) (p : M) :
    immersionGrad n ι N (fun _ ↦ c) p = 0 := by
  rcases himm.2.2.2 p with ⟨U, V, φ, ψ, hpV, hchart⟩
  rw [← hchart.2.2.2.2.2.1 hpV,
    immersionGrad_eq_on_chart himm (isImmersionC1_const n ι N c) hchart (hchart.2.2.2.1 hpV)]
  simp [Function.comp_def]

/-- Additivity of `immersionGrad`. -/
theorem immersionGrad_add {n : ℕ} {M : Type*} [TopologicalSpace M]
    {ι N : M → Euc[n + 1]} (himm : IsC2OrientedImmersion n ι N)
    {g₁ g₂ : M → ℝ} (h₁ : IsImmersionC1 n ι N g₁) (h₂ : IsImmersionC1 n ι N g₂) (p : M) :
    immersionGrad n ι N (fun q ↦ g₁ q + g₂ q) p =
      immersionGrad n ι N g₁ p + immersionGrad n ι N g₂ p := by
  rcases himm.2.2.2 p with ⟨U, V, φ, ψ, hpV, hchart⟩
  have hu : ψ p ∈ U := hchart.2.2.2.1 hpV
  have hd₁ : DifferentiableAt ℝ (g₁ ∘ φ) (ψ p) :=
    ((h₁ U V φ ψ hchart).contDiffAt (hchart.1.mem_nhds hu)).differentiableAt one_ne_zero
  have hd₂ : DifferentiableAt ℝ (g₂ ∘ φ) (ψ p) :=
    ((h₂ U V φ ψ hchart).contDiffAt (hchart.1.mem_nhds hu)).differentiableAt one_ne_zero
  rw [← hchart.2.2.2.2.2.1 hpV, immersionGrad_eq_on_chart himm (h₁.add h₂) hchart hu,
    immersionGrad_eq_on_chart himm h₁ hchart hu, immersionGrad_eq_on_chart himm h₂ hchart hu,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hfadd : fderiv ℝ ((fun q ↦ g₁ q + g₂ q) ∘ φ) (ψ p) =
      fderiv ℝ (g₁ ∘ φ) (ψ p) + fderiv ℝ (g₂ ∘ φ) (ψ p) :=
    (hd₁.hasFDerivAt.add hd₂.hasFDerivAt).fderiv
  rw [hfadd, add_apply, add_smul]

/-- Scalar multiplication rule for `immersionGrad`. -/
theorem immersionGrad_const_mul {n : ℕ} {M : Type*} [TopologicalSpace M]
    {ι N : M → Euc[n + 1]} (himm : IsC2OrientedImmersion n ι N)
    {g : M → ℝ} (hg : IsImmersionC1 n ι N g) (c : ℝ) (p : M) :
    immersionGrad n ι N (fun q ↦ c * g q) p = c • immersionGrad n ι N g p := by
  rcases himm.2.2.2 p with ⟨U, V, φ, ψ, hpV, hchart⟩
  have hu : ψ p ∈ U := hchart.2.2.2.1 hpV
  have hd : DifferentiableAt ℝ (g ∘ φ) (ψ p) :=
    ((hg U V φ ψ hchart).contDiffAt (hchart.1.mem_nhds hu)).differentiableAt one_ne_zero
  rw [← hchart.2.2.2.2.2.1 hpV, immersionGrad_eq_on_chart himm (hg.const_mul c) hchart hu,
    immersionGrad_eq_on_chart himm hg hchart hu, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hfmul : fderiv ℝ ((fun q ↦ c * g q) ∘ φ) (ψ p) = c • fderiv ℝ (g ∘ φ) (ψ p) :=
    (hd.hasFDerivAt.const_mul c).fderiv
  rw [hfmul, smul_apply, smul_eq_mul, mul_smul]

/-- Finite-sum linearity of `immersionGrad`. -/
theorem immersionGrad_finset_sum {n : ℕ} {M : Type*} [TopologicalSpace M]
    {ι N : M → Euc[n + 1]} (himm : IsC2OrientedImmersion n ι N)
    {α : Type*} (s : Finset α) {g : α → M → ℝ}
    (hg : ∀ a ∈ s, IsImmersionC1 n ι N (g a)) (p : M) :
    immersionGrad n ι N (fun q ↦ ∑ a ∈ s, g a q) p =
      ∑ a ∈ s, immersionGrad n ι N (g a) p := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using immersionGrad_const himm 0 p
  | insert a s ha ih =>
    have hsum_c1 : ∀ t : Finset α, (∀ b ∈ t, IsImmersionC1 n ι N (g b)) →
        IsImmersionC1 n ι N (fun q ↦ ∑ b ∈ t, g b q) := by
      intro t ht
      induction t using Finset.induction_on with
      | empty => simpa using isImmersionC1_const n ι N 0
      | insert b t hb iht =>
        simpa [Finset.sum_insert hb] using
          (ht b (Finset.mem_insert_self b t)).add
            (iht fun c hc ↦ ht c (Finset.mem_insert_of_mem hc))
    simp_rw [Finset.sum_insert ha]
    rw [immersionGrad_add himm (hg a (Finset.mem_insert_self a s))
      (hsum_c1 s fun b hb ↦ hg b (Finset.mem_insert_of_mem hb)) p,
      ih fun b hb ↦ hg b (Finset.mem_insert_of_mem hb)]

/-! ### Section 3: Smooth Chart Cutoffs, Partitions of Unity, and Area-Measure Positivity -/

private lemma exists_chart_cutoff_pushforward {n : ℕ} {M : Type*} [TopologicalSpace M]
    [T2Space M] {ι N : M → Euc[n + 1]} (himm : IsC2OrientedImmersion n ι N) (p : M) :
    ∃ (U : Set Euc[n]) (V : Set M) (φ : Euc[n] → M) (ψ : M → Euc[n])
      (χ : Euc[n] → ℝ) (B : M → ℝ),
      p ∈ V ∧ IsC2ImmersionChart n ι N U V φ ψ ∧
      ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ U ∧
      (∀ u, χ u ∈ Icc (0 : ℝ) 1) ∧ χ (ψ p) = 1 ∧
      (∀ q, B q ∈ Icc (0 : ℝ) 1) ∧ B p = 1 ∧
      Continuous B ∧ tsupport B ⊆ V ∧ IsImmersionC1 n ι N B ∧
      (∀ u ∈ U, B (φ u) = χ u) := by
  classical
  rcases himm.2.2.2 p with ⟨U, V, φ, ψ, hpV, hchart⟩
  have hu : ψ p ∈ U := hchart.2.2.2.1 hpV
  rcases (isCompact_singleton (x := ψ p)).exists_contDiff_cutoff hchart.1
      (singleton_subset_iff.mpr hu) with ⟨χ, hχ_cd, hχ_rg, hχ_one, hχ_cpt, hχ_ts⟩
  have hχ_mem : ∀ u, χ u ∈ Icc (0 : ℝ) 1 := fun u ↦ hχ_rg (mem_range_self u)
  have hχ_p : χ (ψ p) = 1 := interior_subset (hχ_one (mem_singleton _))
  let B : M → ℝ := fun q ↦ if q ∈ V then χ (ψ q) else 0
  let K_M : Set M := φ '' tsupport χ
  have hKM_cpt : IsCompact K_M :=
    hχ_cpt.isCompact.image_of_continuousOn (hchart.2.2.2.2.2.2.1.mono hχ_ts)
  have hKM_sub : K_M ⊆ V := fun q ⟨u, hu_ts, hq⟩ ↦ hq ▸ hchart.2.2.1 (hχ_ts hu_ts)
  have hsupp_B : Function.support B ⊆ K_M := fun q hq ↦ by
    by_cases hqV : q ∈ V
    · have hχq : χ (ψ q) ≠ 0 := by simpa [B, hqV] using hq
      exact ⟨ψ q, subset_tsupport χ hχq, hchart.2.2.2.2.2.1 hqV⟩
    · exfalso; exact hq (by simp [B, hqV])
  have hts_B : tsupport B ⊆ K_M := closure_minimal hsupp_B hKM_cpt.isClosed
  have hB_cont : Continuous B := continuous_iff_continuousAt.mpr fun q ↦ by
    by_cases hqV : q ∈ V
    · have hψ_at : ContinuousAt ψ q :=
        (hchart.2.2.2.2.2.2.2.1 q hqV).continuousAt (hchart.2.1.mem_nhds hqV)
      have hev : (χ ∘ ψ) =ᶠ[𝓝 q] B := by
        filter_upwards [hchart.2.1.mem_nhds hqV] with r hr
        simp [B, hr]
      exact (hχ_cd.continuous.continuousAt.comp hψ_at).congr hev
    · have hqK : q ∉ K_M := fun h ↦ hqV (hKM_sub h)
      have hev : (fun _ : M ↦ (0 : ℝ)) =ᶠ[𝓝 q] B := by
        filter_upwards [hKM_cpt.isClosed.isOpen_compl.mem_nhds hqK] with r hr
        by_contra hne0
        exact hr (hsupp_B (Ne.symm hne0))
      exact continuousAt_const.congr hev
  have hB_c1 : IsImmersionC1 n ι N B := fun U' V' φ' ψ' hchart' u' hu' ↦ by
    by_cases hqV : φ' u' ∈ V
    · rcases contDiffOn_chart_transition hchart' hchart with ⟨hW_open, hτ_cd⟩
      have hu'W : u' ∈ U' ∩ φ' ⁻¹' V := ⟨hu', hqV⟩
      have hev : χ ∘ (ψ ∘ φ') =ᶠ[𝓝 u'] B ∘ φ' := by
        filter_upwards [hW_open.mem_nhds hu'W] with w hw
        have hwV : φ' w ∈ V := hw.2
        simp [B, Function.comp_apply, hwV]
      exact (((hχ_cd.of_le (by simp)).contDiffAt.comp u'
        ((hτ_cd.of_le one_le_two).contDiffAt (hW_open.mem_nhds hu'W))).congr_of_eventuallyEq
          hev.symm).contDiffWithinAt
    · have hφ'_at : ContinuousAt φ' u' :=
        (hchart'.2.2.2.2.2.2.1 u' hu').continuousAt (hchart'.1.mem_nhds hu')
      have hqK : φ' u' ∉ K_M := fun h ↦ hqV (hKM_sub h)
      have hev : (fun _ : Euc[n] ↦ (0 : ℝ)) =ᶠ[𝓝 u'] B ∘ φ' := by
        filter_upwards [hφ'_at.preimage_mem_nhds
          (hKM_cpt.isClosed.isOpen_compl.mem_nhds hqK)] with w hw
        change 0 = B (φ' w)
        by_contra hne0
        exact hw (hsupp_B (Ne.symm hne0))
      exact (contDiffAt_const.congr_of_eventuallyEq hev.symm).contDiffWithinAt
  have hB_mem : ∀ q, B q ∈ Icc (0 : ℝ) 1 := fun q ↦ by
    by_cases hqV : q ∈ V
    · simp only [B, hqV, ↓reduceIte]; exact hχ_mem (ψ q)
    · simp only [B, hqV, ↓reduceIte]; exact ⟨le_rfl, zero_le_one⟩
  have hB_φ : ∀ u ∈ U, B (φ u) = χ u := fun u huU ↦ by
    simp only [B, hchart.2.2.1 huU, ↓reduceIte, hchart.2.2.2.2.1 huU]
  exact ⟨U, V, φ, ψ, χ, B, hpV, hchart, hχ_cd, hχ_cpt, hχ_ts, hχ_mem, hχ_p, hB_mem,
    by simp only [B, hpV, ↓reduceIte, hχ_p], hB_cont, hts_B.trans hKM_sub, hB_c1, hB_φ⟩

/-- Compact Hausdorff `C^2` oriented immersions admit a finite `C^1` partition of unity subordinate
to an atlas of `IsC2ImmersionChart`s, together with compactly supported `C^1` chart representatives.
-/
theorem exists_immersion_partition_of_unity {n : ℕ} {M : Type*} [TopologicalSpace M]
    [T2Space M] [CompactSpace M] {ι N : M → Euc[n + 1]}
    (himm : IsC2OrientedImmersion n ι N) :
    ∃ (m : ℕ) (U : Fin m → Set Euc[n]) (V : Fin m → Set M)
      (φ : Fin m → Euc[n] → M) (ψ : Fin m → M → Euc[n])
      (ρ : Fin m → M → ℝ) (η : Fin m → Euc[n] → ℝ),
      (∀ α, IsC2ImmersionChart n ι N (U α) (V α) (φ α) (ψ α)) ∧
      (∀ α p, 0 ≤ ρ α p) ∧
      (∀ p, ∑ α, ρ α p = 1) ∧
      (∀ α, Continuous (ρ α) ∧ tsupport (ρ α) ⊆ V α ∧ IsImmersionC1 n ι N (ρ α)) ∧
      (∀ α, ContDiff ℝ 1 (η α) ∧ HasCompactSupport (η α) ∧ tsupport (η α) ⊆ U α ∧
        ∀ u ∈ U α, η α u = ρ α (φ α u)) := by
  classical
  by_cases hne : Nonempty M
  · choose U₀ V₀ φ₀ ψ₀ χ₀ B₀ _ hchart₀ hχ_cd₀ hχ_cpt₀ hχ_ts₀ _ _ hB_mem₀ hB_one₀
      hB_cont₀ hB_ts₀ hB_c1₀ hB_φ₀ using exists_chart_cutoff_pushforward himm
    rcases isCompact_univ.elim_finite_subcover (fun p : M ↦ {q : M | 0 < B₀ p q})
        (fun p ↦ isOpen_lt continuous_const (hB_cont₀ p))
        (fun q _ ↦ mem_iUnion.mpr ⟨q, by rw [Set.mem_ofPred_eq, hB_one₀ q]; exact zero_lt_one⟩) with
      ⟨F, hFcov⟩
    let m := Fintype.card F
    let eF : Fin m ≃ F := (Fintype.equivFin F).symm
    let S : M → ℝ := fun q ↦ ∑ α : Fin m, B₀ (eF α).1 q
    have hS_pos : ∀ q : M, 0 < S q := fun q ↦ by
      rcases mem_iUnion₂.mp (hFcov (mem_univ q)) with ⟨p, hpF, hpq⟩
      let α₀ : Fin m := eF.symm ⟨p, hpF⟩
      have hle := Finset.single_le_sum (f := fun α : Fin m ↦ B₀ (eF α).1 q)
        (fun α _ ↦ (hB_mem₀ (eF α).1 q).1) (Finset.mem_univ α₀)
      have hα₀ : (eF α₀).1 = p := by simp [α₀]
      have hpq' : 0 < B₀ p q := hpq
      linarith [hα₀ ▸ hpq']
    have hS_cont : Continuous S := continuousOn_univ.mp
      (continuousOn_finset_sum_fn Finset.univ fun α _ ↦ (hB_cont₀ (eF α).1).continuousOn)
    have hS_c1 : IsImmersionC1 n ι N S := fun U' V' φ' ψ' hc' ↦
      contDiffOn_finset_sum_part Finset.univ fun α _ ↦ hB_c1₀ (eF α).1 U' V' φ' ψ' hc'
    let ρ : Fin m → M → ℝ := fun α q ↦ B₀ (eF α).1 q / S q
    let η : Fin m → Euc[n] → ℝ :=
      fun α u ↦ χ₀ (eF α).1 u * (if u ∈ U₀ (eF α).1 then (S (φ₀ (eF α).1 u))⁻¹ else 0)
    refine ⟨m, fun α ↦ U₀ (eF α).1, fun α ↦ V₀ (eF α).1, fun α ↦ φ₀ (eF α).1,
      fun α ↦ ψ₀ (eF α).1, ρ, η, fun α ↦ hchart₀ (eF α).1,
      fun α q ↦ div_nonneg (hB_mem₀ (eF α).1 q).1 (hS_pos q).le,
      fun q ↦ by dsimp [ρ]; rw [← Finset.sum_div, div_self (hS_pos q).ne'],
      fun α ↦ ⟨(hB_cont₀ (eF α).1).div hS_cont fun q ↦ (hS_pos q).ne', ?_, ?_⟩,
      fun α ↦ ?_⟩
    · refine (closure_mono (fun q hq ↦ ?_)).trans (hB_ts₀ (eF α).1)
      exact fun h0 ↦ hq (by simp [ρ, h0])
    · intro U' V' φ' ψ' hc'
      exact (hB_c1₀ (eF α).1 U' V' φ' ψ' hc').div (hS_c1 U' V' φ' ψ' hc')
        fun u _ ↦ (hS_pos (φ' u)).ne'
    · let p := (eF α).1
      have hinv_cd : ContDiffOn ℝ 1
          (fun u ↦ if u ∈ U₀ p then (S (φ₀ p u))⁻¹ else 0) (U₀ p) := by
        refine ((hS_c1 (U₀ p) (V₀ p) (φ₀ p) (ψ₀ p) (hchart₀ p)).inv
          fun u _ ↦ (hS_pos (φ₀ p u)).ne').congr fun u hu ↦ by simp [hu]
      have hη_cd : ContDiff ℝ 1 (η α) := by
        have hsmul := hinv_cd.contDiff_smul_of_tsupport_subset (hchart₀ p).1
          ((hχ_cd₀ p).of_le (by simp)).contDiffOn (hχ_ts₀ p)
        simpa only [smul_eq_mul] using hsmul
      have hη_cpt : HasCompactSupport (η α) := (hχ_cpt₀ p).mul_right
      have hη_ts : tsupport (η α) ⊆ U₀ p :=
        (tsupport_mul_subset_left (f := χ₀ p)).trans (hχ_ts₀ p)
      refine ⟨hη_cd, hη_cpt, hη_ts, fun u hu ↦ ?_⟩
      dsimp only [η, ρ]
      simp only [hu, ↓reduceIte]
      rw [hB_φ₀ p u hu, div_eq_mul_inv]
  · have hemp : IsEmpty M := not_nonempty_iff.mp hne
    refine ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0,
      fun α ↦ α.elim0, fun α ↦ α.elim0, fun p ↦ hemp.elim p,
      fun α ↦ α.elim0, fun α ↦ α.elim0⟩

/-- On a compact Hausdorff `C^2` oriented immersion with induced area measure `μ`, every continuous
function `h : M → ℝ` is `μ`-integrable. -/
theorem integrable_of_isImmersionAreaMeasure {n : ℕ} {M : Type*} [TopologicalSpace M]
    [T2Space M] [CompactSpace M] [MeasurableSpace M] {ι N : M → Euc[n + 1]} {μ : Measure M}
    (himm : IsC2OrientedImmersion n ι N) (harea : IsImmersionAreaMeasure n ι N μ)
    {h : M → ℝ} (hh : Continuous h) :
    Integrable h μ := by
  have _ : BorelSpace M := harea.1
  rcases exists_immersion_partition_of_unity himm with
    ⟨m, U, V, φ, ψ, ρ, _, hchart, _, hsum1, hρ, _⟩
  have hpart : h = fun p ↦ ∑ α : Fin m, ρ α p * h p := by
    ext p; rw [← Finset.sum_mul, hsum1 p, one_mul]
  rw [hpart]
  refine integrable_finset_sum_fn Finset.univ fun α _ ↦ ?_
  have hts : tsupport (fun p ↦ ρ α p * h p) ⊆ V α :=
    tsupport_mul_subset_left.trans (hρ α).2.1
  rcases harea.2 (U α) (V α) (φ α) (ψ α) (hchart α) (fun p ↦ ρ α p * h p)
      ((hρ α).1.mul hh) (HasCompactSupport.of_compactSpace _) hts with ⟨hint_on, -⟩
  have hind : (V α).indicator (fun p ↦ ρ α p * h p) = fun p ↦ ρ α p * h p := by
    ext p
    by_cases hpV : p ∈ V α
    · simp [hpV]
    · rw [indicator_of_notMem hpV]
      by_contra hne0
      exact hpV (hts (subset_tsupport _ (Ne.symm hne0)))
  rw [← hind]
  exact (integrable_indicator_iff (hchart α).2.1.measurableSet).mpr hint_on

/-- Strict positivity of `IsImmersionAreaMeasure`: if `h : M → ℝ` is continuous and nonnegative on
compact Hausdorff `M` with `∫ p, h p ∂μ = 0`, then `h ≡ 0`. -/
theorem eq_zero_of_integral_eq_zero_of_nonneg_of_isImmersionAreaMeasure {n : ℕ}
    {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [MeasurableSpace M]
    {ι N : M → Euc[n + 1]} {μ : Measure M}
    (himm : IsC2OrientedImmersion n ι N) (harea : IsImmersionAreaMeasure n ι N μ)
    {h : M → ℝ} (hh : Continuous h) (hnn : ∀ p, 0 ≤ h p) (hint0 : ∫ p, h p ∂μ = 0) :
    ∀ p : M, h p = 0 := by
  classical
  have _ : BorelSpace M := harea.1
  intro p₀
  by_contra hne0
  have hp₀ : 0 < h p₀ := lt_of_le_of_ne (hnn p₀) (Ne.symm hne0)
  rcases exists_chart_cutoff_pushforward himm p₀ with
    ⟨U, V, φ, ψ, χ, B, hp₀V, hchart, hχ_cd, hχ_cpt, hχ_ts, hχ_mem, hχ_u₀,
      hB_mem, _, hB_cont, hB_ts, _, hB_φ⟩
  have hu₀ : ψ p₀ ∈ U := hchart.2.2.2.1 hp₀V
  have hts_Bh : tsupport (fun q ↦ B q * h q) ⊆ V := tsupport_mul_subset_left.trans hB_ts
  rcases harea.2 U V φ ψ hchart (fun q ↦ B q * h q) (hB_cont.mul hh)
      (HasCompactSupport.of_compactSpace _) hts_Bh with ⟨hint_on, heq_chart⟩
  have hBh_le : ∀ q, B q * h q ≤ h q := fun q ↦ by nlinarith [(hB_mem q).2, hnn q]
  have hind : V.indicator (fun q ↦ B q * h q) = fun q ↦ B q * h q := by
    ext q
    by_cases hqV : q ∈ V
    · simp [hqV]
    · rw [indicator_of_notMem hqV]
      by_contra hne0'
      exact hqV (hts_Bh (subset_tsupport _ (Ne.symm hne0')))
  have hint_Bh : Integrable (fun q ↦ B q * h q) μ := by
    rw [← hind]; exact (integrable_indicator_iff hchart.2.1.measurableSet).mpr hint_on
  have hle_zero : ∫ u in U, B (φ u) * h (φ u) * chartAreaDensity (ι ∘ φ) u ≤ 0 := by
    rw [← heq_chart, ← integral_indicator hchart.2.1.measurableSet, hind, ← hint0]
    exact integral_mono hint_Bh (integrable_of_isImmersionAreaMeasure himm harea hh) hBh_le
  let gU : Euc[n] → ℝ := fun u ↦ χ u * h (φ u) * chartAreaDensity (ι ∘ φ) u
  have hgU_eq : ∀ u ∈ U, B (φ u) * h (φ u) * chartAreaDensity (ι ∘ φ) u = gU u := fun u hu ↦ by
    dsimp [gU]; rw [hB_φ u hu]
  have hgU_cont : ContinuousOn gU U :=
    (hχ_cd.continuous.continuousOn.mul (hh.comp_continuousOn hchart.2.2.2.2.2.2.1)).mul
      (contDiffOn_chartAreaDensity hchart.1 hchart.2.2.2.2.2.2.2.2.1
        hchart.2.2.2.2.2.2.2.2.2.2.1).continuousOn
  have hgU_pos : 0 < gU (ψ p₀) := by
    dsimp [gU]
    rw [hχ_u₀, one_mul, hchart.2.2.2.2.2.1 hp₀V]
    exact mul_pos hp₀ (chartAreaDensity_pos (hchart.2.2.2.2.2.2.2.2.2.2.1 (ψ p₀) hu₀))
  have hev_pos : ∀ᶠ u in 𝓝 (ψ p₀), gU (ψ p₀) / 2 ≤ gU u ∧ u ∈ U :=
    Filter.inter_mem
      ((hgU_cont.continuousAt (hchart.1.mem_nhds hu₀)).eventually (lt_mem_nhds (half_lt_self
        hgU_pos)) |>.mono fun _ h ↦ h.le)
      (hchart.1.mem_nhds hu₀)
  rcases Metric.mem_nhds_iff.mp hev_pos with ⟨r, hr_pos, hr_prop⟩
  have hgU_int : IntegrableOn gU U volume := by
    have hgU_supp : HasCompactSupport (U.indicator gU) := by
      refine hχ_cpt.mono fun u hu_s ↦ ?_
      by_cases huU : u ∈ U
      · simp only [Function.mem_support, indicator_of_mem huU, gU] at hu_s
        exact fun h0 ↦ hu_s (by simp [h0])
      · simp [huU] at hu_s
    have hgU_ind_cont : Continuous (U.indicator gU) := by
      refine continuous_iff_continuousAt.mpr fun u ↦ ?_
      by_cases huU : u ∈ U
      · have hev : gU =ᶠ[𝓝 u] U.indicator gU := by
          filter_upwards [hchart.1.mem_nhds huU] with w hw; simp [hw]
        exact (hgU_cont.continuousAt (hchart.1.mem_nhds huU)).congr hev
      · have hut : u ∉ tsupport χ := fun h ↦ huU (hχ_ts h)
        have hev : (fun _ : Euc[n] ↦ (0 : ℝ)) =ᶠ[𝓝 u] U.indicator gU := by
          filter_upwards [isClosed_tsupport χ |>.isOpen_compl.mem_nhds hut] with w hw
          by_cases hwU : w ∈ U
          · simp [hwU, gU, image_eq_zero_of_notMem_tsupport hw]
          · simp [hwU]
        exact continuousAt_const.congr hev
    exact (integrable_indicator_iff hchart.1.measurableSet).mp
      (hgU_ind_cont.integrable_of_hasCompactSupport hgU_supp)
  have hgU_nn : ∀ u ∈ U, 0 ≤ gU u := fun u hu ↦
    mul_nonneg (mul_nonneg (hχ_mem u).1 (hnn (φ u))) (chartAreaDensity_nonneg _ u)
  have hball_sub : ball (ψ p₀) r ⊆ U := fun u hu ↦ (hr_prop hu).2
  have hpos_int : 0 < ∫ u in U, gU u := by
    calc (0 : ℝ) < (gU (ψ p₀) / 2) * (volume (ball (ψ p₀) r)).toReal :=
          mul_pos (half_pos hgU_pos)
            (ENNReal.toReal_pos (Metric.measure_ball_pos volume (ψ p₀) hr_pos).ne'
              measure_ball_lt_top.ne)
      _ = ∫ _ in ball (ψ p₀) r, (gU (ψ p₀) / 2) := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]; rfl
      _ ≤ ∫ u in ball (ψ p₀) r, gU u :=
          setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne)
            (hgU_int.mono_set hball_sub) measurableSet_ball fun u hu ↦ (hr_prop hu).1
      _ ≤ ∫ u in U, gU u := by
          rw [← integral_indicator measurableSet_ball, ← integral_indicator hchart.1.measurableSet]
          refine integral_mono ((hgU_int.mono_set hball_sub).integrable_indicator
              measurableSet_ball)
            (hgU_int.integrable_indicator hchart.1.measurableSet) fun u ↦ ?_
          by_cases hub : u ∈ ball (ψ p₀) r
          · simp [hub, hball_sub hub]
          · by_cases huU : u ∈ U
            · simp [hub, huU, hgU_nn u huU]
            · simp [hub, huU]
  rw [setIntegral_congr_fun hchart.1.measurableSet hgU_eq] at hle_zero
  linarith

end HypersurfaceRigidity
