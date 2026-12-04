module

public import PaperLib.Geometry.HypersurfaceRigidity.ImmersionMinkowski

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-!
# Weak Support-Function Laplacian and Total Umbilicity of Stable CMC Immersions

Derives the weak Laplacian identity for the support function `w(p) = ⟨ι p, N p⟩` of a
constant-mean-curvature `C^2` oriented immersion and proves Barbosa–do Carmo's total umbilicity
theorem (`umbilic_of_isVolumePreservingStableImmersion`):
1. Contracting the weak Ruh–Vilms Gauss-map formula across the ambient orthonormal basis yields the
   local and global weak support-function Laplacian identities (`chart_weak_support_laplacian_cmc`,
   `integral_weak_support_laplacian_cmc`):
   `∫ ⟨∇_M ξ, ∇_M ⟨ι, N⟩⟩ ∂μ = ∫ ξ (A2 ⟨ι, N⟩ - c) ∂μ` for every `IsImmersionC1` function `ξ`.
2. Testing `IsVolumePreservingStableImmersion` against the mean-zero variation
   `ζ(p) = n - c ⟨ι p, N p⟩` yields `0 ≤ ∫ (|∇_M ζ|^2 - A2 ζ^2) ∂μ = -n ∫ (n A2 - c^2) ∂μ`,
   forcing `n A2 - c^2 ≡ 0` and umbilic shape operator `S = (c / n) • id` in every chart.

## Main declarations

* `HypersurfaceRigidity.chart_weak_support_laplacian_cmc`,
  `HypersurfaceRigidity.integral_weak_support_laplacian_cmc`:
  local and global weak Laplacian formulas for the support function `⟨ι, N⟩` under `H ≡ c`.
* `HypersurfaceRigidity.umbilic_of_isVolumePreservingStableImmersion`:
  every compact Hausdorff volume-preserving stable `C^2` CMC immersion (`n ≥ 1`) is totally umbilic.
-/

public section

namespace HypersurfaceRigidity

open Filter MeasureTheory Metric Set
open scoped Topology

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "e[" i "]" => EuclideanSpace.single i (1 : ℝ)

private lemma continuousOn_finset_sum_supp {X F : Type*} [TopologicalSpace X] [AddCommMonoid F]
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

private lemma integrable_finset_sum_supp {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {ι : Type*} (s : Finset ι) {g : ι → X → ℝ} (hg : ∀ i ∈ s, Integrable (g i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, g i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_supp {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {ι : Type*} (s : Finset ι) {g : ι → X → ℝ} (hg : ∀ i ∈ s, Integrable (g i) μ) :
    ∫ x, (∑ i ∈ s, g i x) ∂μ = ∑ i ∈ s, ∫ x, g i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hg a (Finset.mem_insert_self a s))
      (integrable_finset_sum_supp s fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)]

/-- **Local Weak Support-Function Laplacian**: if `H ≡ c`, then for every `η ∈ C_c^1(U)`,
`∫_U ⟨∇_M η, ∇_M ⟨ι, N⟩⟩ √g = ∫_U η (A2 ⟨ι, N⟩ - c) √g`. -/
theorem chart_weak_support_laplacian_cmc {n : ℕ} {M : Type*} [TopologicalSpace M]
    {ι N : M → Euc[n + 1]} {H A2 : M → ℝ} {c : ℝ}
    (hcurv : HasImmersionCurvature n ι N H A2) (hconst : ∀ p, H p = c)
    {U : Set Euc[n]} {V : Set M} {φ : Euc[n] → M} {ψ : M → Euc[n]}
    (hchart : IsC2ImmersionChart n ι N U V φ ψ)
    {η : Euc[n] → ℝ} (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η) (hηU : tsupport η ⊆ U) :
    ∫ u in U, (inner ℝ (∑ j : Fin n, fderiv ℝ η u e[j] • chartDualFrame (ι ∘ φ) u j)
        (immersionGrad n ι N (fun p ↦ inner ℝ (ι p) (N p)) (φ u)) *
        chartAreaDensity (ι ∘ φ) u -
      η u * (A2 (φ u) * inner ℝ ((ι ∘ φ) u) ((N ∘ φ) u) - c) *
        chartAreaDensity (ι ∘ φ) u) = 0 := by
  classical
  let f := ι ∘ φ
  let ν := N ∘ φ
  let wM : M → ℝ := fun p ↦ inner ℝ (ι p) (N p)
  have hU : IsOpen U := hchart.1
  have hf : ContDiffOn ℝ 2 f U := hchart.2.2.2.2.2.2.2.2.1
  have hN_cd : ContDiffOn ℝ 1 ν U := hchart.2.2.2.2.2.2.2.2.2.1
  have hinj : ∀ u ∈ U, Function.Injective (fderiv ℝ f u) := hchart.2.2.2.2.2.2.2.2.2.2.1
  let ψ_a : Fin (n + 1) → Euc[n] → ℝ := fun a u ↦
    η u * (if u ∈ U then inner ℝ e[a] (f u) else 0)
  have hψa_cd : ∀ a : Fin (n + 1), ContDiff ℝ 1 (ψ_a a) := fun a ↦ by
    have hloc : ContDiffOn ℝ 1 (fun u ↦ if u ∈ U then inner ℝ e[a] (f u) else 0) U :=
      ((contDiffOn_const (c := e[a])).inner ℝ (hf.of_le one_le_two)).congr fun u hu ↦ by simp [hu]
    simpa only [ψ_a, smul_eq_mul] using hloc.contDiff_smul_of_tsupport_subset hU hη.contDiffOn hηU
  have hψa_cpt : ∀ a : Fin (n + 1), HasCompactSupport (ψ_a a) := fun _ ↦ hηc.mul_right
  have hψa_ts : ∀ a : Fin (n + 1), tsupport (ψ_a a) ⊆ U := fun _ ↦
    tsupport_mul_subset_left.trans hηU
  let L_a : Fin (n + 1) → Euc[n] → ℝ := fun a u ↦
    inner ℝ (∑ j : Fin n, fderiv ℝ (ψ_a a) u e[j] • chartDualFrame f u j)
      (∑ i : Fin n, inner ℝ e[a] (fderiv ℝ ν u e[i]) • chartDualFrame f u i) *
      chartAreaDensity f u -
    ψ_a a u * A2 (φ u) * inner ℝ e[a] (ν u) * chartAreaDensity f u
  have hLa_int : ∀ a : Fin (n + 1), IntegrableOn (L_a a) U volume := fun a ↦ by
    have hA2_cont : Continuous A2 := (continuous_of_hasImmersionCurvature hcurv).2
    refine integrableOn_of_vanish_outside_tsupport hU (hψa_cpt a) (hψa_ts a) ?_
      fun u _ hut ↦ by
        simp [L_a, image_eq_zero_of_notMem_tsupport hut, fderiv_of_notMem_tsupport ℝ hut]
    refine ((ContinuousOn.inner (𝕜 := ℝ) ?_ ?_).mul
      (contDiffOn_chartAreaDensity hU hf hinj).continuousOn).sub ?_
    · refine continuousOn_finset_sum_supp Finset.univ fun j _ ↦ ?_
      exact (((hψa_cd a).continuous_fderiv one_ne_zero).clm_apply
        continuous_const).continuousOn.smul
        (contDiffOn_chartDualFrame hU hf hinj j).continuousOn
    · refine continuousOn_finset_sum_supp Finset.univ fun i _ ↦ ?_
      exact ((continuousOn_const (c := e[a])).inner (𝕜 := ℝ)
        (((ContinuousLinearMap.apply ℝ Euc[n + 1] e[i]).continuous.comp_continuousOn
          (hN_cd.continuousOn_fderiv_of_isOpen hU le_rfl)))).smul
        (contDiffOn_chartDualFrame hU hf hinj i).continuousOn
    · exact (((hψa_cd a).continuous.continuousOn.mul
        (hA2_cont.comp_continuousOn hchart.2.2.2.2.2.2.1)).mul
        ((continuousOn_const (c := e[a])).inner (𝕜 := ℝ) hN_cd.continuousOn)).mul
        (contDiffOn_chartAreaDensity hU hf hinj).continuousOn
  have hLa_zero : ∀ a : Fin (n + 1), ∫ u in U, L_a a u = 0 := fun a ↦ by
    have hrv := chart_weak_ruh_vilms_cmc hcurv hconst hchart (hψa_cd a) (hψa_cpt a) (hψa_ts a) e[a]
    have h2 : IntegrableOn
        (fun u ↦ ψ_a a u * A2 (φ u) * inner ℝ e[a] (ν u) * chartAreaDensity f u) U volume := by
      have hA2_cont : Continuous A2 := (continuous_of_hasImmersionCurvature hcurv).2
      exact integrableOn_of_vanish_outside_tsupport hU (hψa_cpt a) (hψa_ts a)
        ((((hψa_cd a).continuous.continuousOn.mul
          (hA2_cont.comp_continuousOn hchart.2.2.2.2.2.2.1)).mul
          ((continuousOn_const (c := e[a])).inner (𝕜 := ℝ) hN_cd.continuousOn)).mul
          (contDiffOn_chartAreaDensity hU hf hinj).continuousOn)
        fun u _ hut ↦ by simp [image_eq_zero_of_notMem_tsupport hut]
    have h1 : IntegrableOn
        (fun u ↦ inner ℝ (∑ j : Fin n, fderiv ℝ (ψ_a a) u e[j] • chartDualFrame f u j)
          (∑ i : Fin n, inner ℝ e[a] (fderiv ℝ ν u e[i]) • chartDualFrame f u i) *
          chartAreaDensity f u) U volume :=
      ((hLa_int a).add h2).congr_fun (fun u _ ↦ by dsimp [L_a]; ring) hU.measurableSet
    dsimp [L_a]
    rw [integral_sub h1 h2, hrv, sub_self]
  have hsum_zero : ∫ u in U, ∑ a : Fin (n + 1), L_a a u = 0 := by
    rw [integral_finset_sum_supp Finset.univ fun a _ ↦ hLa_int a]
    exact Finset.sum_eq_zero fun a _ ↦ hLa_zero a
  suffices hpt : ∀ u ∈ U, (∑ a : Fin (n + 1), L_a a u) =
      inner ℝ (∑ j : Fin n, fderiv ℝ η u e[j] • chartDualFrame f u j)
        (immersionGrad n ι N wM (φ u)) * chartAreaDensity f u -
      η u * (A2 (φ u) * inner ℝ (f u) (ν u) - c) * chartAreaDensity f u by
    change ∫ u in U, (inner ℝ (∑ j : Fin n, fderiv ℝ η u e[j] • chartDualFrame f u j)
        (immersionGrad n ι N wM (φ u)) * chartAreaDensity f u -
      η u * (A2 (φ u) * inner ℝ (f u) (ν u) - c) * chartAreaDensity f u) = 0
    rw [← setIntegral_congr_fun hU.measurableSet hpt, hsum_zero]
  intro u hu
  have hinner_sum_basis : ∀ x y : Euc[n + 1],
      (∑ a : Fin (n + 1), inner ℝ e[a] x * inner ℝ e[a] y) = inner ℝ x y := fun x y ↦ by
    have hx := euc_eq_sum_single x
    conv_rhs => rw [hx, sum_inner]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [real_inner_smul_left]
    congr 1
    rw [PiLp.inner_apply]
    simp
  have hψa_deriv : ∀ (a : Fin (n + 1)) (j : Fin n),
      fderiv ℝ (ψ_a a) u e[j] =
        fderiv ℝ η u e[j] * inner ℝ e[a] (f u) + η u * inner ℝ e[a] (fderiv ℝ f u e[j]) := by
    intro a j
    let γ : ℝ → Euc[n] := fun t ↦ u + t • e[j]
    have hγ0 : HasDerivAt γ e[j] 0 :=
      (((hasDerivAt_id (0 : ℝ)).smul_const e[j]).const_add u).congr_deriv (one_smul _ _)
    have hγ_u : γ 0 = u := by simp [γ]
    have hc1 : HasDerivAt (η ∘ γ) (fderiv ℝ η u e[j]) 0 :=
      ((hγ_u.symm ▸ (hη.differentiable one_ne_zero u).hasFDerivAt).comp_hasDerivAt
        0 hγ0).congr_deriv (by rw [hγ_u])
    have hc2 : HasDerivAt (f ∘ γ) (fderiv ℝ f u e[j]) 0 :=
      ((hγ_u.symm ▸ (hf.contDiffAt (hU.mem_nhds hu)).differentiableAt (by norm_num)
        |>.hasFDerivAt).comp_hasDerivAt 0 hγ0).congr_deriv (by rw [hγ_u])
    have hcψ : HasDerivAt ((ψ_a a) ∘ γ) (fderiv ℝ (ψ_a a) u e[j]) 0 :=
      ((hγ_u.symm ▸ ((hψa_cd a).differentiable one_ne_zero u).hasFDerivAt).comp_hasDerivAt
        0 hγ0).congr_deriv (by rw [hγ_u])
    have hprod := hc1.fun_mul ((hasDerivAt_const (0 : ℝ) e[a]).inner ℝ hc2)
    have hev_γ : (ψ_a a) ∘ γ =ᶠ[𝓝 0]
        fun t ↦ (η ∘ γ) t * inner ℝ e[a] ((f ∘ γ) t) := by
      filter_upwards [hγ0.continuousAt.preimage_mem_nhds (hγ_u.symm ▸ hU.mem_nhds hu)] with t ht
      have htU : γ t ∈ U := ht
      simp [ψ_a, Function.comp_apply, htU]
    have huniq := hcψ.unique (hprod.congr_of_eventuallyEq hev_γ)
    dsimp only [Function.comp_apply] at huniq
    rw [hγ_u, inner_zero_left] at huniq
    linarith
  have hw_deriv : ∀ i : Fin n,
      fderiv ℝ (wM ∘ φ) u e[i] = inner ℝ (f u) (fderiv ℝ ν u e[i]) := fun i ↦ by
    let γ : ℝ → Euc[n] := fun t ↦ u + t • e[i]
    have hγ0 : HasDerivAt γ e[i] 0 :=
      (((hasDerivAt_id (0 : ℝ)).smul_const e[i]).const_add u).congr_deriv (one_smul _ _)
    have hγ_u : γ 0 = u := by simp [γ]
    have hc1 : HasDerivAt (f ∘ γ) (fderiv ℝ f u e[i]) 0 :=
      ((hγ_u.symm ▸ (hf.contDiffAt (hU.mem_nhds hu)).differentiableAt (by norm_num)
        |>.hasFDerivAt).comp_hasDerivAt 0 hγ0).congr_deriv (by rw [hγ_u])
    have hc2 : HasDerivAt (ν ∘ γ) (fderiv ℝ ν u e[i]) 0 :=
      ((hγ_u.symm ▸ (hN_cd.contDiffAt (hU.mem_nhds hu)).differentiableAt one_ne_zero
        |>.hasFDerivAt).comp_hasDerivAt 0 hγ0).congr_deriv (by rw [hγ_u])
    have hw_cd : ContDiffOn ℝ 1 (wM ∘ φ) U :=
      (isImmersionC1_iff n ι N wM).mp (isImmersionC1_inner_pos_normal n ι N) U V φ ψ hchart
    have hcw : HasDerivAt ((wM ∘ φ) ∘ γ) (fderiv ℝ (wM ∘ φ) u e[i]) 0 :=
      ((hγ_u.symm ▸ (hw_cd.contDiffAt (hU.mem_nhds hu)).differentiableAt one_ne_zero
        |>.hasFDerivAt).comp_hasDerivAt 0 hγ0).congr_deriv (by rw [hγ_u])
    have huniq := hcw.unique (hc1.inner ℝ hc2)
    dsimp only [Function.comp_apply] at huniq
    rw [hγ_u] at huniq
    change fderiv ℝ (wM ∘ φ) u e[i] =
      inner ℝ (f u) (fderiv ℝ ν u e[i]) + inner ℝ (fderiv ℝ f u e[i]) (ν u) at huniq
    have horth : inner ℝ (fderiv ℝ f u e[i]) (ν u) = 0 := by
      rw [real_inner_comm]; exact hchart.2.2.2.2.2.2.2.2.2.2.2 u hu e[i]
    linarith
  have hψa_u : ∀ a : Fin (n + 1), ψ_a a u = η u * inner ℝ e[a] (f u) := fun a ↦ by simp [ψ_a, hu]
  have hLa_rew : ∑ a : Fin (n + 1), L_a a u =
      (∑ a : Fin (n + 1),
        inner ℝ (∑ j : Fin n,
            (fderiv ℝ η u e[j] * inner ℝ e[a] (f u) + η u * inner ℝ e[a] (fderiv ℝ f u e[j])) •
              chartDualFrame f u j)
          (∑ i : Fin n, inner ℝ e[a] (fderiv ℝ ν u e[i]) • chartDualFrame f u i) *
          chartAreaDensity f u) -
      (∑ a : Fin (n + 1),
        (η u * inner ℝ e[a] (f u)) * A2 (φ u) * inner ℝ e[a] (ν u) * chartAreaDensity f u) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    dsimp only [L_a]
    rw [hψa_u a]
    congr 1; congr 1; congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hψa_deriv a j]
  rw [hLa_rew]
  have hrhs_part : ∑ a : Fin (n + 1),
      (η u * inner ℝ e[a] (f u)) * A2 (φ u) * inner ℝ e[a] (ν u) * chartAreaDensity f u =
      η u * A2 (φ u) * inner ℝ (f u) (ν u) * chartAreaDensity f u := by
    rw [← hinner_sum_basis (f u) (ν u), Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  have hlhs_part : ∑ a : Fin (n + 1),
      inner ℝ (∑ j : Fin n,
          (fderiv ℝ η u e[j] * inner ℝ e[a] (f u) + η u * inner ℝ e[a] (fderiv ℝ f u e[j])) •
            chartDualFrame f u j)
        (∑ i : Fin n, inner ℝ e[a] (fderiv ℝ ν u e[i]) • chartDualFrame f u i) *
        chartAreaDensity f u =
      inner ℝ (∑ j : Fin n, fderiv ℝ η u e[j] • chartDualFrame f u j)
        (immersionGrad n ι N wM (φ u)) * chartAreaDensity f u +
      η u * c * chartAreaDensity f u := by
    rw [immersionGrad_eq_on_chart hcurv.1 (isImmersionC1_inner_pos_normal n ι N) hchart hu,
      ← Finset.sum_mul, ← add_mul]
    congr 1
    have hsplit_a : ∀ a : Fin (n + 1),
        inner ℝ (∑ j : Fin n,
            (fderiv ℝ η u e[j] * inner ℝ e[a] (f u) + η u * inner ℝ e[a] (fderiv ℝ f u e[j])) •
              chartDualFrame f u j)
          (∑ i : Fin n, inner ℝ e[a] (fderiv ℝ ν u e[i]) • chartDualFrame f u i) =
        (∑ j : Fin n, ∑ i : Fin n,
          (fderiv ℝ η u e[j] * inner ℝ e[a] (f u)) *
            (inner ℝ e[a] (fderiv ℝ ν u e[i]) *
              inner ℝ (chartDualFrame f u j) (chartDualFrame f u i))) +
        (∑ j : Fin n, ∑ i : Fin n,
          (η u * inner ℝ e[a] (fderiv ℝ f u e[j])) *
            (inner ℝ e[a] (fderiv ℝ ν u e[i]) * (chartGramMatrix f u)⁻¹ j i)) := fun a ↦ by
      simp_rw [add_smul, Finset.sum_add_distrib, inner_add_left]
      congr 1
      · rw [sum_inner]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [inner_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [real_inner_smul_left, real_inner_smul_right]
      · rw [sum_inner]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [inner_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [real_inner_smul_left, real_inner_smul_right,
            inner_chartDualFrame_chartDualFrame (hinj u hu) j i]
    have hsum_split : ∑ a : Fin (n + 1),
        inner ℝ (∑ j : Fin n,
            (fderiv ℝ η u e[j] * inner ℝ e[a] (f u) + η u * inner ℝ e[a] (fderiv ℝ f u e[j])) •
              chartDualFrame f u j)
          (∑ i : Fin n, inner ℝ e[a] (fderiv ℝ ν u e[i]) • chartDualFrame f u i) =
        (∑ a : Fin (n + 1), ∑ j : Fin n, ∑ i : Fin n,
          (fderiv ℝ η u e[j] * inner ℝ e[a] (f u)) *
            (inner ℝ e[a] (fderiv ℝ ν u e[i]) *
              inner ℝ (chartDualFrame f u j) (chartDualFrame f u i))) +
        (∑ a : Fin (n + 1), ∑ j : Fin n, ∑ i : Fin n,
          (η u * inner ℝ e[a] (fderiv ℝ f u e[j])) *
            (inner ℝ e[a] (fderiv ℝ ν u e[i]) * (chartGramMatrix f u)⁻¹ j i)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ ↦ hsplit_a a
    rw [hsum_split]
    congr 1
    · rw [sum_inner, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [inner_sum, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [real_inner_smul_left, real_inner_smul_right, hw_deriv i,
        ← hinner_sum_basis (f u) (fderiv ℝ ν u e[i])]
      change _ = fderiv ℝ η u e[j] *
        ((∑ a : Fin (n + 1), inner ℝ e[a] (f u) * inner ℝ e[a] (fderiv ℝ ν u e[i])) *
          inner ℝ (chartDualFrame f u j) (chartDualFrame f u i))
      rw [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ ↦ by ring
    · have hH_tr := (dual_frame_traces_of_hasImmersionCurvature hcurv hchart hu).1
      rw [hconst (φ u)] at hH_tr
      rw [Finset.sum_comm]
      have hstep : ∑ j : Fin n, ∑ a : Fin (n + 1), ∑ i : Fin n,
          (η u * inner ℝ e[a] (fderiv ℝ f u e[j])) *
            (inner ℝ e[a] (fderiv ℝ ν u e[i]) * (chartGramMatrix f u)⁻¹ j i) =
          η u * ∑ j : Fin n, inner ℝ (chartDualFrame (ι ∘ φ) u j) (fderiv ℝ (N ∘ φ) u e[j]) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        change _ = η u * inner ℝ (chartDualFrame f u j) (fderiv ℝ ν u e[j])
        rw [Finset.sum_comm, chartDualFrame_def f u j, sum_inner, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [real_inner_smul_left, ← inner_fderiv_normal_comm hchart hu j i]
        change _ = η u * ((chartGramMatrix f u)⁻¹ j i *
          inner ℝ (fderiv ℝ f u e[j]) (fderiv ℝ ν u e[i]))
        rw [← hinner_sum_basis (fderiv ℝ f u e[j]) (fderiv ℝ ν u e[i]),
          Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ ↦ by ring
      rw [hstep, ← hH_tr]
  rw [hlhs_part, hrhs_part]
  ring

/-- **Global Weak Support-Function Laplacian**: on any compact Hausdorff `C^2` CMC immersion
(`H ≡ c`) with induced area measure `μ`, every `IsImmersionC1` function `ξ` satisfies
`∫ ⟨∇_M ξ, ∇_M ⟨ι, N⟩⟩ ∂μ = ∫ ξ (A2 ⟨ι, N⟩ - c) ∂μ`. -/
theorem integral_weak_support_laplacian_cmc {n : ℕ} {M : Type*} [TopologicalSpace M]
    [T2Space M] [CompactSpace M] [MeasurableSpace M] {ι N : M → Euc[n + 1]}
    {H A2 : M → ℝ} {μ : Measure M} {c : ℝ}
    (hcurv : HasImmersionCurvature n ι N H A2) (harea : IsImmersionAreaMeasure n ι N μ)
    (hconst : ∀ p, H p = c) {ξ : M → ℝ} (hξ : IsImmersionC1 n ι N ξ) :
    ∫ p, inner ℝ (immersionGrad n ι N ξ p)
        (immersionGrad n ι N (fun q ↦ inner ℝ (ι q) (N q)) p) ∂μ =
      ∫ p, ξ p * (A2 p * inner ℝ (ι p) (N p) - c) ∂μ := by
  classical
  have _ : BorelSpace M := harea.1
  have himm : IsC2OrientedImmersion n ι N := hcurv.1
  let wM : M → ℝ := fun q ↦ inner ℝ (ι q) (N q)
  have hw_c1 : IsImmersionC1 n ι N wM := isImmersionC1_inner_pos_normal n ι N
  have hA2_cont : Continuous A2 := (continuous_of_hasImmersionCurvature hcurv).2
  have hξ_cont : Continuous ξ := hξ.continuous himm
  rcases exists_immersion_partition_of_unity himm with
    ⟨m, U, V, φ, ψ, ρ, η, hchart, -, hsum1, hρ, hη⟩
  let ξ_α : Fin m → M → ℝ := fun α p ↦ ρ α p * ξ p
  have hξα_c1 : ∀ α : Fin m, IsImmersionC1 n ι N (ξ_α α) := fun α ↦ (hρ α).2.2.mul hξ
  let D_α : Fin m → M → ℝ := fun α p ↦
    inner ℝ (immersionGrad n ι N (ξ_α α) p) (immersionGrad n ι N wM p) -
      ξ_α α p * (A2 p * wM p - c)
  have hD_cont : ∀ α : Fin m, Continuous (D_α α) := fun α ↦
    ((continuous_and_hasImmersionGradSq_immersionGrad himm (hξα_c1 α)).1.inner
      (continuous_and_hasImmersionGradSq_immersionGrad himm hw_c1).1).sub
      (((hρ α).1.mul hξ_cont).mul ((hA2_cont.mul (himm.1.inner himm.2.1)).sub continuous_const))
  have hD_int0 : ∀ α : Fin m, ∫ p, D_α α p ∂μ = 0 := fun α ↦ by
    have hts_ξα : tsupport (ξ_α α) ⊆ V α := tsupport_mul_subset_left.trans (hρ α).2.1
    have hts : tsupport (D_α α) ⊆ V α := by
      refine (tsupport_sub _ _).trans (union_subset ?_ ?_)
      · refine (closure_mono fun p hp ↦ ?_).trans
          ((tsupport_immersionGrad_subset himm (hξα_c1 α)).trans hts_ξα)
        exact fun h0 ↦ hp (by dsimp only; rw [h0, inner_zero_left])
      · exact tsupport_mul_subset_left.trans hts_ξα
    rcases harea.2 (U α) (V α) (φ α) (ψ α) (hchart α) (D_α α) (hD_cont α)
        (HasCompactSupport.of_compactSpace _) hts with ⟨-, heq⟩
    have hind : (V α).indicator (D_α α) = D_α α := by
      ext p
      by_cases hpV : p ∈ V α
      · simp [hpV]
      · rw [indicator_of_notMem hpV]
        by_contra hne0
        exact hpV (hts (subset_tsupport _ (Ne.symm hne0)))
    rw [← hind, integral_indicator (hchart α).2.1.measurableSet, heq]
    let η_ξ : Euc[n] → ℝ := fun u ↦ η α u * (if u ∈ U α then ξ (φ α u) else 0)
    have hηξ_cd : ContDiff ℝ 1 η_ξ := by
      have hloc : ContDiffOn ℝ 1 (fun u ↦ if u ∈ U α then ξ (φ α u) else 0) (U α) :=
        ((isImmersionC1_iff n ι N ξ).mp hξ (U α) (V α) (φ α) (ψ α) (hchart α)).congr
          fun u hu ↦ by simp [hu]
      simpa only [η_ξ, smul_eq_mul] using
        hloc.contDiff_smul_of_tsupport_subset (hchart α).1 (hη α).1.contDiffOn (hη α).2.2.1
    have hηξ_cpt : HasCompactSupport η_ξ := (hη α).2.1.mul_right
    have hηξ_ts : tsupport η_ξ ⊆ U α := tsupport_mul_subset_left.trans (hη α).2.2.1
    have hcongr : ∀ u ∈ U α, D_α α (φ α u) * chartAreaDensity (ι ∘ φ α) u =
        inner ℝ (∑ j : Fin n, fderiv ℝ η_ξ u e[j] • chartDualFrame (ι ∘ φ α) u j)
          (immersionGrad n ι N wM (φ α u)) * chartAreaDensity (ι ∘ φ α) u -
        η_ξ u * (A2 (φ α u) * inner ℝ ((ι ∘ φ α) u) ((N ∘ φ α) u) - c) *
          chartAreaDensity (ι ∘ φ α) u := fun u hu ↦ by
      have hηξ_ev : η_ξ =ᶠ[𝓝 u] (ξ_α α) ∘ (φ α) := by
        filter_upwards [(hchart α).1.mem_nhds hu] with z hz
        have hzU : z ∈ U α := hz
        simp [η_ξ, ξ_α, hzU, (hη α).2.2.2 z hzU]
      dsimp only [D_α, wM, Function.comp_apply]
      rw [immersionGrad_eq_on_chart himm (hξα_c1 α) (hchart α) hu, hηξ_ev.fderiv_eq,
        show η_ξ u = ξ_α α (φ α u) by simp [η_ξ, ξ_α, hu, (hη α).2.2.2 u hu], sub_mul]
    rw [setIntegral_congr_fun (hchart α).1.measurableSet hcongr]
    exact chart_weak_support_laplacian_cmc hcurv hconst (hchart α) hηξ_cd hηξ_cpt hηξ_ts
  have hint_lhs : Integrable
      (fun p ↦ inner ℝ (immersionGrad n ι N ξ p) (immersionGrad n ι N wM p)) μ :=
    integrable_of_isImmersionAreaMeasure himm harea
      ((continuous_and_hasImmersionGradSq_immersionGrad himm hξ).1.inner
        (continuous_and_hasImmersionGradSq_immersionGrad himm hw_c1).1)
  have hint_rhs : Integrable (fun p ↦ ξ p * (A2 p * wM p - c)) μ :=
    integrable_of_isImmersionAreaMeasure himm harea
      (hξ_cont.mul ((hA2_cont.mul (himm.1.inner himm.2.1)).sub continuous_const))
  suffices hdiff0 : ∫ p, (inner ℝ (immersionGrad n ι N ξ p) (immersionGrad n ι N wM p) -
      ξ p * (A2 p * wM p - c)) ∂μ = 0 by
    rw [integral_sub hint_lhs hint_rhs] at hdiff0
    linarith
  have hsum_D : (fun p ↦ inner ℝ (immersionGrad n ι N ξ p) (immersionGrad n ι N wM p) -
      ξ p * (A2 p * wM p - c)) = fun p ↦ ∑ α : Fin m, D_α α p := by
    ext p
    dsimp [D_α]
    have hsum_ξ : (fun q ↦ ∑ α : Fin m, ξ_α α q) = ξ := by
      ext q; dsimp [ξ_α]; rw [← Finset.sum_mul, hsum1 q, one_mul]
    rw [Finset.sum_sub_distrib, ← sum_inner,
      ← immersionGrad_finset_sum himm Finset.univ (fun α _ ↦ hξα_c1 α) p,
      hsum_ξ, ← Finset.sum_mul, show ∑ α : Fin m, ξ_α α p = ξ p from congrFun hsum_ξ p]
  rw [hsum_D, integral_finset_sum_supp Finset.univ
    (fun α _ ↦ integrable_of_isImmersionAreaMeasure himm harea (hD_cont α))]
  exact Finset.sum_eq_zero fun α _ ↦ hD_int0 α

/-- **Barbosa–do Carmo Total Umbilicity Theorem**: every compact Hausdorff volume-preserving stable
`C^2` oriented immersion `ι : M → ℝ^{n+1}` (`n ≥ 1`) with constant mean curvature `H ≡ c` has
vanishing umbilic deficit `n A2 - c^2 ≡ 0` and umbilic shape operator `S = (c / n) • id` in every
chart. -/
theorem umbilic_of_isVolumePreservingStableImmersion {n : ℕ} (hn : 1 ≤ n)
    {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [MeasurableSpace M]
    {ι N : M → Euc[n + 1]} {H A2 : M → ℝ} {μ : Measure M} {c : ℝ}
    (hstab : IsVolumePreservingStableImmersion n ι N H A2 μ) (hconst : ∀ p, H p = c) :
    (∀ p : M, (n : ℝ) * A2 p - c ^ 2 = 0) ∧
      ∀ U V φ ψ, IsC2ImmersionChart n ι N U V φ ψ → ∀ u ∈ U,
        ∀ S : Euc[n] →L[ℝ] Euc[n],
        (∀ v, fderiv ℝ (N ∘ φ) u v = fderiv ℝ (ι ∘ φ) u (S v)) →
        S = (c / (n : ℝ)) • ContinuousLinearMap.id ℝ Euc[n] := by
  rcases hstab with ⟨hcurv, harea, hstab_ineq⟩
  have himm : IsC2OrientedImmersion n ι N := hcurv.1
  have hA2_cont : Continuous A2 := (continuous_of_hasImmersionCurvature hcurv).2
  let wM : M → ℝ := fun p ↦ inner ℝ (ι p) (N p)
  have hw_c1 : IsImmersionC1 n ι N wM := isImmersionC1_inner_pos_normal n ι N
  let ζ : M → ℝ := fun p ↦ (n : ℝ) + (-c) * wM p
  have hζ_c1 : IsImmersionC1 n ι N ζ := (isImmersionC1_const n ι N n).add (hw_c1.const_mul (-c))
  have hζ_cont : Continuous ζ := hζ_c1.continuous himm
  let g2 : M → ℝ := fun p ↦ ‖immersionGrad n ι N ζ p‖ ^ 2
  rcases continuous_and_hasImmersionGradSq_immersionGrad himm hζ_c1 with ⟨hg2_vec_cont, hg2_sq⟩
  have hg2_cont : Continuous g2 := hg2_vec_cont.norm.pow 2
  have hmink1 : ∫ p, ζ p ∂μ = 0 := by
    have h0 := integral_first_minkowski_immersion hcurv harea
    have heq : (fun p ↦ (n : ℝ) - H p * wM p) = ζ := by
      ext p; dsimp [ζ]; rw [hconst p]; ring
    rwa [heq] at h0
  have hstab_ζ : 0 ≤ ∫ p, (g2 p - A2 p * (ζ p) ^ 2) ∂μ :=
    hstab_ineq ζ g2 hg2_sq
      (integrable_of_isImmersionAreaMeasure himm harea hζ_cont)
      (integrable_of_isImmersionAreaMeasure himm harea hg2_cont)
      (integrable_of_isImmersionAreaMeasure himm harea (hA2_cont.mul (hζ_cont.pow 2)))
      hmink1
  have hgrad_ζ : ∀ p : M, immersionGrad n ι N ζ p = (-c) • immersionGrad n ι N wM p := fun p ↦ by
    dsimp [ζ]
    rw [immersionGrad_add himm (isImmersionC1_const n ι N n) (hw_c1.const_mul (-c)) p,
      immersionGrad_const himm n p, zero_add, immersionGrad_const_mul himm hw_c1 (-c) p]
  have hg2_eq : ∀ p : M,
      g2 p = (-c) * inner ℝ (immersionGrad n ι N ζ p) (immersionGrad n ι N wM p) := fun p ↦ by
    dsimp [g2]
    rw [← real_inner_self_eq_norm_sq, hgrad_ζ p, real_inner_smul_right, real_inner_smul_left]
  have hint_g2 : ∫ p, g2 p ∂μ = ∫ p, (-c * ζ p * (A2 p * wM p - c)) ∂μ := by
    simp_rw [hg2_eq]
    rw [integral_const_mul, integral_weak_support_laplacian_cmc hcurv harea hconst hζ_c1,
      ← integral_const_mul]
    have hfn : (fun p ↦ (-c) * (ζ p * (A2 p * wM p - c))) =
        fun p ↦ -c * ζ p * (A2 p * wM p - c) := by
      ext p; ring
    rw [hfn]
  have hlap1 : ∫ p, (A2 p * wM p - c) ∂μ = 0 := by
    have h1 := integral_weak_support_laplacian_cmc hcurv harea hconst
      (isImmersionC1_const n ι N (1 : ℝ))
    simp_rw [immersionGrad_const himm 1, inner_zero_left, integral_zero, one_mul] at h1
    exact h1.symm
  have hint_q : ∫ p, (g2 p - A2 p * (ζ p) ^ 2) ∂μ =
      -(n : ℝ) * ∫ p, ((n : ℝ) * A2 p - c ^ 2) ∂μ := by
    have hi1 : Integrable g2 μ := integrable_of_isImmersionAreaMeasure himm harea hg2_cont
    have hi2 : Integrable (fun p ↦ A2 p * (ζ p) ^ 2) μ :=
      integrable_of_isImmersionAreaMeasure himm harea (hA2_cont.mul (hζ_cont.pow 2))
    have hi3 : Integrable (fun p ↦ -c * ζ p * (A2 p * wM p - c)) μ :=
      integrable_of_isImmersionAreaMeasure himm harea
        ((continuous_const.mul hζ_cont).mul
          ((hA2_cont.mul (himm.1.inner himm.2.1)).sub continuous_const))
    let f1 : M → ℝ := fun p ↦ -(n : ℝ) * ((n : ℝ) * A2 p - c ^ 2)
    let f2 : M → ℝ := fun p ↦ (n : ℝ) * c * (A2 p * wM p - c)
    let f3 : M → ℝ := fun p ↦ c ^ 2 * ζ p
    let f12 : M → ℝ := fun p ↦ f1 p + f2 p
    have hi_f1 : Integrable f1 μ := (integrable_of_isImmersionAreaMeasure himm harea
      ((continuous_const.mul hA2_cont).sub continuous_const)).const_mul _
    have hi_f2 : Integrable f2 μ := (integrable_of_isImmersionAreaMeasure himm harea
      ((hA2_cont.mul (himm.1.inner himm.2.1)).sub continuous_const)).const_mul _
    have hi_f3 : Integrable f3 μ :=
      (integrable_of_isImmersionAreaMeasure himm harea hζ_cont).const_mul _
    have hi_12 : Integrable f12 μ := hi_f1.add hi_f2
    rw [integral_sub hi1 hi2, hint_g2, ← integral_sub hi3 hi2]
    have hpoly : (fun p ↦ -c * ζ p * (A2 p * wM p - c) - A2 p * (ζ p) ^ 2) =
        fun p ↦ f12 p + f3 p := by
      ext p; dsimp [f12, f1, f2, f3, ζ]; ring
    rw [hpoly, integral_add hi_12 hi_f3]
    dsimp [f12]
    rw [integral_add hi_f1 hi_f2]
    dsimp [f1, f2, f3]
    rw [integral_const_mul, integral_const_mul, integral_const_mul, hlap1, hmink1]
    ring
  rw [hint_q] at hstab_ζ
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hdef_nn : ∀ p : M, 0 ≤ (n : ℝ) * A2 p - c ^ 2 := fun p ↦ by
    have h := immersion_umbilic_deficit_nonneg hn hcurv p
    rwa [hconst p] at h
  have hint_nn : 0 ≤ ∫ p, ((n : ℝ) * A2 p - c ^ 2) ∂μ := integral_nonneg hdef_nn
  have hint_le : ∫ p, ((n : ℝ) * A2 p - c ^ 2) ∂μ ≤ 0 := by nlinarith
  have hint_eq0 : ∫ p, ((n : ℝ) * A2 p - c ^ 2) ∂μ = 0 := le_antisymm hint_le hint_nn
  have hzero_all : ∀ p : M, (n : ℝ) * A2 p - c ^ 2 = 0 :=
    eq_zero_of_integral_eq_zero_of_nonneg_of_isImmersionAreaMeasure himm harea
      ((continuous_const.mul hA2_cont).sub continuous_const) hdef_nn hint_eq0
  refine ⟨hzero_all, fun U V φ ψ hchart u hu S hS ↦ ?_⟩
  have h0u : (n : ℝ) * A2 (φ u) - H (φ u) ^ 2 = 0 := by rw [hconst (φ u)]; exact hzero_all (φ u)
  have hS_eq := eq_smul_id_of_umbilic_deficit_eq_zero hn hcurv hchart hu hS h0u
  rwa [hconst (φ u)] at hS_eq

end HypersurfaceRigidity
