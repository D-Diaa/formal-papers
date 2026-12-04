/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.FilippovSignum

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Multi-Region Filippov Convexification, Step-Function KKT Duality, and AC Time-Rescaling

Reusable multi-region Filippov, step-function KKT, and AC time-rescaling theory extending
`PaperLib.Analysis.ODE.Filippov` and `PaperLib.Analysis.ODE.FilippovSignum`:

1. **Multi-region Filippov convexification set** (`ODE.regionFilippovSet`): convex hull of active
   fields `f i x` on region closures, interior singleton reduction, nonemptiness, convexity,
   compactness/closedness, closed graph, local boundedness, and Marchaud regularity.
2. **Step-function KKT conditions and parametric LP equivalence** (`ODE.IsStepFunctionKKT`,
   `ODE.IsVecStepFunctionKKT`): scalar and vectorized complementarity on `[0, 1]`, shifted signum
   duality, and global box-constrained linear minimization (`IsMinOn`).
3. **Monotone AC time-rescaling and change-of-variables calculus**: Banach-valued monotone and
   AC change of variables, continuous right-inverse extraction, and inverse-time chain rule.

## Main declarations

* Multi-region convexification: `ODE.regionFilippovSet`, `ODE.regionFilippovSet_def`,
  `ODE.mem_regionFilippovSet_iff`, `ODE.mem_regionFilippovSet_of_mem_closure`,
  `ODE.regionFilippovSet_eq_singleton_of_mem`,
  `ODE.nonempty_regionFilippovSet_of_mem_iUnion_closure`,
  `ODE.nonempty_regionFilippovSet_of_closure_iUnion_eq_univ`, `ODE.convex_regionFilippovSet`,
  `ODE.isCompact_regionFilippovSet`, `ODE.isClosed_regionFilippovSet`,
  `ODE.hasClosedGraphSetValued_regionFilippovSet`,
  `ODE.isLocallyBoundedSetValued_regionFilippovSet`,
  `ODE.isMarchaudMap_regionFilippovSet`.
* Step-function KKT duality: `ODE.IsStepFunctionKKT`, `ODE.isStepFunctionKKT_def`,
  `ODE.isStepFunctionKKT_iff`, `ODE.exists_isStepFunctionKKT_iff_mem_stepSetValuedSgn`,
  `ODE.exists_isStepFunctionKKT_iff_isMinOn`, `ODE.exists_isStepFunctionKKT_iff_isMinOn_of_mem`,
  `ODE.IsVecStepFunctionKKT`, `ODE.isVecStepFunctionKKT_def`, `ODE.isVecStepFunctionKKT_iff`,
  `ODE.exists_isVecStepFunctionKKT_iff_mem_stepSetValuedSgn`,
  `ODE.exists_isVecStepFunctionKKT_iff_mem_euclideanSetValuedSgn`,
  `ODE.exists_isVecStepFunctionKKT_iff_isMinOn`,
  `ODE.exists_isVecStepFunctionKKT_iff_isMinOn_of_mem`.
* AC time-rescaling: `ODE.intervalIntegral_comp_deriv_eq_of_nonneg`,
  `ODE.intervalIntegral_comp_deriv_eq_of_continuousOn_of_ac`,
  `ODE.intervalIntegral_comp_mul_deriv_eq_of_continuousOn_of_ac`,
  `ODE.exists_continuousOn_rightInverse_of_strictMonoOn`, `ODE.hasDerivAt_comp_rightInverse`.
-/

public section

open Filter Function MeasureTheory Set
open scoped NNReal Topology

namespace ODE

/-! ### 1. Multi-Region Filippov Convexification Set -/

section MultiRegionBasic

variable {E ι : Type*} [Fintype ι] [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- The multi-region Filippov convexification set at `x : E` for indexed regions `R : ι → Set E`
and vector fields `f : ι → E → E`: the convex combinations `∑ i, θ i • f i x` supported on indices
`i` satisfying `x ∈ closure (R i)`. -/
@[expose]
def regionFilippovSet (R : ι → Set E) (f : ι → E → E) (x : E) : Set E :=
  { v | ∃ θ : ι → ℝ, (∀ i, 0 ≤ θ i) ∧ ∑ i, θ i = 1 ∧
    (∀ i, x ∉ closure (R i) → θ i = 0) ∧ v = ∑ i, θ i • f i x }

/-- Definitional unfolding of `ODE.regionFilippovSet`. -/
theorem regionFilippovSet_def (R : ι → Set E) (f : ι → E → E) (x : E) :
    regionFilippovSet R f x = { v | ∃ θ : ι → ℝ, (∀ i, 0 ≤ θ i) ∧ ∑ i, θ i = 1 ∧
      (∀ i, x ∉ closure (R i) → θ i = 0) ∧ v = ∑ i, θ i • f i x } := rfl

/-- Membership characterization for `ODE.regionFilippovSet`. -/
theorem mem_regionFilippovSet_iff {R : ι → Set E} {f : ι → E → E} {x v : E} :
    v ∈ regionFilippovSet R f x ↔ ∃ θ : ι → ℝ, (∀ i, 0 ≤ θ i) ∧ ∑ i, θ i = 1 ∧
      (∀ i, x ∉ closure (R i) → θ i = 0) ∧ v = ∑ i, θ i • f i x := Iff.rfl

/-- Every subsystem field `f i x` whose region closure contains `x` lies in
`regionFilippovSet R f x`. -/
theorem mem_regionFilippovSet_of_mem_closure {R : ι → Set E} {f : ι → E → E} {x : E} {i : ι}
    (hx : x ∈ closure (R i)) : f i x ∈ regionFilippovSet R f x := by
  classical
  refine ⟨fun j ↦ if j = i then 1 else 0, fun j ↦ by by_cases h : j = i <;> simp [h],
    by simp, fun j hj ↦ ?_, by simp⟩
  by_cases hji : j = i
  · subst hji; exact absurd hx hj
  · simp [hji]

/-- On an open region `R i` of a pairwise disjoint family `R`, the Filippov convexification set
reduces to the singleton `{f i x}`. -/
theorem regionFilippovSet_eq_singleton_of_mem {R : ι → Set E} (f : ι → E → E) {x : E} {i : ι}
    (hpair : Pairwise (Disjoint on R)) (hopen : ∀ j, IsOpen (R j)) (hx : x ∈ R i) :
    regionFilippovSet R f x = {f i x} := by
  refine Set.eq_singleton_iff_unique_mem.mpr
    ⟨mem_regionFilippovSet_of_mem_closure (subset_closure hx), ?_⟩
  rintro v ⟨θ, _, hsum, hsupp, rfl⟩
  have hzero : ∀ j, j ≠ i → θ j = 0 := fun j hji ↦ hsupp j fun hclos ↦
    (closure_minimal (hpair hji.symm).subset_compl_left (hopen i).isClosed_compl hclos) hx
  have hθi : θ i = 1 := by
    rw [← hsum, Finset.sum_eq_single i (fun j _ hji ↦ hzero j hji)
      (fun hi ↦ absurd (Finset.mem_univ i) hi)]
  rw [Finset.sum_eq_single i (fun j _ hji ↦ by rw [hzero j hji, zero_smul])
    (fun hi ↦ absurd (Finset.mem_univ i) hi), hθi, one_smul]

/-- `regionFilippovSet R f x` is nonempty whenever `x` belongs to the union of region closures. -/
theorem nonempty_regionFilippovSet_of_mem_iUnion_closure {R : ι → Set E} (f : ι → E → E) {x : E}
    (hx : x ∈ ⋃ i, closure (R i)) : (regionFilippovSet R f x).Nonempty := by
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
  exact ⟨f i x, mem_regionFilippovSet_of_mem_closure hi⟩

/-- `regionFilippovSet R f x` is nonempty everywhere when the union of the regions is dense in
`E`. -/
theorem nonempty_regionFilippovSet_of_closure_iUnion_eq_univ {R : ι → Set E} (f : ι → E → E)
    (hcov : closure (⋃ i, R i) = Set.univ) (x : E) : (regionFilippovSet R f x).Nonempty := by
  have hx : x ∈ ⋃ i, closure (R i) := by
    rw [← closure_iUnion_of_finite, hcov]
    exact Set.mem_univ x
  exact nonempty_regionFilippovSet_of_mem_iUnion_closure f hx

/-- Every value `regionFilippovSet R f x` is convex over `ℝ`. -/
theorem convex_regionFilippovSet (R : ι → Set E) (f : ι → E → E) (x : E) :
    Convex ℝ (regionFilippovSet R f x) := by
  rintro v₁ ⟨θ₁, h10, h1s, h1z, rfl⟩ v₂ ⟨θ₂, h20, h2s, h2z, rfl⟩ a b ha hb hab
  refine ⟨fun i ↦ a * θ₁ i + b * θ₂ i,
    fun i ↦ add_nonneg (mul_nonneg ha (h10 i)) (mul_nonneg hb (h20 i)), ?_, ?_, ?_⟩
  · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, h1s, h2s, mul_one, hab]
  · intro i hi; dsimp only; rw [h1z i hi, h2z i hi, mul_zero, mul_zero, add_zero]
  · simp only [Finset.smul_sum, smul_smul, add_smul, Finset.sum_add_distrib]

/-- Every value `regionFilippovSet R f x` is compact when addition and scalar multiplication are
continuous. -/
theorem isCompact_regionFilippovSet [ContinuousSMul ℝ E] [ContinuousAdd E]
    (R : ι → Set E) (f : ι → E → E) (x : E) : IsCompact (regionFilippovSet R f x) := by
  let K : Set (ι → ℝ) :=
    {θ | (∀ i, 0 ≤ θ i) ∧ ∑ i, θ i = 1 ∧ ∀ i, x ∉ closure (R i) → θ i = 0}
  have hK_closed : IsClosed K := by
    have h1 : IsClosed {θ : ι → ℝ | ∀ i, 0 ≤ θ i} := by
      rw [show {θ : ι → ℝ | ∀ i, 0 ≤ θ i} = ⋂ i, {θ | 0 ≤ θ i} by ext; simp]
      exact isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)
    have h2 : IsClosed {θ : ι → ℝ | ∑ i, θ i = 1} :=
      isClosed_eq (continuous_finsetSum Finset.univ fun i _ ↦ continuous_apply i)
        continuous_const
    have h3 : IsClosed {θ : ι → ℝ | ∀ i, x ∉ closure (R i) → θ i = 0} := by
      have heq : {θ : ι → ℝ | ∀ i, x ∉ closure (R i) → θ i = 0} =
          ⋂ i : ι, ⋂ (_ : x ∉ closure (R i)), {θ : ι → ℝ | θ i = 0} := by ext θ; simp
      rw [heq]
      exact isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦
        isClosed_eq (continuous_apply i) continuous_const
    exact h1.inter (h2.inter h3)
  have hK_sub : K ⊆ Set.Icc (0 : ι → ℝ) 1 := fun θ ⟨h0, hsum, _⟩ ↦
    ⟨h0, fun i ↦ (Finset.single_le_sum (fun j _ ↦ h0 j) (Finset.mem_univ i)).trans_eq hsum⟩
  have hK_compact : IsCompact K := isCompact_Icc.of_isClosed_subset hK_closed hK_sub
  let Φ : (ι → ℝ) → E := fun θ ↦ ∑ i, θ i • f i x
  have hΦ_cont : Continuous Φ :=
    continuous_finsetSum _ fun i _ ↦ (continuous_apply i).smul continuous_const
  have himg : regionFilippovSet R f x = Φ '' K := by
    ext v
    simp only [mem_regionFilippovSet_iff, Set.mem_image, K, Φ]
    exact ⟨fun ⟨θ, h0, hsum, hsupp, hv⟩ ↦ ⟨θ, ⟨h0, hsum, hsupp⟩, hv.symm⟩,
      fun ⟨θ, ⟨h0, hsum, hsupp⟩, hv⟩ ↦ ⟨θ, h0, hsum, hsupp, hv.symm⟩⟩
  rw [himg]
  exact hK_compact.image hΦ_cont

/-- Every value `regionFilippovSet R f x` is closed in any `T2Space` with continuous vector-space
operations. -/
theorem isClosed_regionFilippovSet [ContinuousSMul ℝ E] [ContinuousAdd E] [T2Space E]
    (R : ι → Set E) (f : ι → E → E) (x : E) : IsClosed (regionFilippovSet R f x) :=
  (isCompact_regionFilippovSet R f x).isClosed

end MultiRegionBasic

section MultiRegionMarchaud

variable {E ι : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
/-- Helper: local boundedness of a function `g : E → E` on a closed set `S` near `x ∈ S`. -/
private lemma exists_nhds_norm_le_of_continuousOn {S : Set E} {g : E → E} {x : E}
    (hg : ContinuousOn g S) (hx : x ∈ S) :
    ∃ U ∈ 𝓝 x, ∀ y ∈ U, y ∈ S → ‖g y‖ ≤ ‖g x‖ + 1 := by
  obtain ⟨V, hV_nhds, hV_sub⟩ :=
    mem_nhdsWithin_iff_exists_mem_nhds_inter.mp ((hg x hx).tendsto (Metric.ball_mem_nhds _ one_pos))
  refine ⟨V, hV_nhds, fun y hyV hyS ↦ ?_⟩
  have hdist : dist (g y) (g x) < 1 := hV_sub ⟨hyV, hyS⟩
  rw [dist_eq_norm] at hdist
  linarith [norm_sub_norm_le (g y) (g x)]

/-- When each vector field `f i` is continuous on `closure (R i)`, the multi-region Filippov
convexification map `regionFilippovSet R f` has a closed graph. -/
theorem hasClosedGraphSetValued_regionFilippovSet {R : ι → Set E} {f : ι → E → E}
    (hf : ∀ i, ContinuousOn (f i) (closure (R i))) :
    HasClosedGraphSetValued (regionFilippovSet R f) := by
  rw [hasClosedGraphSetValued_iff, ← isSeqClosed_iff_isClosed]
  rintro p ⟨x, v⟩ hmem hlim
  have hx_lim : Tendsto (fun n ↦ (p n).1) atTop (𝓝 x) :=
    continuous_fst.continuousAt.tendsto.comp hlim
  have hv_lim : Tendsto (fun n ↦ (p n).2) atTop (𝓝 v) :=
    continuous_snd.continuousAt.tendsto.comp hlim
  choose θ hθ0 hθs hθz hpv using fun n ↦ (mem_regionFilippovSet_iff.mp (hmem n))
  have hΔ_closed : IsClosed {w : ι → ℝ | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1} := by
    rw [show {w : ι → ℝ | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1} =
      (⋂ i, {w : ι → ℝ | 0 ≤ w i}) ∩ {w : ι → ℝ | ∑ i, w i = 1} by ext; simp]
    exact (isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_eq (continuous_finsetSum Finset.univ fun i _ ↦ continuous_apply i)
        continuous_const)
  have hΔ_compact : IsCompact {w : ι → ℝ | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1} :=
    isCompact_Icc.of_isClosed_subset hΔ_closed fun w ⟨hw0, hws⟩ ↦
      ⟨hw0, fun i ↦ (Finset.single_le_sum (fun j _ ↦ hw0 j) (Finset.mem_univ i)).trans_eq hws⟩
  obtain ⟨θ₀, hθ₀_mem, φ, hφ_mono, hθ_lim⟩ :=
    hΔ_compact.tendsto_subseq fun n ↦ ⟨hθ0 n, hθs n⟩
  have hθz₀ : ∀ i, x ∉ closure (R i) → θ₀ i = 0 := fun i hxi ↦ by
    have hev : ∀ᶠ k in atTop, (p (φ k)).1 ∉ closure (R i) :=
      (hx_lim.comp hφ_mono.tendsto_atTop).eventually (isClosed_closure.isOpen_compl.mem_nhds hxi)
    exact tendsto_nhds_unique ((continuous_apply i).continuousAt.tendsto.comp hθ_lim)
      (tendsto_const_nhds.congr' (hev.mono fun k hk ↦ (hθz (φ k) i hk).symm))
  have hterm_lim : ∀ i,
      Tendsto (fun k ↦ θ (φ k) i • f i (p (φ k)).1) atTop (𝓝 (θ₀ i • f i x)) := by
    intro i
    by_cases hxi : x ∈ closure (R i)
    · by_cases hθi : θ₀ i = 0
      · rw [hθi, zero_smul, Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨U, hU_nhds, hU_bd⟩ := exists_nhds_norm_le_of_continuousOn (hf i) hxi
        have hθi_lim : Tendsto (fun k ↦ θ (φ k) i) atTop (𝓝 0) :=
          hθi ▸ (continuous_apply i).continuousAt.tendsto.comp hθ_lim
        have hδ : 0 < ε / (‖f i x‖ + 2) := div_pos hε (by positivity)
        obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
          ((hx_lim.comp hφ_mono.tendsto_atTop).eventually hU_nhds)
        obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hθi_lim (ε / (‖f i x‖ + 2)) hδ
        refine ⟨max N₁ N₂, fun k hk ↦ ?_⟩
        rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (hθ0 (φ k) i)]
        by_cases hy : (p (φ k)).1 ∈ closure (R i)
        · have hnorm_f := hU_bd _ (hN₁ k (le_trans (le_max_left _ _) hk)) hy
          have hθ_lt : θ (φ k) i < ε / (‖f i x‖ + 2) := by
            have h1 := hN₂ k (le_trans (le_max_right _ _) hk)
            rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hθ0 (φ k) i)] at h1
          have hmul : θ (φ k) i * ‖f i (p (φ k)).1‖ ≤ (ε / (‖f i x‖ + 2)) * (‖f i x‖ + 1) :=
            mul_le_mul hθ_lt.le hnorm_f (norm_nonneg _) hδ.le
          have hlt2 : (ε / (‖f i x‖ + 2)) * (‖f i x‖ + 1) < ε := by
            have hpos : 0 < ‖f i x‖ + 2 := by positivity
            calc (ε / (‖f i x‖ + 2)) * (‖f i x‖ + 1)
                < (ε / (‖f i x‖ + 2)) * (‖f i x‖ + 2) := mul_lt_mul_of_pos_left (by linarith) hδ
              _ = ε := div_mul_cancel₀ ε hpos.ne'
          exact hmul.trans_lt hlt2
        · rw [hθz (φ k) i hy, zero_mul]; exact hε
      · have hev_nz : ∀ᶠ k in atTop, θ (φ k) i ≠ 0 :=
          ((continuous_apply i).continuousAt.tendsto.comp hθ_lim).eventually_ne hθi
        have hx_within : Tendsto (fun k ↦ (p (φ k)).1) atTop (𝓝[closure (R i)] x) :=
          tendsto_nhdsWithin_iff.mpr ⟨hx_lim.comp hφ_mono.tendsto_atTop,
            hev_nz.mono fun k hk ↦ by_contra fun hnot ↦ hk (hθz (φ k) i hnot)⟩
        exact ((continuous_apply i).continuousAt.tendsto.comp hθ_lim).smul
          ((hf i x hxi).tendsto.comp hx_within)
    · have hev : ∀ᶠ k in atTop, (p (φ k)).1 ∉ closure (R i) :=
        (hx_lim.comp hφ_mono.tendsto_atTop).eventually (isClosed_closure.isOpen_compl.mem_nhds hxi)
      rw [hθz₀ i hxi, zero_smul]
      exact tendsto_const_nhds.congr'
        (hev.mono fun k hk ↦ by dsimp only; rw [hθz (φ k) i hk, zero_smul])
  have hsum_lim : Tendsto (fun k ↦ (p (φ k)).2) atTop (𝓝 (∑ i, θ₀ i • f i x)) :=
    (tendsto_finsetSum Finset.univ fun i _ ↦ hterm_lim i).congr fun k ↦ (hpv (φ k)).symm
  exact mem_regionFilippovSet_iff.mpr ⟨θ₀, hθ₀_mem.1, hθ₀_mem.2, hθz₀,
    tendsto_nhds_unique (hv_lim.comp hφ_mono.tendsto_atTop) hsum_lim⟩

/-- When each vector field `f i` is continuous on `closure (R i)`, the multi-region Filippov
convexification map `regionFilippovSet R f` is locally bounded. -/
theorem isLocallyBoundedSetValued_regionFilippovSet {R : ι → Set E} {f : ι → E → E}
    (hf : ∀ i, ContinuousOn (f i) (closure (R i))) :
    IsLocallyBoundedSetValued (regionFilippovSet R f) := by
  rw [isLocallyBoundedSetValued_iff]
  intro x
  have hU_i : ∀ i : ι, ∃ U ∈ 𝓝 x, ∀ y ∈ U, y ∈ closure (R i) → ‖f i y‖ ≤ ‖f i x‖ + 1 := by
    intro i
    by_cases hxi : x ∈ closure (R i)
    · exact exists_nhds_norm_le_of_continuousOn (hf i) hxi
    · exact ⟨(closure (R i))ᶜ, isClosed_closure.isOpen_compl.mem_nhds hxi,
        fun _ hy hyR ↦ absurd hyR hy⟩
  choose U hU_nhds hU_bd using hU_i
  refine ⟨⋂ i : ι, U i, Filter.iInter_mem.mpr hU_nhds, ∑ i : ι, (‖f i x‖ + 1), ?_⟩
  intro y hy v hv
  obtain ⟨θ, hθ0, hθs, hθz, rfl⟩ := mem_regionFilippovSet_iff.mp hv
  have hθ_le : ∀ i, θ i ≤ 1 := fun i ↦
    (Finset.single_le_sum (fun j _ ↦ hθ0 j) (Finset.mem_univ i)).trans_eq hθs
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [norm_smul, Real.norm_of_nonneg (hθ0 i)]
  by_cases hyR : y ∈ closure (R i)
  · calc θ i * ‖f i y‖ ≤ 1 * (‖f i x‖ + 1) :=
          mul_le_mul (hθ_le i) (hU_bd i y (Set.mem_iInter.mp hy i) hyR) (norm_nonneg _) zero_le_one
      _ = ‖f i x‖ + 1 := one_mul _
  · rw [hθz i hyR, zero_mul]; positivity

/-- Under region-closure continuity of each `f i` and density `closure (⋃ i, R i) = Set.univ`,
`regionFilippovSet R f` is a Marchaud map on `E`. -/
theorem isMarchaudMap_regionFilippovSet {R : ι → Set E} {f : ι → E → E}
    (hf : ∀ i, ContinuousOn (f i) (closure (R i)))
    (hcov : closure (⋃ i, R i) = Set.univ) :
    IsMarchaudMap (regionFilippovSet R f) := by
  rw [isMarchaudMap_iff]
  exact ⟨nonempty_regionFilippovSet_of_closure_iUnion_eq_univ f hcov, convex_regionFilippovSet R f,
    hasClosedGraphSetValued_regionFilippovSet hf, isLocallyBoundedSetValued_regionFilippovSet hf⟩

end MultiRegionMarchaud

/-! ### 2. Step-Function KKT Conditions and Parametric LP Equivalence -/

section StepFunctionKKT

/-- Scalar KKT complementarity system on `[0, 1]` for multiplier `α : ℝ` with dual multipliers
`lamN, lamP : ℝ` and cost coefficient `c : ℝ`. -/
@[expose]
def IsStepFunctionKKT (c α lamN lamP : ℝ) : Prop :=
  0 = c - lamP + lamN ∧ 0 ≤ α ∧ 0 ≤ lamN ∧ α * lamN = 0 ∧
    0 ≤ 1 - α ∧ 0 ≤ lamP ∧ (1 - α) * lamP = 0

/-- Definitional unfolding of `ODE.IsStepFunctionKKT`. -/
theorem isStepFunctionKKT_def (c α lamN lamP : ℝ) :
    IsStepFunctionKKT c α lamN lamP =
      (0 = c - lamP + lamN ∧ 0 ≤ α ∧ 0 ≤ lamN ∧ α * lamN = 0 ∧
        0 ≤ 1 - α ∧ 0 ≤ lamP ∧ (1 - α) * lamP = 0) := rfl

/-- Characterization of `ODE.IsStepFunctionKKT`. -/
theorem isStepFunctionKKT_iff {c α lamN lamP : ℝ} :
    IsStepFunctionKKT c α lamN lamP ↔
      0 = c - lamP + lamN ∧ 0 ≤ α ∧ 0 ≤ lamN ∧ α * lamN = 0 ∧
        0 ≤ 1 - α ∧ 0 ≤ lamP ∧ (1 - α) * lamP = 0 := Iff.rfl

/-- Existence of KKT dual multipliers `(lamN, lamP)` for `IsStepFunctionKKT c α lamN lamP` holds
if and only if `α = (1 + s) / 2` for some `s ∈ setValuedSgn c`. -/
theorem exists_isStepFunctionKKT_iff_mem_stepSetValuedSgn {c α : ℝ} :
    (∃ lamN lamP, IsStepFunctionKKT c α lamN lamP) ↔
      ∃ s ∈ setValuedSgn c, α = (1 + s) / 2 := by
  constructor
  · rintro ⟨lamN, lamP, hstat, hα0, hN0, hcN, hα1, hP0, hcP⟩
    refine ⟨2 * α - 1, mem_setValuedSgn_iff.mpr ⟨abs_le.mpr ⟨by linarith, by linarith⟩, ?_⟩,
      by ring⟩
    have hcases : lamP = 0 ∨ lamN = 0 := by
      rcases hα0.eq_or_lt with rfl | hpos
      · left; linarith
      · right; exact (mul_eq_zero.mp hcN).resolve_left hpos.ne'
    have hmul : c * (2 * α - 1) = lamP + lamN := by
      have hc_eq : c = lamP - lamN := by linarith
      rw [hc_eq]; nlinarith
    rw [hmul]
    rcases hcases with rfl | rfl
    · rw [zero_add, show c = -lamN by linarith, abs_neg, abs_of_nonneg hN0]
    · rw [add_zero, show c = lamP by linarith, abs_of_nonneg hP0]
  · rintro ⟨s, hs, rfl⟩
    rw [mem_setValuedSgn_iff] at hs
    obtain ⟨hs_abs, hs_mul⟩ := hs
    obtain ⟨hs_ge, hs_le⟩ := abs_le.mp hs_abs
    refine ⟨max (-c) 0, max c 0, ?_, by linarith, le_max_right _ _, ?_,
      by linarith, le_max_right _ _, ?_⟩
    · rcases le_total c 0 with hc | hc
      · rw [max_eq_left (neg_nonneg.mpr hc), max_eq_right hc]; ring
      · rw [max_eq_right (neg_nonpos.mpr hc), max_eq_left hc]; ring
    · rcases lt_or_ge c 0 with hc | hc
      · have hs1 : s = -1 := by rw [abs_of_neg hc] at hs_mul; nlinarith
        rw [hs1]; norm_num
      · rw [max_eq_right (neg_nonpos.mpr hc), mul_zero]
    · rcases lt_or_ge 0 c with hc | hc
      · have hs1 : s = 1 := by rw [abs_of_pos hc] at hs_mul; nlinarith
        rw [hs1]; norm_num
      · rw [max_eq_right hc, mul_zero]

/-- Existence of KKT dual multipliers `(lamN, lamP)` holds if and only if `α ∈ [0, 1]` and `α`
minimizes `a ↦ -c * a` on `[0, 1]`. -/
theorem exists_isStepFunctionKKT_iff_isMinOn {c α : ℝ} :
    (∃ lamN lamP, IsStepFunctionKKT c α lamN lamP) ↔
      α ∈ Set.Icc 0 1 ∧ IsMinOn (fun a ↦ -c * a) (Set.Icc 0 1) α := by
  rw [exists_isStepFunctionKKT_iff_mem_stepSetValuedSgn]
  constructor
  · rintro ⟨s, hs, rfl⟩
    rw [mem_setValuedSgn_iff] at hs
    obtain ⟨hs_abs, hs_mul⟩ := hs
    obtain ⟨hs_ge, hs_le⟩ := abs_le.mp hs_abs
    refine ⟨⟨by linarith, by linarith⟩, isMinOn_iff.mpr fun a ⟨ha0, ha1⟩ ↦ ?_⟩
    have hmul_eq : c * ((1 + s) / 2) = (c + |c|) / 2 := by linarith
    have hca_le : c * a ≤ (c + |c|) / 2 := by
      rcases le_total c 0 with hc | hc
      · rw [abs_of_nonpos hc]; nlinarith
      · rw [abs_of_nonneg hc]; nlinarith
    have hle : c * a ≤ c * ((1 + s) / 2) := hca_le.trans hmul_eq.symm.le
    linarith
  · rintro ⟨⟨hα0, hα1⟩, hmin⟩
    refine ⟨2 * α - 1, mem_setValuedSgn_iff.mpr ⟨abs_le.mpr ⟨by linarith, by linarith⟩, ?_⟩,
      by ring⟩
    rcases lt_trichotomy c 0 with hc | rfl | hc
    · have h0 := isMinOn_iff.mp hmin 0 ⟨le_rfl, zero_le_one⟩
      have hα_zero : α = 0 := le_antisymm (by nlinarith) hα0
      rw [hα_zero, abs_of_neg hc]; ring
    · simp
    · have h1 := isMinOn_iff.mp hmin 1 ⟨zero_le_one, le_rfl⟩
      have hα_one : α = 1 := le_antisymm hα1 (by nlinarith)
      rw [hα_one, abs_of_pos hc]; ring

/-- When `α ∈ [0, 1]`, KKT dual multiplier existence reduces directly to `IsMinOn`. -/
theorem exists_isStepFunctionKKT_iff_isMinOn_of_mem {c α : ℝ} (hα : α ∈ Set.Icc 0 1) :
    (∃ lamN lamP, IsStepFunctionKKT c α lamN lamP) ↔
      IsMinOn (fun a ↦ -c * a) (Set.Icc 0 1) α :=
  exists_isStepFunctionKKT_iff_isMinOn.trans (and_iff_right hα)

/-- Vectorized coordinatewise step-function KKT complementarity system on `ι → ℝ`. -/
@[expose]
def IsVecStepFunctionKKT {ι : Type*} (c α lamN lamP : ι → ℝ) : Prop :=
  ∀ j, IsStepFunctionKKT (c j) (α j) (lamN j) (lamP j)

/-- Definitional unfolding of `ODE.IsVecStepFunctionKKT`. -/
theorem isVecStepFunctionKKT_def {ι : Type*} (c α lamN lamP : ι → ℝ) :
    IsVecStepFunctionKKT c α lamN lamP =
      ∀ j, IsStepFunctionKKT (c j) (α j) (lamN j) (lamP j) := rfl

/-- Characterization of `ODE.IsVecStepFunctionKKT`. -/
theorem isVecStepFunctionKKT_iff {ι : Type*} {c α lamN lamP : ι → ℝ} :
    IsVecStepFunctionKKT c α lamN lamP ↔
      ∀ j, IsStepFunctionKKT (c j) (α j) (lamN j) (lamP j) := Iff.rfl

/-- Vectorized KKT multiplier existence holds if and only if each coordinate `α j` equals
`(1 + s j) / 2` for some selection `s j ∈ setValuedSgn (c j)`. -/
theorem exists_isVecStepFunctionKKT_iff_mem_stepSetValuedSgn {ι : Type*} {c α : ι → ℝ} :
    (∃ lamN lamP, IsVecStepFunctionKKT c α lamN lamP) ↔
      ∃ s : ι → ℝ, (∀ j, s j ∈ setValuedSgn (c j)) ∧ ∀ j, α j = (1 + s j) / 2 := by
  constructor
  · rintro ⟨lamN, lamP, h⟩
    choose s hs hα using fun j ↦
      exists_isStepFunctionKKT_iff_mem_stepSetValuedSgn.mp ⟨lamN j, lamP j, h j⟩
    exact ⟨s, hs, hα⟩
  · rintro ⟨s, hs, hα⟩
    choose lamN lamP h using fun j ↦
      exists_isStepFunctionKKT_iff_mem_stepSetValuedSgn.mpr ⟨s j, hs j, hα j⟩
    exact ⟨lamN, lamP, h⟩

/-- Vectorized KKT multiplier existence holds if and only if `α j` equals `(1 + s j) / 2` for
some `s ∈ euclideanSetValuedSgn (WithLp.toLp 2 c)`. -/
theorem exists_isVecStepFunctionKKT_iff_mem_euclideanSetValuedSgn {ι : Type*} {c α : ι → ℝ} :
    (∃ lamN lamP, IsVecStepFunctionKKT c α lamN lamP) ↔
      ∃ s ∈ euclideanSetValuedSgn (WithLp.toLp 2 c), ∀ j, α j = (1 + s j) / 2 := by
  rw [exists_isVecStepFunctionKKT_iff_mem_stepSetValuedSgn]
  exact ⟨fun ⟨s, hs, hα⟩ ↦ ⟨WithLp.toLp 2 s, mem_euclideanSetValuedSgn_iff.mpr hs, hα⟩,
    fun ⟨s, hs, hα⟩ ↦ ⟨fun j ↦ s j, mem_euclideanSetValuedSgn_iff.mp hs, hα⟩⟩

/-- On finite index sets `ι`, vectorized KKT multiplier existence holds if and only if `α` lies
in the unit cube `{a : ι → ℝ | ∀ j, a j ∈ Set.Icc 0 1}` and minimizes `- ∑ j, c j * a j` there. -/
theorem exists_isVecStepFunctionKKT_iff_isMinOn {ι : Type*} [Fintype ι] {c α : ι → ℝ} :
    (∃ lamN lamP, IsVecStepFunctionKKT c α lamN lamP) ↔
      α ∈ {a : ι → ℝ | ∀ j, a j ∈ Set.Icc 0 1} ∧
        IsMinOn (fun a : ι → ℝ ↦ - ∑ j, c j * a j) {a | ∀ j, a j ∈ Set.Icc 0 1} α := by
  classical
  have hpoint :
      (∃ lamN lamP, IsVecStepFunctionKKT c α lamN lamP) ↔
        ∀ j, α j ∈ Set.Icc 0 1 ∧ IsMinOn (fun x ↦ -c j * x) (Set.Icc 0 1) (α j) := by
    constructor
    · rintro ⟨lamN, lamP, h⟩ j
      exact exists_isStepFunctionKKT_iff_isMinOn.mp ⟨lamN j, lamP j, h j⟩
    · intro h
      choose lamN lamP hkkt using fun j ↦ exists_isStepFunctionKKT_iff_isMinOn.mpr (h j)
      exact ⟨lamN, lamP, hkkt⟩
  rw [hpoint]
  constructor
  · intro h
    refine ⟨fun j ↦ (h j).1, isMinOn_iff.mpr fun a ha ↦ ?_⟩
    rw [neg_le_neg_iff]
    exact Finset.sum_le_sum fun j _ ↦ by linarith [isMinOn_iff.mp (h j).2 _ (ha j)]
  · rintro ⟨hα, hmin⟩ j
    refine ⟨hα j, isMinOn_iff.mpr fun x hx ↦ ?_⟩
    have ha_mem : Function.update α j x ∈ {a : ι → ℝ | ∀ k, a k ∈ Set.Icc 0 1} := fun k ↦ by
      by_cases hkj : k = j
      · subst hkj; simpa using hx
      · simpa [hkj] using hα k
    have hle := isMinOn_iff.mp hmin _ ha_mem
    have hsplit_α : ∑ k : ι, c k * α k = c j * α j + ∑ k ∈ Finset.univ.erase j, c k * α k :=
      (Finset.add_sum_erase Finset.univ (fun k ↦ c k * α k) (Finset.mem_univ j)).symm
    have hsplit_u : ∑ k : ι, c k * Function.update α j x k =
        c j * x + ∑ k ∈ Finset.univ.erase j, c k * α k := by
      rw [← Finset.add_sum_erase Finset.univ (fun k ↦ c k * Function.update α j x k)
        (Finset.mem_univ j), Function.update_self]
      congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
    rw [hsplit_α, hsplit_u] at hle
    linarith

/-- When `α` lies in the unit cube, vectorized KKT multiplier existence reduces to `IsMinOn`. -/
theorem exists_isVecStepFunctionKKT_iff_isMinOn_of_mem {ι : Type*} [Fintype ι] {c α : ι → ℝ}
    (hα : α ∈ {a : ι → ℝ | ∀ j, a j ∈ Set.Icc 0 1}) :
    (∃ lamN lamP, IsVecStepFunctionKKT c α lamN lamP) ↔
      IsMinOn (fun a : ι → ℝ ↦ - ∑ j, c j * a j) {a | ∀ j, a j ∈ Set.Icc 0 1} α :=
  exists_isVecStepFunctionKKT_iff_isMinOn.trans (and_iff_right hα)

end StepFunctionKKT

/-! ### 3. Monotone AC Time-Rescaling and Change-of-Variables Calculus -/

section TimeRescaling

/-- Monotone change of variables for Banach-valued interval integrals when `t` is everywhere
differentiable on the open interval with nonnegative derivative `t'`. -/
theorem intervalIntegral_comp_deriv_eq_of_nonneg {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {t t' : ℝ → ℝ} {g : ℝ → E} {a b : ℝ}
    (ht : ContinuousOn t (Set.uIcc a b))
    (htt' : ∀ τ ∈ Set.Ioo (min a b) (max a b), HasDerivAt t (t' τ) τ)
    (ht' : ∀ τ ∈ Set.Ioo (min a b) (max a b), 0 ≤ t' τ) :
    ∫ τ in a..b, t' τ • g (t τ) = ∫ s in t a..t b, g s :=
  intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg ht htt' ht'

/-- Helper: an AC scalar curve with a.e. nonnegative density on `[a, b]` is monotone on `[a, b]`.
-/
private lemma monotoneOn_of_eq_add_intervalIntegral_nonneg {t t' : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (ht' : IntervalIntegrable t' volume a b)
    (hrep : ∀ τ ∈ Set.Icc a b, t τ = t a + ∫ σ in a..τ, t' σ)
    (ht'_nn : ∀ᵐ σ ∂(volume.restrict (Set.Icc a b)), 0 ≤ t' σ) :
    MonotoneOn t (Set.Icc a b) := by
  intro τ₁ hτ₁ τ₂ hτ₂ h12
  have hsub₁ : Set.uIcc a τ₁ ⊆ Set.uIcc a b :=
    Set.uIcc_subset_uIcc left_mem_uIcc (by rwa [Set.uIcc_of_le hab])
  have hsub₂ : Set.uIcc τ₁ τ₂ ⊆ Set.uIcc a b := by
    rw [Set.uIcc_of_le h12, Set.uIcc_of_le hab]
    exact Set.Icc_subset_Icc hτ₁.1 hτ₂.2
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (ht'.mono_set hsub₁) (ht'.mono_set hsub₂)
  have hnn : 0 ≤ ∫ σ in τ₁..τ₂, t' σ :=
    intervalIntegral.integral_nonneg_of_ae_restrict h12
      (ae_restrict_of_ae_restrict_of_subset (Set.Icc_subset_Icc hτ₁.1 hτ₂.2) ht'_nn)
  rw [hrep τ₁ hτ₁, hrep τ₂ hτ₂, ← hadj]
  linarith

/-- **Banach-valued AC monotone change of variables**: if `a ≤ b`, `t` is absolutely continuous on
`[a, b]` with representation `t τ = t a + ∫ σ in a..τ, t' σ` and `0 ≤ t'` a.e. on `[a, b]`, and
`g : ℝ → E` is continuous on `[t a, t b]`, then
`∫ τ in a..b, t' τ • g (t τ) = ∫ s in t a..t b, g s`. -/
theorem intervalIntegral_comp_deriv_eq_of_continuousOn_of_ac {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {t t' : ℝ → ℝ} {g : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (ht' : IntervalIntegrable t' volume a b)
    (hrep : ∀ τ ∈ Set.Icc a b, t τ = t a + ∫ σ in a..τ, t' σ)
    (ht'_nn : ∀ᵐ σ ∂(volume.restrict (Set.Icc a b)), 0 ≤ t' σ)
    (hg : ContinuousOn g (Set.Icc (t a) (t b))) :
    ∫ τ in a..b, t' τ • g (t τ) = ∫ s in t a..t b, g s := by
  by_cases hE : CompleteSpace E; swap
  · simp [intervalIntegral, integral_of_not_completeSpace hE]
  have : CompleteSpace E := hE
  have ht_mono : MonotoneOn t (Set.Icc a b) :=
    monotoneOn_of_eq_add_intervalIntegral_nonneg hab ht' hrep ht'_nn
  have htab : t a ≤ t b := ht_mono (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  have ht_maps : MapsTo t (Set.Icc a b) (Set.Icc (t a) (t b)) := fun τ hτ ↦
    ⟨ht_mono (left_mem_Icc.mpr hab) hτ hτ.1, ht_mono hτ (right_mem_Icc.mpr hab) hτ.2⟩
  have ht_cont : ContinuousOn t (Set.Icc a b) :=
    IsAbsolutelyContinuousOn.continuousOn hab ⟨t', ht', hrep⟩
  have hg_comp_cont : ContinuousOn (fun τ ↦ g (t τ)) (Set.Icc a b) := hg.comp ht_cont ht_maps
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_comp_cont
  have ht_int : IntegrableOn t' (Set.Icc a b) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp ht'
  have hsmul_int : IntervalIntegrable (fun τ ↦ t' τ • g (t τ)) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    refine (ht_int.norm.mul_const (max 0 M)).mono'
      (ht_int.aestronglyMeasurable.smul (hg_comp_cont.aestronglyMeasurable measurableSet_Icc)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left ((hM τ hτ).trans (le_max_right 0 M)) (norm_nonneg _)
  have hg_int : IntervalIntegrable g volume (t a) (t b) :=
    (Set.uIcc_of_le htab ▸ hg).intervalIntegrable
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).mpr fun L ↦ ?_
  rw [← L.intervalIntegral_comp_comm hsmul_int, ← L.intervalIntegral_comp_comm hg_int]
  simp_rw [map_smul, smul_eq_mul]
  let clamp : ℝ → ℝ := fun s ↦ max (t a) (min s (t b))
  have hclamp_maps : ∀ s, clamp s ∈ Set.Icc (t a) (t b) := fun s ↦
    ⟨le_max_left _ _, max_le htab (min_le_right _ _)⟩
  have hclamp_eq : ∀ s ∈ Set.Icc (t a) (t b), clamp s = s := fun s hs ↦ by
    simp only [clamp, min_eq_left hs.2, max_eq_right hs.1]
  let h : ℝ → ℝ := fun s ↦ L (g (clamp s))
  have hh_cont : Continuous h := (L.continuous.comp_continuousOn hg).comp_continuous
    (continuous_const.max (continuous_id.min continuous_const)) hclamp_maps
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (L.continuous.comp_continuousOn hg)
  let Knn : ℝ≥0 := ⟨max 0 K, le_max_left 0 K⟩
  let Φ : ℝ → ℝ := fun s ↦ ∫ u in (t a)..s, h u
  have hΦ_lip : LipschitzWith Knn Φ := LipschitzWith.of_dist_le_mul fun s₁ s₂ ↦ by
    have hsub : Φ s₁ - Φ s₂ = ∫ u in s₂..s₁, h u :=
      intervalIntegral.integral_interval_sub_left
        (hh_cont.intervalIntegrable _ _) (hh_cont.intervalIntegrable _ _)
    rw [Real.dist_eq, ← Real.norm_eq_abs, hsub, dist_eq_norm]
    exact intervalIntegral.norm_integral_le_of_norm_le_const (a := s₂) (b := s₁)
      fun u _ ↦ (hK (clamp u) (hclamp_maps u)).trans (le_max_right 0 K)
  have ht_ac : AbsolutelyContinuousOnInterval t a b :=
    ((absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral hab ht_int).mpr
      hrep).1
  have hΦ_deriv : ∀ s, HasDerivAt Φ (h s) s := fun s ↦ by
    simpa only [Φ] using intervalIntegral.integral_hasDerivAt_right
      (hh_cont.intervalIntegrable (t a) s)
      (hh_cont.stronglyMeasurableAtFilter _ _) hh_cont.continuousAt
  have hcongr : ∀ᵐ τ ∂volume, τ ∈ Set.uIoc a b → t' τ * L (g (t τ)) = deriv (Φ ∘ t) τ := by
    rw [← ae_restrict_iff' measurableSet_uIoc, Set.uIoc_of_le hab]
    refine ae_restrict_of_ae_restrict_of_subset Set.Ioc_subset_Icc_self ?_
    filter_upwards [IsAbsolutelyContinuousOn.ae_hasDerivAt hab ht' hrep,
      ae_restrict_mem measurableSet_Icc] with τ hdt hτ
    rw [((hΦ_deriv (t τ)).comp τ hdt).deriv]
    dsimp only [h]; rw [hclamp_eq (t τ) (ht_maps hτ), mul_comm]
  rw [intervalIntegral.integral_congr_ae hcongr,
    (hΦ_lip.comp_absolutelyContinuousOnInterval ht_ac).integral_deriv_eq_sub]
  simp only [Function.comp_apply, Φ, intervalIntegral.integral_same, sub_zero]
  exact intervalIntegral.integral_congr fun u hu ↦ by
    rw [Set.uIcc_of_le htab] at hu; dsimp only [h]; rw [hclamp_eq u hu]

/-- Scalar multiplication version of `ODE.intervalIntegral_comp_deriv_eq_of_continuousOn_of_ac`. -/
theorem intervalIntegral_comp_mul_deriv_eq_of_continuousOn_of_ac {t t' g : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (ht' : IntervalIntegrable t' volume a b)
    (hrep : ∀ τ ∈ Set.Icc a b, t τ = t a + ∫ σ in a..τ, t' σ)
    (ht'_nn : ∀ᵐ σ ∂(volume.restrict (Set.Icc a b)), 0 ≤ t' σ)
    (hg : ContinuousOn g (Set.Icc (t a) (t b))) :
    ∫ τ in a..b, g (t τ) * t' τ = ∫ s in t a..t b, g s := by
  simpa only [smul_eq_mul, mul_comm] using
    intervalIntegral_comp_deriv_eq_of_continuousOn_of_ac hab ht' hrep ht'_nn hg

/-- A continuous strictly monotone map `t` on `[a, b]` (`a ≤ b`) admits a continuous inverse
`σ : ℝ → ℝ` on `[t a, t b]` satisfying `σ s ∈ [a, b]` and `t (σ s) = s` on `[t a, t b]`, and
`σ (t τ) = τ` on `[a, b]`. -/
theorem exists_continuousOn_rightInverse_of_strictMonoOn {t : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (ht_cont : ContinuousOn t (Set.Icc a b)) (ht_mono : StrictMonoOn t (Set.Icc a b)) :
    ∃ σ : ℝ → ℝ, ContinuousOn σ (Set.Icc (t a) (t b)) ∧
      (∀ s ∈ Set.Icc (t a) (t b), σ s ∈ Set.Icc a b ∧ t (σ s) = s) ∧
      (∀ τ ∈ Set.Icc a b, σ (t τ) = τ) := by
  have himg : t '' Set.Icc a b = Set.Icc (t a) (t b) :=
    ht_cont.image_Icc_of_monotoneOn hab ht_mono.monotoneOn
  have htab : t a ≤ t b :=
    ht_mono.monotoneOn (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  let f : Set.Icc a b → Set.Icc (t a) (t b) :=
    fun τ ↦ ⟨t τ.1, himg ▸ Set.mem_image_of_mem t τ.2⟩
  have hf_cont : Continuous f := by
    rw [continuousOn_iff_continuous_domRestrict] at ht_cont
    exact ht_cont.subtype_mk _
  have hf_bij : Function.Bijective f := by
    refine ⟨fun τ₁ τ₂ h ↦ Subtype.ext (ht_mono.injOn τ₁.2 τ₂.2 (congrArg Subtype.val h)), ?_⟩
    rintro ⟨s, hs⟩
    rw [← himg] at hs
    obtain ⟨τ, hτ, rfl⟩ := hs
    exact ⟨⟨τ, hτ⟩, rfl⟩
  have hcomp : CompactSpace (Set.Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
  let hHomeo : Set.Icc a b ≃ₜ Set.Icc (t a) (t b) :=
    hf_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf_bij)
  let σ : ℝ → ℝ := Set.IccExtend htab fun s ↦ (hHomeo.symm s).1
  refine ⟨σ, (Continuous.Icc_extend'
    (continuous_subtype_val.comp hHomeo.symm.continuous)).continuousOn,
    fun s hs ↦ ?_, fun τ hτ ↦ ?_⟩
  · dsimp only [σ]; rw [Set.IccExtend_of_mem htab _ hs]
    exact ⟨(hHomeo.symm ⟨s, hs⟩).2, congrArg Subtype.val (hHomeo.apply_symm_apply ⟨s, hs⟩)⟩
  · have htτ : t τ ∈ Set.Icc (t a) (t b) := himg ▸ Set.mem_image_of_mem t hτ
    dsimp only [σ]; rw [Set.IccExtend_of_mem htab _ htτ]
    exact congrArg Subtype.val (hHomeo.symm_apply_apply ⟨τ, hτ⟩)

/-- **Inverse-time chain rule**: if `t` is strictly monotone on `[a, b]`, `σ` is a continuous
right-inverse of `t` on `[t a, t b]`, `τ₀ ∈ (a, b)`, `HasDerivAt t s₀ τ₀` with `0 < s₀`, and
`HasDerivAt y (s₀ • v) τ₀`, then `HasDerivAt (y ∘ σ) v (t τ₀)`. -/
theorem hasDerivAt_comp_rightInverse {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t σ : ℝ → ℝ} {y : ℝ → E} {a b τ₀ s₀ : ℝ} {v : E}
    (ht_mono : StrictMonoOn t (Set.Icc a b))
    (hσ_cont : ContinuousOn σ (Set.Icc (t a) (t b)))
    (hσ_rinv : ∀ s ∈ Set.Icc (t a) (t b), σ s ∈ Set.Icc a b ∧ t (σ s) = s)
    (hτ₀ : τ₀ ∈ Set.Ioo a b) (hs₀ : 0 < s₀)
    (ht_deriv : HasDerivAt t s₀ τ₀) (hy_deriv : HasDerivAt y (s₀ • v) τ₀) :
    HasDerivAt (y ∘ σ) v (t τ₀) := by
  have ha : a ∈ Set.Icc a b := left_mem_Icc.mpr (hτ₀.1.trans hτ₀.2).le
  have hb : b ∈ Set.Icc a b := right_mem_Icc.mpr (hτ₀.1.trans hτ₀.2).le
  have hτ₀_icc : τ₀ ∈ Set.Icc a b := Set.Ioo_subset_Icc_self hτ₀
  have htτ₀_ioo : t τ₀ ∈ Set.Ioo (t a) (t b) :=
    ⟨ht_mono ha hτ₀_icc hτ₀.1, ht_mono hτ₀_icc hb hτ₀.2⟩
  have hIcc_nhds : Set.Icc (t a) (t b) ∈ 𝓝 (t τ₀) := Icc_mem_nhds htτ₀_ioo.1 htτ₀_ioo.2
  have hσ_eq : σ (t τ₀) = τ₀ := by
    obtain ⟨hmem, heq⟩ := hσ_rinv (t τ₀) (Set.Ioo_subset_Icc_self htτ₀_ioo)
    exact ht_mono.injOn hmem hτ₀_icc heq
  have hσ_deriv : HasDerivAt σ s₀⁻¹ (t τ₀) :=
    (hσ_eq ▸ ht_deriv).of_local_left_inverse (hσ_cont.continuousAt hIcc_nhds) hs₀.ne'
      (Filter.mem_of_superset hIcc_nhds fun s hs ↦ (hσ_rinv s hs).2)
  have hcomp := (hσ_eq ▸ hy_deriv).scomp (t τ₀) hσ_deriv
  rwa [smul_smul, inv_mul_cancel₀ hs₀.ne', one_smul] at hcomp

end TimeRescaling

end ODE
