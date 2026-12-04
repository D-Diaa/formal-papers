module

public import Mathlib.Analysis.Normed.Group.Bounded
public import PaperLib.Optimization.NonlinearProgramming.ExteriorPenalty

import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity

/-!
# Coercive Exterior Penalty Attainment, Convergence, and Sharpness

Coercive existence, compact-confinement convergence, and one-dimensional exact/sharpness
benchmarks for Luenberger's exterior penalty functional
`PaperLib.Optimization.exteriorPenalty f P γ x = f x + γ * P x`, proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Coercive sublevel compactness and global minimum attainment**: quadratic-growth norm
   coercivity `PaperLib.Optimization.tendsto_cobounded_of_sq_norm_le`, compact sublevel sets
   `PaperLib.Optimization.isCompact_sublevel_of_coercive`, constrained global minimum attainment
   `PaperLib.Optimization.exists_isMinOn_feasible_of_coercive`, and penalized global minimum
   attainment `PaperLib.Optimization.exists_isMinOn_exteriorPenalty_of_coercive` on proper real
   seminormed spaces.
2. **Luenberger's Penalty Function Convergence Theorem**: cluster-point and subsequential limit
   feasibility and global optimality
   (`PaperLib.Optimization.isMinOn_of_mapClusterPt_exteriorPenalty`,
   `PaperLib.Optimization.isMinOn_of_tendsto_exteriorPenalty_subseq`,
   `PaperLib.Optimization.isMinOn_of_tendsto_exteriorPenalty_subseq_of_isClosed`,
   `PaperLib.Optimization.isMinOn_of_tendsto_exteriorPenalty_subseq_of_isClosed_domain`) and
   full-filter limits as `γ → +∞` (`PaperLib.Optimization.tendsto_exteriorPenalty_atTop`,
   `PaperLib.Optimization.tendsto_obj_atTop_of_exteriorPenalty`,
   `PaperLib.Optimization.tendsto_mul_penalty_atTop_zero`,
   `PaperLib.Optimization.tendsto_penalty_atTop_zero`) on arbitrary topological spaces under compact
   confinement, together with automatic-confinement corollaries on coercive proper seminormed spaces
   and discrete sequential `γ : ℕ → ℝ` specializations.
3. **Closed-form convex quadratic trajectory and discontinuous-objective sharpness**: explicit
   closed-form minimizers `PaperLib.Optimization.quadWitnessMinimizer γ = -2 / (2 + γ)` for
   minimizing `(x + 1) ^ 2` over `[0, ∞)` via `(1 / 2) * (min x 0) ^ 2`, and a discontinuous
   objective `PaperLib.Optimization.jumpWitnessObj` on `ℝ` with `P x = x ^ 2` whose penalized
   infimum is `0 < 1 = f 0` for every `γ > 0`.

## Main definitions

- `PaperLib.Optimization.quadWitnessObj`: model convex quadratic objective `(x + 1) ^ 2`.
- `PaperLib.Optimization.quadWitnessPenalty`: half-squared negative-part penalty
  `(1 / 2) * (min x 0) ^ 2` cutting out `[0, ∞)`.
- `PaperLib.Optimization.quadWitnessMinimizer`: closed-form penalized minimizer `-2 / (2 + γ)`.
- `PaperLib.Optimization.jumpWitnessObj`: discontinuous objective `if x = 0 then 1 else 0`.

## Main results

- **Coercivity and attainment**: `PaperLib.Optimization.tendsto_cobounded_of_sq_norm_le`,
  `PaperLib.Optimization.isCompact_sublevel_of_coercive`,
  `PaperLib.Optimization.exists_isMinOn_feasible_of_coercive`,
  `PaperLib.Optimization.exists_isMinOn_exteriorPenalty_of_coercive`.
- **Topological compact-confinement convergence**:
  `PaperLib.Optimization.isMinOn_of_mapClusterPt_exteriorPenalty`,
  `PaperLib.Optimization.isMinOn_of_tendsto_exteriorPenalty_subseq`,
  `PaperLib.Optimization.isMinOn_of_tendsto_exteriorPenalty_subseq_of_isClosed`,
  `PaperLib.Optimization.isMinOn_of_tendsto_exteriorPenalty_subseq_of_isClosed_domain`,
  `PaperLib.Optimization.tendsto_obj_atTop_of_exteriorPenalty`,
  `PaperLib.Optimization.tendsto_exteriorPenalty_atTop`,
  `PaperLib.Optimization.tendsto_mul_penalty_atTop_zero`,
  `PaperLib.Optimization.tendsto_penalty_atTop_zero`,
  `PaperLib.Optimization.tendsto_exteriorPenalty_seq`,
  `PaperLib.Optimization.tendsto_obj_seq_of_exteriorPenalty`,
  `PaperLib.Optimization.tendsto_mul_penalty_seq_zero`,
  `PaperLib.Optimization.tendsto_penalty_seq_zero`.
- **Coercive convergence corollaries**:
  `PaperLib.Optimization.exists_subseq_tendsto_isMinOn_of_coercive`,
  `PaperLib.Optimization.tendsto_exteriorPenalty_atTop_of_coercive`,
  `PaperLib.Optimization.tendsto_obj_atTop_of_exteriorPenalty_coercive`,
  `PaperLib.Optimization.tendsto_mul_penalty_atTop_zero_of_coercive`,
  `PaperLib.Optimization.tendsto_penalty_atTop_zero_of_coercive`,
  `PaperLib.Optimization.tendsto_exteriorPenalty_seq_of_coercive`,
  `PaperLib.Optimization.tendsto_obj_seq_of_exteriorPenalty_coercive`,
  `PaperLib.Optimization.tendsto_mul_penalty_seq_zero_of_coercive`,
  `PaperLib.Optimization.tendsto_penalty_seq_zero_of_coercive`.
- **Quadratic trajectory and sharpness**: `PaperLib.Optimization.quadWitnessObj_def`,
  `PaperLib.Optimization.quadWitnessObj_apply`, `PaperLib.Optimization.quadWitnessPenalty_def`,
  `PaperLib.Optimization.quadWitnessPenalty_apply`,
  `PaperLib.Optimization.quadWitnessMinimizer_def`,
  `PaperLib.Optimization.quadWitnessMinimizer_apply`,
  `PaperLib.Optimization.quadWitnessFeasible_eq_Ici`,
  `PaperLib.Optimization.isMinOn_quadWitnessObj_Ici`,
  `PaperLib.Optimization.exteriorPenalty_quadWitness_minimizer`,
  `PaperLib.Optimization.isMinOn_exteriorPenalty_quadWitness`,
  `PaperLib.Optimization.tendsto_quadWitnessMinimizer_atTop`,
  `PaperLib.Optimization.tendsto_exteriorPenalty_quadWitness_atTop`,
  `PaperLib.Optimization.jumpWitnessObj_def`, `PaperLib.Optimization.jumpWitnessObj_apply`,
  `PaperLib.Optimization.jumpWitnessObj_zero`, `PaperLib.Optimization.jumpWitnessObj_of_ne_zero`,
  `PaperLib.Optimization.exists_exteriorPenalty_jumpWitnessObj_lt`,
  `PaperLib.Optimization.isGLB_range_exteriorPenalty_jumpWitnessObj`,
  `PaperLib.Optimization.iInf_exteriorPenalty_jumpWitnessObj_eq_zero`,
  `PaperLib.Optimization.iInf_exteriorPenalty_jumpWitnessObj_ne_obj_zero`.

## References

- D. G. Luenberger, *Optimization by Vector Space Methods*, John Wiley & Sons, 1969, Section 10.11.
- J. Nocedal and S. J. Wright, *Numerical Optimization*, 2nd ed., Springer, 2006,
  doi:10.1007/978-0-387-40065-5.
- D. G. Luenberger and Y. Ye, *Linear and Nonlinear Programming*, 3rd ed., Springer, 2008,
  doi:10.1007/978-0-387-74503-9.

## Tags

nonlinear programming, exterior penalty, coercivity, attainment, subsequential convergence
-/

public section

open Filter Topology

namespace PaperLib.Optimization

/-! ### 1. Norm coercivity, compact sublevel sets, and attainment on proper spaces -/

section CoercivityCriterion

variable {X : Type*} [SeminormedAddCommGroup X]

/-- A quadratic lower bound `m + c * ‖x‖ ^ 2 ≤ f x` on `S` with `0 < c` implies norm coercivity
`Tendsto f (Bornology.cobounded X ⊓ 𝓟 S) atTop`. -/
theorem tendsto_cobounded_of_sq_norm_le {f : X → ℝ} {S : Set X} {m c : ℝ} (hc : 0 < c)
    (hf : ∀ x ∈ S, m + c * ‖x‖ ^ 2 ≤ f x) :
    Tendsto f (Bornology.cobounded X ⊓ 𝓟 S) atTop := by
  have hnorm : Tendsto (fun x : X ↦ ‖x‖) (Bornology.cobounded X ⊓ 𝓟 S) atTop :=
    tendsto_norm_cobounded_atTop.mono_left inf_le_left
  have hsq : Tendsto (fun x : X ↦ ‖x‖ ^ 2) (Bornology.cobounded X ⊓ 𝓟 S) atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hnorm
  have hquad : Tendsto (fun x : X ↦ m + c * ‖x‖ ^ 2) (Bornology.cobounded X ⊓ 𝓟 S) atTop :=
    tendsto_atTop_add_const_left _ m (hsq.const_mul_atTop hc)
  refine tendsto_atTop_mono' _ ?_ hquad
  filter_upwards [mem_inf_of_right (mem_principal_self S)] with x hx using hf x hx

end CoercivityCriterion

section Attainment

variable {X : Type*} [SeminormedAddCommGroup X] [ProperSpace X]

private lemma isClosed_sublevel {Y : Type*} [TopologicalSpace Y] {f : Y → ℝ} {S : Set Y}
    (hS : IsClosed S) (hf : ContinuousOn f S) (B : ℝ) :
    IsClosed {x ∈ S | f x ≤ B} := by
  have heq : {x ∈ S | f x ≤ B} = S ∩ f ⁻¹' Set.Iic B := rfl
  rw [heq]
  exact hf.preimage_isClosed_of_isClosed hS isClosed_Iic

/-- On a proper real seminormed space, if `S` is closed, `f` is continuous on `S`, and `f` is
norm-coercive on `S`, then every sublevel set `{x ∈ S | f x ≤ B}` is compact. -/
theorem isCompact_sublevel_of_coercive {f : X → ℝ} {S : Set X} (hS : IsClosed S)
    (hf : ContinuousOn f S) (hcoerc : Tendsto f (Bornology.cobounded X ⊓ 𝓟 S) atTop) (B : ℝ) :
    IsCompact {x ∈ S | f x ≤ B} := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_sublevel hS hf B) ?_
  rw [Bornology.isBounded_def]
  have hev : ∀ᶠ x in Bornology.cobounded X ⊓ 𝓟 S, B < f x := hcoerc.eventually_gt_atTop B
  rw [eventually_inf_principal] at hev
  filter_upwards [hev] with x hx hmem
  exact (hx hmem.1).not_ge hmem.2

/-- **Constrained minimum attainment under norm coercivity**: on a proper real seminormed space, if
`S` is closed, `f` and `P` are continuous on `S`, `f` is norm-coercive on `S`, and `{x ∈ S | P x =
0}` is nonempty, then `f` attains a global minimum on `{x ∈ S | P x = 0}`. -/
theorem exists_isMinOn_feasible_of_coercive {f P : X → ℝ} {S : Set X} (hS : IsClosed S)
    (hf : ContinuousOn f S) (hP : ContinuousOn P S)
    (hcoerc : Tendsto f (Bornology.cobounded X ⊓ 𝓟 S) atTop)
    (hfeas : ∃ x ∈ S, P x = 0) :
    ∃ x₀ ∈ {x ∈ S | P x = 0}, IsMinOn f {x ∈ S | P x = 0} x₀ := by
  rcases hfeas with ⟨x₁, hx₁S, hPx₁⟩
  let F : Set X := {x ∈ S | P x = 0}
  let K : Set X := F ∩ {x ∈ S | f x ≤ f x₁}
  have hF_closed : IsClosed F := by
    have heq : F = S ∩ P ⁻¹' {0} := rfl
    rw [heq]
    exact hP.preimage_isClosed_of_isClosed hS isClosed_singleton
  have hsub_compact : IsCompact {x ∈ S | f x ≤ f x₁} :=
    isCompact_sublevel_of_coercive hS hf hcoerc (f x₁)
  have hK_compact : IsCompact K :=
    hsub_compact.of_isClosed_subset (hF_closed.inter (isClosed_sublevel hS hf (f x₁)))
      Set.inter_subset_right
  have hx₁K : x₁ ∈ K := ⟨⟨hx₁S, hPx₁⟩, hx₁S, le_rfl⟩
  have hK_sub_S : K ⊆ S := fun _ hx ↦ hx.1.1
  obtain ⟨x₀, hx₀K, hminK⟩ := hK_compact.exists_isMinOn ⟨x₁, hx₁K⟩ (hf.mono hK_sub_S)
  refine ⟨x₀, hx₀K.1, fun y hyF ↦ ?_⟩
  by_cases hy : f y ≤ f x₁
  · exact hminK ⟨hyF, hyF.1, hy⟩
  · exact (hminK hx₁K).trans (le_of_not_ge hy)

/-- **Penalized minimum attainment under norm coercivity**: on a proper real seminormed space, if
`S` is closed and nonempty, `f` and `P` are continuous on `S` with `0 ≤ P` on `S`, `f` is
norm-coercive on `S`, and `0 ≤ γ`, then `PaperLib.Optimization.exteriorPenalty f P γ` attains a
global minimum on `S`. -/
theorem exists_isMinOn_exteriorPenalty_of_coercive {f P : X → ℝ} {S : Set X} (hS : IsClosed S)
    (hSne : S.Nonempty) (hf : ContinuousOn f S) (hP : ContinuousOn P S)
    (hP_nonneg : ∀ x ∈ S, 0 ≤ P x)
    (hcoerc : Tendsto f (Bornology.cobounded X ⊓ 𝓟 S) atTop) {γ : ℝ} (hγ : 0 ≤ γ) :
    ∃ xγ ∈ S, IsMinOn (exteriorPenalty f P γ) S xγ := by
  rcases hSne with ⟨x₁, hx₁S⟩
  let B : ℝ := exteriorPenalty f P γ x₁
  let K : Set X := {x ∈ S | f x ≤ B}
  have hK_compact : IsCompact K := isCompact_sublevel_of_coercive hS hf hcoerc B
  have hx₁K : x₁ ∈ K := by
    refine ⟨hx₁S, ?_⟩
    have hnonneg : 0 ≤ γ * P x₁ := mul_nonneg hγ (hP_nonneg x₁ hx₁S)
    simp only [B, exteriorPenalty_apply]
    linarith
  have hK_sub_S : K ⊆ S := fun _ hx ↦ hx.1
  obtain ⟨xγ, hxγK, hminK⟩ := hK_compact.exists_isMinOn ⟨x₁, hx₁K⟩
    ((continuousOn_exteriorPenalty hf hP γ).mono hK_sub_S)
  refine ⟨xγ, hxγK.1, isMinOn_iff.mpr fun y hyS ↦ ?_⟩
  by_cases hy : f y ≤ B
  · exact hminK ⟨hyS, hy⟩
  · have h1 : exteriorPenalty f P γ xγ ≤ B := hminK hx₁K
    have hnonneg : 0 ≤ γ * P y := mul_nonneg hγ (hP_nonneg y hyS)
    simp only [exteriorPenalty_apply] at h1 ⊢
    linarith

end Attainment

/-! ### 2. Luenberger's Penalty Function Convergence Theorem -/

section ConvergenceTopological

variable {X : Type*} [TopologicalSpace X] {f P : X → ℝ} {S K : Set X}

/-- Core filter-level cluster-point optimality: along any nontrivial filter `l` where `γ i → +∞`,
`x i ∈ K ⊆ S` minimizes `exteriorPenalty f P (γ i)` on `S` eventually, and `x i → xStar ∈ K`, the
limit `xStar` is feasible (`P xStar = 0`) and globally minimizes `f` on `{y ∈ S | P y = 0}`. -/
private lemma filter_limit_optimality {ι : Type*} {l : Filter ι} [NeBot l] {γ : ι → ℝ} {x : ι → X}
    {x₀ xStar : X} (hKS : K ⊆ S) (hf : ContinuousOn f K) (hP : ContinuousOn P K)
    (hP_nonneg : ∀ y ∈ S, 0 ≤ P y) (hx₀ : x₀ ∈ {y ∈ S | P y = 0})
    (hmin₀ : IsMinOn f {y ∈ S | P y = 0} x₀) (hγ : Tendsto γ l atTop)
    (hx : ∀ᶠ i in l, x i ∈ K ∧ IsMinOn (exteriorPenalty f P (γ i)) S (x i))
    (hxStar : xStar ∈ K) (htend : Tendsto x l (𝓝 xStar)) :
    P xStar = 0 ∧ f xStar = f x₀ ∧ IsMinOn f {y ∈ S | P y = 0} xStar := by
  have hxK : ∀ᶠ i in l, x i ∈ K := hx.mono fun _ hi ↦ hi.1
  have htend_within : Tendsto x l (𝓝[K] xStar) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within x htend hxK
  have hf_lim : Tendsto (fun i ↦ f (x i)) l (𝓝 (f xStar)) :=
    (hf xStar hxStar).tendsto.comp htend_within
  have hP_lim : Tendsto (fun i ↦ P (x i)) l (𝓝 (P xStar)) :=
    (hP xStar hxStar).tendsto.comp htend_within
  have hγ_pos : ∀ᶠ i in l, 0 < γ i := hγ.eventually_gt_atTop 0
  have hP_upper_ev : ∀ᶠ i in l, P (x i) ≤ (f x₀ - f (x i)) * (γ i)⁻¹ := by
    filter_upwards [hx, hγ_pos] with i hi hi_pos
    have hdiv := penalty_le_div_of_isMinOn_exteriorPenalty hi_pos hi.2 le_rfl hx₀.1 hx₀.2
    rwa [div_eq_mul_inv] at hdiv
  have hrhs_lim : Tendsto (fun i ↦ (f x₀ - f (x i)) * (γ i)⁻¹) l (𝓝 0) := by
    simpa using (tendsto_const_nhds.sub hf_lim).mul (tendsto_inv_atTop_zero.comp hγ)
  have hP_le_zero : P xStar ≤ 0 := le_of_tendsto_of_tendsto hP_lim hrhs_lim hP_upper_ev
  have hP_ge_zero : 0 ≤ P xStar := hP_nonneg xStar (hKS hxStar)
  have hP_zero : P xStar = 0 := le_antisymm hP_le_zero hP_ge_zero
  have hxStar_feas : xStar ∈ {y ∈ S | P y = 0} := ⟨hKS hxStar, hP_zero⟩
  have hf_ge : f x₀ ≤ f xStar := hmin₀ hxStar_feas
  have hf_le_ev : ∀ᶠ i in l, f (x i) ≤ f x₀ := by
    filter_upwards [hx, hγ_pos] with i hi hi_pos
    exact obj_le_of_isMinOn_exteriorPenalty hi_pos.le hi.2 (hP_nonneg _ (hKS hi.1)) hx₀.1 hx₀.2
  have hf_le : f xStar ≤ f x₀ := le_of_tendsto hf_lim hf_le_ev
  have hf_eq : f xStar = f x₀ := le_antisymm hf_le hf_ge
  exact ⟨hP_zero, hf_eq, fun y hy ↦ hf_eq.le.trans (hmin₀ hy)⟩

/-- Core filter-level convergence of `f (x i)`, `exteriorPenalty f P (γ i) (x i)`,
`γ i * P (x i)`, and `P (x i)` when `K ⊆ S` is compact. -/
private lemma filter_tendsto_all {ι : Type*} {l : Filter ι} {γ : ι → ℝ} {x : ι → X} {x₀ : X}
    (hK : IsCompact K) (hKS : K ⊆ S) (hf : ContinuousOn f K) (hP : ContinuousOn P K)
    (hP_nonneg : ∀ y ∈ S, 0 ≤ P y) (hx₀ : x₀ ∈ {y ∈ S | P y = 0})
    (hmin₀ : IsMinOn f {y ∈ S | P y = 0} x₀) (hγ : Tendsto γ l atTop)
    (hx : ∀ᶠ i in l, x i ∈ K ∧ IsMinOn (exteriorPenalty f P (γ i)) S (x i)) :
    Tendsto (fun i ↦ f (x i)) l (𝓝 (f x₀)) ∧
      Tendsto (fun i ↦ exteriorPenalty f P (γ i) (x i)) l (𝓝 (f x₀)) ∧
      Tendsto (fun i ↦ γ i * P (x i)) l (𝓝 0) ∧
      Tendsto (fun i ↦ P (x i)) l (𝓝 0) := by
  have hf_tend : Tendsto (fun i ↦ f (x i)) l (𝓝 (f x₀)) := by
    rw [tendsto_iff_ultrafilter]
    intro U hU
    have hxU : ∀ᶠ i in (U : Filter ι), x i ∈ K ∧ IsMinOn (exteriorPenalty f P (γ i)) S (x i) :=
      hU hx
    have hKU : K ∈ U.map x := hxU.mono fun _ hi ↦ hi.1
    obtain ⟨xStar, hxStarK, hxStar_lim⟩ := hK.ultrafilter_le_nhds' (U.map x) hKU
    have hopt := filter_limit_optimality hKS hf hP hP_nonneg hx₀ hmin₀ (hγ.mono_left hU) hxU
      hxStarK hxStar_lim
    have htend_within : Tendsto x (U : Filter ι) (𝓝[K] xStar) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within x hxStar_lim
        (hxU.mono fun _ hi ↦ hi.1)
    have hf_U : Tendsto (fun i ↦ f (x i)) (U : Filter ι) (𝓝 (f xStar)) :=
      (hf xStar hxStarK).tendsto.comp htend_within
    rwa [hopt.2.1] at hf_U
  have hγ_pos : ∀ᶠ i in l, 0 < γ i := hγ.eventually_gt_atTop 0
  have hQ_tend : Tendsto (fun i ↦ exteriorPenalty f P (γ i) (x i)) l (𝓝 (f x₀)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hf_tend tendsto_const_nhds ?_ ?_
    · filter_upwards [hx, hγ_pos] with i hi hi_pos
      have hnonneg : 0 ≤ γ i * P (x i) := mul_nonneg hi_pos.le (hP_nonneg _ (hKS hi.1))
      simp only [exteriorPenalty_apply]
      linarith
    · filter_upwards [hx] with i hi
      exact exteriorPenalty_le_obj_of_feasible hi.2 hx₀.1 hx₀.2
  have hmul_tend : Tendsto (fun i ↦ γ i * P (x i)) l (𝓝 0) := by
    have hsub : Tendsto (fun i ↦ exteriorPenalty f P (γ i) (x i) - f (x i)) l
        (𝓝 (f x₀ - f x₀)) := hQ_tend.sub hf_tend
    simpa [exteriorPenalty_apply, sub_self] using hsub
  have hP_tend : Tendsto (fun i ↦ P (x i)) l (𝓝 0) := by
    have hprod : Tendsto (fun i ↦ (γ i)⁻¹ * (γ i * P (x i))) l (𝓝 (0 * 0)) :=
      (tendsto_inv_atTop_zero.comp hγ).mul hmul_tend
    rw [mul_zero] at hprod
    refine hprod.congr' ?_
    filter_upwards [hγ_pos] with i hi_pos
    exact inv_mul_cancel_left₀ hi_pos.ne' (P (x i))
  exact ⟨hf_tend, hQ_tend, hmul_tend, hP_tend⟩

/-- **Cluster-point feasibility and optimality**: if `x γ` eventually lies in `K ⊆ S` and minimizes
`exteriorPenalty f P γ` on `S`, then every cluster point `xStar ∈ K` of `x` as `γ → +∞` satisfies
`P xStar = 0`, `f xStar = f x₀`, and globally minimizes `f` on `{y ∈ S | P y = 0}`. -/
theorem isMinOn_of_mapClusterPt_exteriorPenalty {x : ℝ → X} {x₀ xStar : X} (hKS : K ⊆ S)
    (hf : ContinuousOn f K) (hP : ContinuousOn P K) (hP_nonneg : ∀ y ∈ S, 0 ≤ P y)
    (hx₀ : x₀ ∈ {y ∈ S | P y = 0}) (hmin₀ : IsMinOn f {y ∈ S | P y = 0} x₀)
    (hx : ∀ᶠ γ in atTop, x γ ∈ K ∧ IsMinOn (exteriorPenalty f P γ) S (x γ))
    (hxStar : xStar ∈ K) (hcl : MapClusterPt xStar atTop x) :
    P xStar = 0 ∧ f xStar = f x₀ ∧ IsMinOn f {y ∈ S | P y = 0} xStar := by
  rw [MapClusterPt, ClusterPt, ← Filter.push_pull', map_neBot_iff] at hcl
  exact filter_limit_optimality hKS hf hP hP_nonneg hx₀ hmin₀
    (tendsto_id.mono_left inf_le_right) (hx.filter_mono inf_le_right) hxStar
    (tendsto_comap.mono_left inf_le_left)

private lemma eventually_mem_sublevel_of_isMinOn {Y ι : Type*} {f' P' : Y → ℝ} {S' : Set Y}
    {l : Filter ι} {γ : ι → ℝ} {x : ι → Y} {x₀ : Y} (hP_nonneg : ∀ y ∈ S', 0 ≤ P' y)
    (hx₀ : x₀ ∈ {y ∈ S' | P' y = 0}) (hγ : Tendsto γ l atTop)
    (hx : ∀ᶠ i in l, x i ∈ S' ∧ IsMinOn (exteriorPenalty f' P' (γ i)) S' (x i)) :
    ∀ᶠ i in l, x i ∈ {y ∈ S' | f' y ≤ f' x₀} ∧ IsMinOn (exteriorPenalty f' P' (γ i)) S' (x i) := by
  filter_upwards [hx, hγ.eventually_ge_atTop 0] with i hi hi_nonneg
  exact ⟨⟨hi.1, obj_le_of_isMinOn_exteriorPenalty hi_nonneg hi.2 (hP_nonneg _ hi.1) hx₀.1 hx₀.2⟩,
    hi.2⟩

/-- **Subsequential limit feasibility and optimality**: if `u : ℕ → ℝ` tends to `+∞` and
`x ∘ u` converges to `xStar ∈ K`, where `x γ` eventually lies in `K ⊆ S` and minimizes
`exteriorPenalty f P γ` on `S`, then `P xStar = 0`, `f xStar = f x₀`, and `xStar` globally
minimizes `f` on `{y ∈ S | P y = 0}`. -/
theorem isMinOn_of_tendsto_exteriorPenalty_subseq {x : ℝ → X} {u : ℕ → ℝ} {x₀ xStar : X}
    (hKS : K ⊆ S) (hf : ContinuousOn f K) (hP : ContinuousOn P K)
    (hP_nonneg : ∀ y ∈ S, 0 ≤ P y) (hx₀ : x₀ ∈ {y ∈ S | P y = 0})
    (hmin₀ : IsMinOn f {y ∈ S | P y = 0} x₀)
    (hx : ∀ᶠ γ in atTop, x γ ∈ K ∧ IsMinOn (exteriorPenalty f P γ) S (x γ))
    (hu : Tendsto u atTop atTop) (hxStar : xStar ∈ K) (htend : Tendsto (x ∘ u) atTop (𝓝 xStar)) :
    P xStar = 0 ∧ f xStar = f x₀ ∧ IsMinOn f {y ∈ S | P y = 0} xStar :=
  filter_limit_optimality hKS hf hP hP_nonneg hx₀ hmin₀ hu (hu.eventually hx) hxStar htend

/-- When `K ⊆ S` is closed (for example when `X` is Hausdorff and `K` is compact), any limit
`xStar` of `x ∘ u` with `u → +∞` automatically belongs to `K`, satisfies `P xStar = 0` and
`f xStar = f x₀`, and globally minimizes `f` on `{y ∈ S | P y = 0}`. -/
theorem isMinOn_of_tendsto_exteriorPenalty_subseq_of_isClosed {x : ℝ → X} {u : ℕ → ℝ}
    {x₀ xStar : X} (hK_closed : IsClosed K) (hKS : K ⊆ S) (hf : ContinuousOn f K)
    (hP : ContinuousOn P K) (hP_nonneg : ∀ y ∈ S, 0 ≤ P y) (hx₀ : x₀ ∈ {y ∈ S | P y = 0})
    (hmin₀ : IsMinOn f {y ∈ S | P y = 0} x₀)
    (hx : ∀ᶠ γ in atTop, x γ ∈ K ∧ IsMinOn (exteriorPenalty f P γ) S (x γ))
    (hu : Tendsto u atTop atTop) (htend : Tendsto (x ∘ u) atTop (𝓝 xStar)) :
    xStar ∈ K ∧ P xStar = 0 ∧ f xStar = f x₀ ∧ IsMinOn f {y ∈ S | P y = 0} xStar := by
  have hxStar : xStar ∈ K :=
    hK_closed.mem_of_tendsto htend ((hu.eventually hx).mono fun _ hk ↦ hk.1)
  exact ⟨hxStar, isMinOn_of_tendsto_exteriorPenalty_subseq hKS hf hP hP_nonneg hx₀ hmin₀ hx hu
    hxStar htend⟩

/-- On any topological space where `S` is closed and `f, P` are continuous on `S` with `0 ≤ P` on
`S`, every subsequential limit `xStar` of penalized minimizers `x (u k)` as `u k → +∞` lies in `S`,
satisfies `P xStar = 0` and `f xStar = f x₀`, and globally minimizes `f` on `{y ∈ S | P y = 0}`. -/
theorem isMinOn_of_tendsto_exteriorPenalty_subseq_of_isClosed_domain {x : ℝ → X} {u : ℕ → ℝ}
    {x₀ xStar : X} (hS : IsClosed S) (hf : ContinuousOn f S) (hP : ContinuousOn P S)
    (hP_nonneg : ∀ y ∈ S, 0 ≤ P y) (hx₀ : x₀ ∈ {y ∈ S | P y = 0})
    (hmin₀ : IsMinOn f {y ∈ S | P y = 0} x₀)
    (hx : ∀ᶠ γ in atTop, x γ ∈ S ∧ IsMinOn (exteriorPenalty f P γ) S (x γ))
    (hu : Tendsto u atTop atTop) (htend : Tendsto (x ∘ u) atTop (𝓝 xStar)) :
    xStar ∈ S ∧ P xStar = 0 ∧ f xStar = f x₀ ∧ IsMinOn f {y ∈ S | P y = 0} xStar := by
  have hK_sub : {y ∈ S | f y ≤ f x₀} ⊆ S := fun _ hy ↦ hy.1
  have h := isMinOn_of_tendsto_exteriorPenalty_subseq_of_isClosed (isClosed_sublevel hS hf (f x₀))
    hK_sub (hf.mono hK_sub) (hP.mono hK_sub) hP_nonneg hx₀ hmin₀
    (eventually_mem_sublevel_of_isMinOn hP_nonneg hx₀ tendsto_id hx) hu htend
  exact ⟨h.1.1, h.2⟩

/-- **Luenberger's Penalty Convergence Theorem (objective value)**: under eventual confinement to a
compact subset `K ⊆ S`, `f (x γ)` converges to the constrained optimal value `f x₀` as `γ → +∞`. -/
theorem tendsto_obj_atTop_of_exteriorPenalty {x : ℝ → X} {x₀ : X} (hK : IsCompact K)
    (hKS : K ⊆ S) (hf : ContinuousOn f K) (hP : ContinuousOn P K) (hP_nonneg : ∀ y ∈ S, 0 ≤ P y)
    (hx₀ : x₀ ∈ {y ∈ S | P y = 0}) (hmin₀ : IsMinOn f {y ∈ S | P y = 0} x₀)
    (hx : ∀ᶠ γ in atTop, x γ ∈ K ∧ IsMinOn (exteriorPenalty f P γ) S (x γ)) :
    Tendsto (fun γ ↦ f (x γ)) atTop (𝓝 (f x₀)) :=
  (filter_tendsto_all hK hKS hf hP hP_nonneg hx₀ hmin₀ tendsto_id hx).1

/-- **Luenberger's Penalty Convergence Theorem (penalized value)**: under eventual confinement to a
compact subset `K ⊆ S`, `exteriorPenalty f P γ (x γ)` converges to `f x₀` as `γ → +∞`. -/
theorem tendsto_exteriorPenalty_atTop {x : ℝ → X} {x₀ : X} (hK : IsCompact K) (hKS : K ⊆ S)
    (hf : ContinuousOn f K) (hP : ContinuousOn P K) (hP_nonneg : ∀ y ∈ S, 0 ≤ P y)
    (hx₀ : x₀ ∈ {y ∈ S | P y = 0}) (hmin₀ : IsMinOn f {y ∈ S | P y = 0} x₀)
    (hx : ∀ᶠ γ in atTop, x γ ∈ K ∧ IsMinOn (exteriorPenalty f P γ) S (x γ)) :
    Tendsto (fun γ ↦ exteriorPenalty f P γ (x γ)) atTop (𝓝 (f x₀)) :=
  (filter_tendsto_all hK hKS hf hP hP_nonneg hx₀ hmin₀ tendsto_id hx).2.1

/-- **Luenberger's Penalty Convergence Theorem (scaled penalty term)**: under eventual confinement
to a compact subset `K ⊆ S`, the penalty energy `γ * P (x γ)` converges to `0` as `γ → +∞`. -/
theorem tendsto_mul_penalty_atTop_zero {x : ℝ → X} {x₀ : X} (hK : IsCompact K) (hKS : K ⊆ S)
    (hf : ContinuousOn f K) (hP : ContinuousOn P K) (hP_nonneg : ∀ y ∈ S, 0 ≤ P y)
    (hx₀ : x₀ ∈ {y ∈ S | P y = 0}) (hmin₀ : IsMinOn f {y ∈ S | P y = 0} x₀)
    (hx : ∀ᶠ γ in atTop, x γ ∈ K ∧ IsMinOn (exteriorPenalty f P γ) S (x γ)) :
    Tendsto (fun γ ↦ γ * P (x γ)) atTop (𝓝 0) :=
  (filter_tendsto_all hK hKS hf hP hP_nonneg hx₀ hmin₀ tendsto_id hx).2.2.1

/-- **Luenberger's Penalty Convergence Theorem (constraint violation)**: under eventual confinement
to a compact subset `K ⊆ S`, the constraint violation `P (x γ)` converges to `0` as `γ → +∞`. -/
theorem tendsto_penalty_atTop_zero {x : ℝ → X} {x₀ : X} (hK : IsCompact K) (hKS : K ⊆ S)
    (hf : ContinuousOn f K) (hP : ContinuousOn P K) (hP_nonneg : ∀ y ∈ S, 0 ≤ P y)
    (hx₀ : x₀ ∈ {y ∈ S | P y = 0}) (hmin₀ : IsMinOn f {y ∈ S | P y = 0} x₀)
    (hx : ∀ᶠ γ in atTop, x γ ∈ K ∧ IsMinOn (exteriorPenalty f P γ) S (x γ)) :
    Tendsto (fun γ ↦ P (x γ)) atTop (𝓝 0) :=
  (filter_tendsto_all hK hKS hf hP hP_nonneg hx₀ hmin₀ tendsto_id hx).2.2.2

/-- Discrete sequential version of `PaperLib.Optimization.tendsto_exteriorPenalty_atTop` along
`γ : ℕ → ℝ` with `Tendsto γ atTop atTop` under eventual confinement to a compact subset `K ⊆ S`. -/
theorem tendsto_exteriorPenalty_seq {γ : ℕ → ℝ} {x : ℕ → X} {x₀ : X} (hK : IsCompact K)
    (hKS : K ⊆ S) (hf : ContinuousOn f K) (hP : ContinuousOn P K) (hP_nonneg : ∀ y ∈ S, 0 ≤ P y)
    (hx₀ : x₀ ∈ {y ∈ S | P y = 0}) (hmin₀ : IsMinOn f {y ∈ S | P y = 0} x₀)
    (hγ : Tendsto γ atTop atTop)
    (hx : ∀ᶠ k in atTop, x k ∈ K ∧ IsMinOn (exteriorPenalty f P (γ k)) S (x k)) :
    Tendsto (fun k ↦ exteriorPenalty f P (γ k) (x k)) atTop (𝓝 (f x₀)) :=
  (filter_tendsto_all hK hKS hf hP hP_nonneg hx₀ hmin₀ hγ hx).2.1

/-- Discrete sequential version of `PaperLib.Optimization.tendsto_obj_atTop_of_exteriorPenalty`
along `γ : ℕ → ℝ` with `Tendsto γ atTop atTop` under eventual confinement to a compact subset
`K ⊆ S`. -/
theorem tendsto_obj_seq_of_exteriorPenalty {γ : ℕ → ℝ} {x : ℕ → X} {x₀ : X} (hK : IsCompact K)
    (hKS : K ⊆ S) (hf : ContinuousOn f K) (hP : ContinuousOn P K) (hP_nonneg : ∀ y ∈ S, 0 ≤ P y)
    (hx₀ : x₀ ∈ {y ∈ S | P y = 0}) (hmin₀ : IsMinOn f {y ∈ S | P y = 0} x₀)
    (hγ : Tendsto γ atTop atTop)
    (hx : ∀ᶠ k in atTop, x k ∈ K ∧ IsMinOn (exteriorPenalty f P (γ k)) S (x k)) :
    Tendsto (fun k ↦ f (x k)) atTop (𝓝 (f x₀)) :=
  (filter_tendsto_all hK hKS hf hP hP_nonneg hx₀ hmin₀ hγ hx).1

/-- Discrete sequential version of `PaperLib.Optimization.tendsto_mul_penalty_atTop_zero` along
`γ : ℕ → ℝ` with `Tendsto γ atTop atTop` under eventual confinement to a compact subset `K ⊆ S`. -/
theorem tendsto_mul_penalty_seq_zero {γ : ℕ → ℝ} {x : ℕ → X} {x₀ : X} (hK : IsCompact K)
    (hKS : K ⊆ S) (hf : ContinuousOn f K) (hP : ContinuousOn P K) (hP_nonneg : ∀ y ∈ S, 0 ≤ P y)
    (hx₀ : x₀ ∈ {y ∈ S | P y = 0}) (hmin₀ : IsMinOn f {y ∈ S | P y = 0} x₀)
    (hγ : Tendsto γ atTop atTop)
    (hx : ∀ᶠ k in atTop, x k ∈ K ∧ IsMinOn (exteriorPenalty f P (γ k)) S (x k)) :
    Tendsto (fun k ↦ γ k * P (x k)) atTop (𝓝 0) :=
  (filter_tendsto_all hK hKS hf hP hP_nonneg hx₀ hmin₀ hγ hx).2.2.1

/-- Discrete sequential version of `PaperLib.Optimization.tendsto_penalty_atTop_zero` along
`γ : ℕ → ℝ` with `Tendsto γ atTop atTop` under eventual confinement to a compact subset `K ⊆ S`. -/
theorem tendsto_penalty_seq_zero {γ : ℕ → ℝ} {x : ℕ → X} {x₀ : X} (hK : IsCompact K)
    (hKS : K ⊆ S) (hf : ContinuousOn f K) (hP : ContinuousOn P K) (hP_nonneg : ∀ y ∈ S, 0 ≤ P y)
    (hx₀ : x₀ ∈ {y ∈ S | P y = 0}) (hmin₀ : IsMinOn f {y ∈ S | P y = 0} x₀)
    (hγ : Tendsto γ atTop atTop)
    (hx : ∀ᶠ k in atTop, x k ∈ K ∧ IsMinOn (exteriorPenalty f P (γ k)) S (x k)) :
    Tendsto (fun k ↦ P (x k)) atTop (𝓝 0) :=
  (filter_tendsto_all hK hKS hf hP hP_nonneg hx₀ hmin₀ hγ hx).2.2.2

end ConvergenceTopological

/-! ### 3. Coercive convergence corollaries -/

section ConvergenceCoercive

variable {X : Type*} [SeminormedAddCommGroup X] [ProperSpace X] {f P : X → ℝ} {S : Set X}

/-- **Bolzano–Weierstrass subsequence extraction under norm coercivity**: on a proper real
seminormed space with `S` closed, `f, P` continuous on `S`, `0 ≤ P` on `S`, and `f` norm-coercive
on `S`, for every sequence `u : ℕ → ℝ` tending to `+∞` there exist a strictly increasing index
map `φ : ℕ → ℕ` and a point `xStar ∈ {y ∈ S | P y = 0}` such that `x (u (φ k)) → xStar`,
`f xStar = f x₀`, and `xStar` globally minimizes `f` on `{y ∈ S | P y = 0}`. -/
theorem exists_subseq_tendsto_isMinOn_of_coercive {x : ℝ → X} {u : ℕ → ℝ} {x₀ : X}
    (hS : IsClosed S) (hf : ContinuousOn f S) (hP : ContinuousOn P S)
    (hP_nonneg : ∀ y ∈ S, 0 ≤ P y) (hcoerc : Tendsto f (Bornology.cobounded X ⊓ 𝓟 S) atTop)
    (hx₀ : x₀ ∈ {y ∈ S | P y = 0}) (hmin₀ : IsMinOn f {y ∈ S | P y = 0} x₀)
    (hx : ∀ᶠ γ in atTop, x γ ∈ S ∧ IsMinOn (exteriorPenalty f P γ) S (x γ))
    (hu : Tendsto u atTop atTop) :
    ∃ xStar ∈ {y ∈ S | P y = 0}, f xStar = f x₀ ∧ IsMinOn f {y ∈ S | P y = 0} xStar ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun k ↦ x (u (φ k))) atTop (𝓝 xStar) := by
  let K : Set X := {y ∈ S | f y ≤ f x₀}
  have hK_compact : IsCompact K := isCompact_sublevel_of_coercive hS hf hcoerc (f x₀)
  have hK_sub : K ⊆ S := fun _ hy ↦ hy.1
  have hev : ∀ᶠ k in atTop, x (u k) ∈ K :=
    ((hu.eventually (eventually_mem_sublevel_of_isMinOn hP_nonneg hx₀ tendsto_id hx)).mono
      fun _ hk ↦ hk.1)
  obtain ⟨xStar, hxStarK, φ, hφ_mono, hφ_tend⟩ := hK_compact.tendsto_subseq' hev.frequently
  have huφ : Tendsto (u ∘ φ) atTop atTop := hu.comp hφ_mono.tendsto_atTop
  have hopt := isMinOn_of_tendsto_exteriorPenalty_subseq hK_sub (hf.mono hK_sub) (hP.mono hK_sub)
    hP_nonneg hx₀ hmin₀ (eventually_mem_sublevel_of_isMinOn hP_nonneg hx₀ tendsto_id hx) huφ
    hxStarK hφ_tend
  exact ⟨xStar, ⟨hxStarK.1, hopt.1⟩, hopt.2.1, hopt.2.2, φ, hφ_mono, hφ_tend⟩

/-- Coercive proper-space corollary of `PaperLib.Optimization.tendsto_exteriorPenalty_atTop`:
penalized minimum values converge to `f x₀` as `γ → +∞`. -/
theorem tendsto_exteriorPenalty_atTop_of_coercive {x : ℝ → X} {x₀ : X} (hS : IsClosed S)
    (hf : ContinuousOn f S) (hP : ContinuousOn P S) (hP_nonneg : ∀ y ∈ S, 0 ≤ P y)
    (hcoerc : Tendsto f (Bornology.cobounded X ⊓ 𝓟 S) atTop) (hx₀ : x₀ ∈ {y ∈ S | P y = 0})
    (hmin₀ : IsMinOn f {y ∈ S | P y = 0} x₀)
    (hx : ∀ᶠ γ in atTop, x γ ∈ S ∧ IsMinOn (exteriorPenalty f P γ) S (x γ)) :
    Tendsto (fun γ ↦ exteriorPenalty f P γ (x γ)) atTop (𝓝 (f x₀)) := by
  have hK_sub : {y ∈ S | f y ≤ f x₀} ⊆ S := fun _ hy ↦ hy.1
  exact tendsto_exteriorPenalty_atTop (isCompact_sublevel_of_coercive hS hf hcoerc (f x₀))
    hK_sub (hf.mono hK_sub) (hP.mono hK_sub) hP_nonneg hx₀ hmin₀
    (eventually_mem_sublevel_of_isMinOn hP_nonneg hx₀ tendsto_id hx)

/-- Coercive proper-space corollary of
`PaperLib.Optimization.tendsto_obj_atTop_of_exteriorPenalty`: objective values `f (x γ)` converge
to `f x₀` as `γ → +∞`. -/
theorem tendsto_obj_atTop_of_exteriorPenalty_coercive {x : ℝ → X} {x₀ : X} (hS : IsClosed S)
    (hf : ContinuousOn f S) (hP : ContinuousOn P S) (hP_nonneg : ∀ y ∈ S, 0 ≤ P y)
    (hcoerc : Tendsto f (Bornology.cobounded X ⊓ 𝓟 S) atTop) (hx₀ : x₀ ∈ {y ∈ S | P y = 0})
    (hmin₀ : IsMinOn f {y ∈ S | P y = 0} x₀)
    (hx : ∀ᶠ γ in atTop, x γ ∈ S ∧ IsMinOn (exteriorPenalty f P γ) S (x γ)) :
    Tendsto (fun γ ↦ f (x γ)) atTop (𝓝 (f x₀)) := by
  have hK_sub : {y ∈ S | f y ≤ f x₀} ⊆ S := fun _ hy ↦ hy.1
  exact tendsto_obj_atTop_of_exteriorPenalty (isCompact_sublevel_of_coercive hS hf hcoerc (f x₀))
    hK_sub (hf.mono hK_sub) (hP.mono hK_sub) hP_nonneg hx₀ hmin₀
    (eventually_mem_sublevel_of_isMinOn hP_nonneg hx₀ tendsto_id hx)

/-- Coercive proper-space corollary of `PaperLib.Optimization.tendsto_mul_penalty_atTop_zero`:
scaled penalty terms `γ * P (x γ)` converge to `0` as `γ → +∞`. -/
theorem tendsto_mul_penalty_atTop_zero_of_coercive {x : ℝ → X} {x₀ : X} (hS : IsClosed S)
    (hf : ContinuousOn f S) (hP : ContinuousOn P S) (hP_nonneg : ∀ y ∈ S, 0 ≤ P y)
    (hcoerc : Tendsto f (Bornology.cobounded X ⊓ 𝓟 S) atTop) (hx₀ : x₀ ∈ {y ∈ S | P y = 0})
    (hmin₀ : IsMinOn f {y ∈ S | P y = 0} x₀)
    (hx : ∀ᶠ γ in atTop, x γ ∈ S ∧ IsMinOn (exteriorPenalty f P γ) S (x γ)) :
    Tendsto (fun γ ↦ γ * P (x γ)) atTop (𝓝 0) := by
  have hK_sub : {y ∈ S | f y ≤ f x₀} ⊆ S := fun _ hy ↦ hy.1
  exact tendsto_mul_penalty_atTop_zero (isCompact_sublevel_of_coercive hS hf hcoerc (f x₀))
    hK_sub (hf.mono hK_sub) (hP.mono hK_sub) hP_nonneg hx₀ hmin₀
    (eventually_mem_sublevel_of_isMinOn hP_nonneg hx₀ tendsto_id hx)

/-- Coercive proper-space corollary of `PaperLib.Optimization.tendsto_penalty_atTop_zero`:
constraint violations `P (x γ)` converge to `0` as `γ → +∞`. -/
theorem tendsto_penalty_atTop_zero_of_coercive {x : ℝ → X} {x₀ : X} (hS : IsClosed S)
    (hf : ContinuousOn f S) (hP : ContinuousOn P S) (hP_nonneg : ∀ y ∈ S, 0 ≤ P y)
    (hcoerc : Tendsto f (Bornology.cobounded X ⊓ 𝓟 S) atTop) (hx₀ : x₀ ∈ {y ∈ S | P y = 0})
    (hmin₀ : IsMinOn f {y ∈ S | P y = 0} x₀)
    (hx : ∀ᶠ γ in atTop, x γ ∈ S ∧ IsMinOn (exteriorPenalty f P γ) S (x γ)) :
    Tendsto (fun γ ↦ P (x γ)) atTop (𝓝 0) := by
  have hK_sub : {y ∈ S | f y ≤ f x₀} ⊆ S := fun _ hy ↦ hy.1
  exact tendsto_penalty_atTop_zero (isCompact_sublevel_of_coercive hS hf hcoerc (f x₀))
    hK_sub (hf.mono hK_sub) (hP.mono hK_sub) hP_nonneg hx₀ hmin₀
    (eventually_mem_sublevel_of_isMinOn hP_nonneg hx₀ tendsto_id hx)

/-- Sequential coercive corollary: along any sequence `γ : ℕ → ℝ` tending to `+∞`, the penalized
minimum values `exteriorPenalty f P (γ k) (x k)` converge to `f x₀`. -/
theorem tendsto_exteriorPenalty_seq_of_coercive {γ : ℕ → ℝ} {x : ℕ → X} {x₀ : X} (hS : IsClosed S)
    (hf : ContinuousOn f S) (hP : ContinuousOn P S) (hP_nonneg : ∀ y ∈ S, 0 ≤ P y)
    (hcoerc : Tendsto f (Bornology.cobounded X ⊓ 𝓟 S) atTop) (hx₀ : x₀ ∈ {y ∈ S | P y = 0})
    (hmin₀ : IsMinOn f {y ∈ S | P y = 0} x₀) (hγ : Tendsto γ atTop atTop)
    (hx : ∀ᶠ k in atTop, x k ∈ S ∧ IsMinOn (exteriorPenalty f P (γ k)) S (x k)) :
    Tendsto (fun k ↦ exteriorPenalty f P (γ k) (x k)) atTop (𝓝 (f x₀)) := by
  have hK_sub : {y ∈ S | f y ≤ f x₀} ⊆ S := fun _ hy ↦ hy.1
  exact tendsto_exteriorPenalty_seq (isCompact_sublevel_of_coercive hS hf hcoerc (f x₀))
    hK_sub (hf.mono hK_sub) (hP.mono hK_sub) hP_nonneg hx₀ hmin₀ hγ
    (eventually_mem_sublevel_of_isMinOn hP_nonneg hx₀ hγ hx)

/-- Sequential coercive corollary: along any sequence `γ : ℕ → ℝ` tending to `+∞`, the objective
values `f (x k)` converge to `f x₀`. -/
theorem tendsto_obj_seq_of_exteriorPenalty_coercive {γ : ℕ → ℝ} {x : ℕ → X} {x₀ : X}
    (hS : IsClosed S) (hf : ContinuousOn f S) (hP : ContinuousOn P S)
    (hP_nonneg : ∀ y ∈ S, 0 ≤ P y) (hcoerc : Tendsto f (Bornology.cobounded X ⊓ 𝓟 S) atTop)
    (hx₀ : x₀ ∈ {y ∈ S | P y = 0}) (hmin₀ : IsMinOn f {y ∈ S | P y = 0} x₀)
    (hγ : Tendsto γ atTop atTop)
    (hx : ∀ᶠ k in atTop, x k ∈ S ∧ IsMinOn (exteriorPenalty f P (γ k)) S (x k)) :
    Tendsto (fun k ↦ f (x k)) atTop (𝓝 (f x₀)) := by
  have hK_sub : {y ∈ S | f y ≤ f x₀} ⊆ S := fun _ hy ↦ hy.1
  exact tendsto_obj_seq_of_exteriorPenalty (isCompact_sublevel_of_coercive hS hf hcoerc (f x₀))
    hK_sub (hf.mono hK_sub) (hP.mono hK_sub) hP_nonneg hx₀ hmin₀ hγ
    (eventually_mem_sublevel_of_isMinOn hP_nonneg hx₀ hγ hx)

/-- Sequential coercive corollary: along any sequence `γ : ℕ → ℝ` tending to `+∞`, the scaled
penalty terms `γ k * P (x k)` converge to `0`. -/
theorem tendsto_mul_penalty_seq_zero_of_coercive {γ : ℕ → ℝ} {x : ℕ → X} {x₀ : X}
    (hS : IsClosed S) (hf : ContinuousOn f S) (hP : ContinuousOn P S)
    (hP_nonneg : ∀ y ∈ S, 0 ≤ P y) (hcoerc : Tendsto f (Bornology.cobounded X ⊓ 𝓟 S) atTop)
    (hx₀ : x₀ ∈ {y ∈ S | P y = 0}) (hmin₀ : IsMinOn f {y ∈ S | P y = 0} x₀)
    (hγ : Tendsto γ atTop atTop)
    (hx : ∀ᶠ k in atTop, x k ∈ S ∧ IsMinOn (exteriorPenalty f P (γ k)) S (x k)) :
    Tendsto (fun k ↦ γ k * P (x k)) atTop (𝓝 0) := by
  have hK_sub : {y ∈ S | f y ≤ f x₀} ⊆ S := fun _ hy ↦ hy.1
  exact tendsto_mul_penalty_seq_zero (isCompact_sublevel_of_coercive hS hf hcoerc (f x₀))
    hK_sub (hf.mono hK_sub) (hP.mono hK_sub) hP_nonneg hx₀ hmin₀ hγ
    (eventually_mem_sublevel_of_isMinOn hP_nonneg hx₀ hγ hx)

/-- Sequential coercive corollary: along any sequence `γ : ℕ → ℝ` tending to `+∞`, the constraint
violations `P (x k)` converge to `0`. -/
theorem tendsto_penalty_seq_zero_of_coercive {γ : ℕ → ℝ} {x : ℕ → X} {x₀ : X} (hS : IsClosed S)
    (hf : ContinuousOn f S) (hP : ContinuousOn P S) (hP_nonneg : ∀ y ∈ S, 0 ≤ P y)
    (hcoerc : Tendsto f (Bornology.cobounded X ⊓ 𝓟 S) atTop) (hx₀ : x₀ ∈ {y ∈ S | P y = 0})
    (hmin₀ : IsMinOn f {y ∈ S | P y = 0} x₀) (hγ : Tendsto γ atTop atTop)
    (hx : ∀ᶠ k in atTop, x k ∈ S ∧ IsMinOn (exteriorPenalty f P (γ k)) S (x k)) :
    Tendsto (fun k ↦ P (x k)) atTop (𝓝 0) := by
  have hK_sub : {y ∈ S | f y ≤ f x₀} ⊆ S := fun _ hy ↦ hy.1
  exact tendsto_penalty_seq_zero (isCompact_sublevel_of_coercive hS hf hcoerc (f x₀))
    hK_sub (hf.mono hK_sub) (hP.mono hK_sub) hP_nonneg hx₀ hmin₀ hγ
    (eventually_mem_sublevel_of_isMinOn hP_nonneg hx₀ hγ hx)

end ConvergenceCoercive

/-! ### 4. Closed-form quadratic witness and discontinuous-objective sharpness -/

section Witnesses

/-- Model convex quadratic objective `f(x) = (x + 1)^2` on `ℝ` whose unconstrained minimum at `-1`
lies outside the target feasible half-line `[0, ∞)`. -/
@[expose] def quadWitnessObj (x : ℝ) : ℝ :=
  (x + 1) ^ 2

/-- Function-level unfolding of `PaperLib.Optimization.quadWitnessObj`. -/
lemma quadWitnessObj_def : quadWitnessObj = fun x ↦ (x + 1) ^ 2 :=
  rfl

/-- Pointwise evaluation formula for `PaperLib.Optimization.quadWitnessObj`. -/
@[grind =]
lemma quadWitnessObj_apply (x : ℝ) : quadWitnessObj x = (x + 1) ^ 2 :=
  rfl

/-- Half-squared negative-part penalty `P(x) = (1 / 2) * (min x 0)^2` cutting out the feasible
half-line `[0, ∞)`. -/
@[expose] noncomputable def quadWitnessPenalty (x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (min x 0) ^ 2

/-- Function-level unfolding of `PaperLib.Optimization.quadWitnessPenalty`. -/
lemma quadWitnessPenalty_def : quadWitnessPenalty = fun x ↦ (1 / 2 : ℝ) * (min x 0) ^ 2 :=
  rfl

/-- Pointwise evaluation formula for `PaperLib.Optimization.quadWitnessPenalty`. -/
@[grind =]
lemma quadWitnessPenalty_apply (x : ℝ) : quadWitnessPenalty x = (1 / 2 : ℝ) * (min x 0) ^ 2 :=
  rfl

/-- Closed-form global minimizer `x_γ = -2 / (2 + γ)` of
`exteriorPenalty quadWitnessObj quadWitnessPenalty γ` on `ℝ` for `0 ≤ γ`. -/
@[expose] noncomputable def quadWitnessMinimizer (γ : ℝ) : ℝ :=
  -2 / (2 + γ)

/-- Function-level unfolding of `PaperLib.Optimization.quadWitnessMinimizer`. -/
lemma quadWitnessMinimizer_def : quadWitnessMinimizer = fun γ ↦ -2 / (2 + γ) :=
  rfl

/-- Pointwise evaluation formula for `PaperLib.Optimization.quadWitnessMinimizer`. -/
@[grind =]
lemma quadWitnessMinimizer_apply (γ : ℝ) : quadWitnessMinimizer γ = -2 / (2 + γ) :=
  rfl

/-- The zero-penalty feasible set `{x : ℝ | quadWitnessPenalty x = 0}` equals `[0, ∞)`. -/
theorem quadWitnessFeasible_eq_Ici :
    {x : ℝ | quadWitnessPenalty x = 0} = Set.Ici (0 : ℝ) := by
  ext x
  simp [quadWitnessPenalty_apply]

/-- On the feasible set `{x : ℝ | quadWitnessPenalty x = 0} = [0, ∞)`, `quadWitnessObj` attains its
global minimum `1` at `0`. -/
theorem isMinOn_quadWitnessObj_Ici :
    IsMinOn quadWitnessObj {x : ℝ | quadWitnessPenalty x = 0} 0 := by
  rw [isMinOn_iff]
  intro x hx
  rw [quadWitnessFeasible_eq_Ici, Set.mem_Ici] at hx
  simp only [quadWitnessObj_apply]
  nlinarith

/-- Closed-form evaluation `Q_γ(x_γ) = γ / (2 + γ)` for the quadratic penalty witness when
`0 ≤ γ`. -/
theorem exteriorPenalty_quadWitness_minimizer {γ : ℝ} (hγ : 0 ≤ γ) :
    exteriorPenalty quadWitnessObj quadWitnessPenalty γ (quadWitnessMinimizer γ) =
      γ / (2 + γ) := by
  have hden : 0 < 2 + γ := by linarith
  have hneg : -2 / (2 + γ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) hden.le
  simp only [exteriorPenalty_apply, quadWitnessObj_apply, quadWitnessPenalty_apply,
    quadWitnessMinimizer_apply, min_eq_left hneg]
  field_simp [hden.ne']
  ring

/-- For every `0 ≤ γ`, `quadWitnessMinimizer γ = -2 / (2 + γ)` globally minimizes
`exteriorPenalty quadWitnessObj quadWitnessPenalty γ` over `Set.univ : Set ℝ`. -/
theorem isMinOn_exteriorPenalty_quadWitness {γ : ℝ} (hγ : 0 ≤ γ) :
    IsMinOn (exteriorPenalty quadWitnessObj quadWitnessPenalty γ) Set.univ
      (quadWitnessMinimizer γ) := by
  rw [isMinOn_iff]
  intro x _
  rw [exteriorPenalty_quadWitness_minimizer hγ]
  have hden : 0 < 2 + γ := by linarith
  rcases le_total x 0 with hx | hx
  · simp only [exteriorPenalty_apply, quadWitnessObj_apply, quadWitnessPenalty_apply,
      min_eq_left hx]
    have hsq : 0 ≤ (2 + γ) / 2 * (x + 2 / (2 + γ)) ^ 2 := by positivity
    have hid : (x + 1) ^ 2 + γ * (1 / 2 * x ^ 2) - γ / (2 + γ) =
        (2 + γ) / 2 * (x + 2 / (2 + γ)) ^ 2 := by
      field_simp [hden.ne']
      ring
    linarith
  · simp only [exteriorPenalty_apply, quadWitnessObj_apply, quadWitnessPenalty_apply,
      min_eq_right hx, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      add_zero]
    have hlt : γ / (2 + γ) ≤ 1 := by
      rw [div_le_one hden]
      linarith
    have hge1 : 1 ≤ (x + 1) ^ 2 := by nlinarith
    exact hlt.trans hge1

/-- As `γ → +∞`, the penalized minimizers `quadWitnessMinimizer γ = -2 / (2 + γ)` converge to the
constrained minimizer `0`. -/
theorem tendsto_quadWitnessMinimizer_atTop :
    Tendsto quadWitnessMinimizer atTop (𝓝 0) := by
  have hden : Tendsto (fun γ : ℝ ↦ 2 + γ) atTop atTop :=
    tendsto_atTop_add_const_left atTop 2 tendsto_id
  have hinv : Tendsto (fun γ : ℝ ↦ -2 * (2 + γ)⁻¹) atTop (𝓝 (-2 * 0)) :=
    tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hden)
  simpa [quadWitnessMinimizer_def, div_eq_mul_inv] using hinv

/-- As `γ → +∞`, the penalized optimal values `Q_γ(quadWitnessMinimizer γ)` converge to the
constrained minimum value `quadWitnessObj 0 = 1`. -/
theorem tendsto_exteriorPenalty_quadWitness_atTop :
    Tendsto (fun γ ↦ exteriorPenalty quadWitnessObj quadWitnessPenalty γ (quadWitnessMinimizer γ))
      atTop (𝓝 (quadWitnessObj 0)) := by
  have hsub : Tendsto (fun γ : ℝ ↦ 1 + quadWitnessMinimizer γ) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add tendsto_quadWitnessMinimizer_atTop
  have hgoal : Tendsto (fun γ : ℝ ↦ 1 + quadWitnessMinimizer γ) atTop (𝓝 (quadWitnessObj 0)) := by
    simpa [quadWitnessObj_apply] using hsub
  refine hgoal.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with γ hγ
  rw [exteriorPenalty_quadWitness_minimizer hγ, quadWitnessMinimizer_apply]
  have hden : 2 + γ ≠ 0 := by linarith
  field_simp [hden]
  ring

/-- Discontinuous objective `f(0) = 1`, `f(x) = 0` for `x ≠ 0` demonstrating that continuity /
lower semicontinuity of `f` cannot be omitted in Luenberger's convergence theorem. -/
@[expose] noncomputable def jumpWitnessObj (x : ℝ) : ℝ :=
  if x = 0 then 1 else 0

/-- Function-level unfolding of `PaperLib.Optimization.jumpWitnessObj`. -/
lemma jumpWitnessObj_def : jumpWitnessObj = fun x ↦ if x = 0 then 1 else 0 :=
  rfl

/-- Pointwise evaluation formula for `PaperLib.Optimization.jumpWitnessObj`. -/
@[grind =]
lemma jumpWitnessObj_apply (x : ℝ) : jumpWitnessObj x = if x = 0 then 1 else 0 :=
  rfl

/-- Value of `PaperLib.Optimization.jumpWitnessObj` at `0`. -/
@[simp]
lemma jumpWitnessObj_zero : jumpWitnessObj 0 = 1 := by
  simp [jumpWitnessObj_apply]

/-- At every nonzero point `x ≠ 0`, `PaperLib.Optimization.jumpWitnessObj x = 0`. -/
lemma jumpWitnessObj_of_ne_zero {x : ℝ} (hx : x ≠ 0) : jumpWitnessObj x = 0 := by
  simp [jumpWitnessObj_apply, hx]

/-- Although `0` is the unique feasible point of `P(x) = x^2` with `jumpWitnessObj 0 = 1`, for
every `γ > 0` and every `ε > 0` there exists `x : ℝ` with
`exteriorPenalty jumpWitnessObj (fun x ↦ x ^ 2) γ x < ε`. -/
theorem exists_exteriorPenalty_jumpWitnessObj_lt {γ ε : ℝ} (hγ : 0 < γ) (hε : 0 < ε) :
    ∃ x : ℝ, exteriorPenalty jumpWitnessObj (fun y ↦ y ^ 2) γ x < ε := by
  let x : ℝ := min 1 (ε / (2 * γ))
  refine ⟨x, ?_⟩
  have hx_pos : 0 < x := lt_min zero_lt_one (div_pos hε (by positivity))
  have hx_le_one : x ≤ 1 := min_le_left _ _
  have hx_le_div : x ≤ ε / (2 * γ) := min_le_right _ _
  have hx_sq_le : x ^ 2 ≤ x := by nlinarith
  have hmul : γ * x ^ 2 ≤ ε / 2 := by
    have h1 : γ * x ^ 2 ≤ γ * (ε / (2 * γ)) :=
      mul_le_mul_of_nonneg_left (hx_sq_le.trans hx_le_div) hγ.le
    have h2 : γ * (ε / (2 * γ)) = ε / 2 := by
      field_simp [hγ.ne']
    linarith
  simp only [exteriorPenalty_apply, jumpWitnessObj_of_ne_zero hx_pos.ne', zero_add]
  linarith

/-- For every `γ > 0`, `0` is the greatest lower bound of the range of
`exteriorPenalty jumpWitnessObj (fun x ↦ x ^ 2) γ` on `ℝ`. -/
theorem isGLB_range_exteriorPenalty_jumpWitnessObj {γ : ℝ} (hγ : 0 < γ) :
    IsGLB (Set.range (exteriorPenalty jumpWitnessObj (fun y ↦ y ^ 2) γ)) 0 := by
  refine ⟨?_, fun b hb ↦ ?_⟩
  · rintro _ ⟨x, rfl⟩
    by_cases hx : x = 0
    · simp [exteriorPenalty_apply, hx]
    · simp only [exteriorPenalty_apply, jumpWitnessObj_of_ne_zero hx, zero_add]
      positivity
  · by_contra! hlt
    obtain ⟨x, hx⟩ := exists_exteriorPenalty_jumpWitnessObj_lt hγ hlt
    exact hx.not_ge (hb ⟨x, rfl⟩)

/-- For every `γ > 0`, the penalized infimum
`⨅ x : ℝ, exteriorPenalty jumpWitnessObj (fun y ↦ y ^ 2) γ x` equals `0`. -/
theorem iInf_exteriorPenalty_jumpWitnessObj_eq_zero {γ : ℝ} (hγ : 0 < γ) :
    (⨅ x : ℝ, exteriorPenalty jumpWitnessObj (fun y ↦ y ^ 2) γ x) = 0 :=
  (isGLB_range_exteriorPenalty_jumpWitnessObj hγ).ciInf_eq

/-- Sharpness of objective continuity: for every `γ > 0`, the penalized infimum `0` is strictly
smaller than (hence unequal to) the unique feasible value `jumpWitnessObj 0 = 1`. -/
theorem iInf_exteriorPenalty_jumpWitnessObj_ne_obj_zero {γ : ℝ} (hγ : 0 < γ) :
    (⨅ x : ℝ, exteriorPenalty jumpWitnessObj (fun y ↦ y ^ 2) γ x) ≠ jumpWitnessObj 0 := by
  rw [iInf_exteriorPenalty_jumpWitnessObj_eq_zero hγ, jumpWitnessObj_zero]
  exact zero_ne_one

end Witnesses

end PaperLib.Optimization
