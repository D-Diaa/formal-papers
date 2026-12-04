module

public import PaperLib.Optimization.Stochastic.ScenarioApproach.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Order.Compact

/-!
# Convex Scenario Support Bounds, Lexicographic Scenario Solvers, and Measurability

Convex geometric and measurable-selection infrastructure for scenario optimization over
finite-dimensional affine subspaces:

1. **Calafiore--Campi convex support bound via Radon's theorem
   (`PaperLib.Optimization.card_supportScenarioFinset_le_finrank`,
   `PaperLib.Optimization.isHellyBound_finrank`,
   `PaperLib.Optimization.hellyDimension_le_finrank`)**: any `d + 2` candidate points inside a
   `d`-dimensional affine subspace `A` admit a Radon split into disjoint convex combinations with
   equal barycenter, bounding strict-improvement support scenarios (`sampleComplexity ≤ d`).
2. **Canonical lexicographic convex scenario solver (`PaperLib.Optimization.lexScenarioSolver`,
   `PaperLib.Optimization.lexSampleSolver`, `PaperLib.Optimization.lexSupportFinset`,
   `PaperLib.Optimization.lexCompressionFinset`)**: stagewise minimization of `c` followed by the
   `d` affine coordinates (`PaperLib.Optimization.affineSubspaceCoord A`) selects a unique feasible
   point that is permutation-invariant, consistent under satisfied constraints, admits support and
   greedy compression finsets of cardinality `≤ d`, and is Borel measurable under closed graphs.
3. **Two-dimensional convex support sharpness
   (`PaperLib.Optimization.sampleComplexity_planarSharpness_eq_finrank`)**: concrete box witness in
   `Fin 2 → ℝ` attaining `sampleComplexity = 2 = d`.

## Main declarations

- `PaperLib.Optimization.card_supportScenarioFinset_le_finrank`,
  `PaperLib.Optimization.sampleComplexity_le_finrank`,
  `PaperLib.Optimization.isHellyBound_finrank`, `PaperLib.Optimization.hellyDimension_le_finrank`.
- `PaperLib.Optimization.affineSubspaceCoord`, `PaperLib.Optimization.lexTuple`,
  `PaperLib.Optimization.LexLt`, `PaperLib.Optimization.lexStageSet`,
  `PaperLib.Optimization.lexSetMinimizer`, `PaperLib.Optimization.lexScenarioSolver`,
  `PaperLib.Optimization.lexSampleSolver`, `PaperLib.Optimization.lexSampleSolver_perm`,
  `PaperLib.Optimization.lexScenarioSolver_mem_scenarioFeasibleSet`,
  `PaperLib.Optimization.lexScenarioSolver_isMinOn`,
  `PaperLib.Optimization.lexScenarioSolver_eq_of_subset_of_mem`,
  `PaperLib.Optimization.lexSupportFinset`, `PaperLib.Optimization.lexSampleSupportFinset`,
  `PaperLib.Optimization.supportScenarioFinset_subset_lexSupportFinset`,
  `PaperLib.Optimization.card_lexSupportFinset_le_finrank`,
  `PaperLib.Optimization.lexCompressionFinset`, `PaperLib.Optimization.lexSampleCompressionFinset`,
  `PaperLib.Optimization.card_lexCompressionFinset_le_finrank`,
  `PaperLib.Optimization.lexScenarioSolver_lexCompressionFinset`,
  `PaperLib.Optimization.lexSampleSolver_orderEmbOfFin_lexSampleCompressionFinset`,
  `PaperLib.Optimization.measurable_lexSampleSolver`.
- `PaperLib.Optimization.planarSharpnessX0`, `PaperLib.Optimization.planarSharpnessXset`,
  `PaperLib.Optimization.planarSharpnessCost`, `PaperLib.Optimization.planarSharpnessOmega`,
  `PaperLib.Optimization.supportScenarioFinset_planarSharpness`,
  `PaperLib.Optimization.sampleComplexity_planarSharpness`,
  `PaperLib.Optimization.sampleComplexity_planarSharpness_eq_finrank`.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace PaperLib.Optimization

/-! ### 1. Radon's theorem on affine subspaces and Calafiore--Campi support bound -/

section RadonSupportBound

/-- Radon partition on an affine subspace `A : AffineSubspace ℝ E` of finite direction dimension
`d = Module.finrank ℝ A.direction`: any `d + 2` points `x₀, y 0, ..., y d ∈ A` split into two
disjoint nonempty convex combinations with equal barycenter and `0 ∉ J`. -/
private theorem exists_radon_split_of_affineSubspace {E : Type*} [AddCommGroup E] [Module ℝ E]
    {A : AffineSubspace ℝ E} [FiniteDimensional ℝ A.direction] {x₀ : E} (hx₀ : x₀ ∈ A)
    {y : Fin (Module.finrank ℝ A.direction + 1) → E} (hy : ∀ k, y k ∈ A) :
    ∃ (I J : Finset (Fin (Module.finrank ℝ A.direction + 2)))
      (α β : Fin (Module.finrank ℝ A.direction + 2) → ℝ),
      I.Nonempty ∧ J.Nonempty ∧ Disjoint I J ∧
        (0 : Fin (Module.finrank ℝ A.direction + 2)) ∉ J ∧
        (∀ m ∈ I, 0 < α m) ∧ (∀ m ∈ J, 0 < β m) ∧
        I.centerMass α (Fin.cases x₀ y) = J.centerMass β (Fin.cases x₀ y) := by
  let d := Module.finrank ℝ A.direction
  let pts : Fin (d + 2) → E := Fin.cases x₀ y
  have hpts_mem : ∀ m : Fin (d + 2), pts m ∈ A := fun m ↦
    Fin.cases hx₀ hy m
  let dirVec : Fin (d + 2) → A.direction := fun m ↦
    ⟨pts m - x₀, AffineSubspace.vsub_mem_direction (hpts_mem m) hx₀⟩
  let L : (Fin (d + 2) → ℝ) →ₗ[ℝ] (A.direction × ℝ) :=
    { toFun := fun w ↦ (∑ m : Fin (d + 2), w m • dirVec m, ∑ m : Fin (d + 2), w m)
      map_add' := fun w₁ w₂ ↦ by ext <;> simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r w ↦ by
        ext <;> simp [mul_smul, Finset.smul_sum, Finset.mul_sum, smul_eq_mul] }
  have hfin : Module.finrank ℝ (A.direction × ℝ) < Module.finrank ℝ (Fin (d + 2) → ℝ) := by
    rw [Module.finrank_prod, Module.finrank_self, Module.finrank_pi, Fintype.card_fin]; omega
  obtain ⟨w, hw_ker, hw_ne⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt hfin)
  have hw_L : L w = 0 := LinearMap.mem_ker.mp hw_ker
  have hw_dir : ∑ m : Fin (d + 2), w m • dirVec m = 0 := congrArg Prod.fst hw_L
  have hw_sum : ∑ m : Fin (d + 2), w m = 0 := congrArg Prod.snd hw_L
  have hw_pts : ∑ m : Fin (d + 2), w m • pts m = 0 := by
    have hval : ((∑ m : Fin (d + 2), w m • dirVec m : A.direction) : E) = 0 :=
      congrArg Subtype.val hw_dir
    simp only [Submodule.coe_sum, Submodule.coe_smul, dirVec, smul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_smul, hw_sum, zero_smul, sub_zero] at hval
    exact hval
  let Ipos : Finset (Fin (d + 2)) := Finset.univ.filter (fun m ↦ 0 < w m)
  let Ineg : Finset (Fin (d + 2)) := Finset.univ.filter (fun m ↦ w m < 0)
  have hdisj_pn : Disjoint Ipos Ineg := Finset.disjoint_left.mpr fun m hm1 hm2 ↦ by
    simp only [Ipos, Ineg, Finset.mem_filter, Finset.mem_univ, true_and] at hm1 hm2; linarith
  have hw_zero_outside : ∀ m ∉ Ipos ∪ Ineg, w m = 0 := by
    intro m hm
    simp only [Ipos, Ineg, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hm
    push Not at hm; linarith
  have hsplit_sum : ∑ m : Fin (d + 2), w m = (∑ m ∈ Ipos, w m) + ∑ m ∈ Ineg, w m := by
    rw [← Finset.sum_subset (Finset.subset_univ (Ipos ∪ Ineg)) (fun m _ hm ↦ hw_zero_outside m hm),
      Finset.sum_union hdisj_pn]
  have hsplit_pts : ∑ m : Fin (d + 2), w m • pts m =
      (∑ m ∈ Ipos, w m • pts m) + ∑ m ∈ Ineg, w m • pts m := by
    rw [← Finset.sum_subset (Finset.subset_univ (Ipos ∪ Ineg))
      (fun m _ hm ↦ by rw [hw_zero_outside m hm, zero_smul]), Finset.sum_union hdisj_pn]
  have hS_eq : ∑ m ∈ Ipos, w m = ∑ m ∈ Ineg, (-w m) := by rw [Finset.sum_neg_distrib]; linarith
  have hIpos_ne : Ipos.Nonempty := by
    obtain ⟨m₀, hm₀⟩ := Function.ne_iff.mp hw_ne
    rcases lt_trichotomy (w m₀) 0 with hlt | heq | hgt
    · by_contra hno; rw [Finset.not_nonempty_iff_eq_empty] at hno
      have hpos0 : ∑ m ∈ Ipos, w m = 0 := by simp [hno]
      have hneg_pos : 0 < ∑ m ∈ Ineg, (-w m) :=
        Finset.sum_pos (fun m hm ↦ neg_pos.mpr (Finset.mem_filter.mp hm).2)
          ⟨m₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩⟩
      linarith
    · exact False.elim (hm₀ heq)
    · exact ⟨m₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩⟩
  have hIneg_ne : Ineg.Nonempty := by
    have hS_pos : 0 < ∑ m ∈ Ipos, w m :=
      Finset.sum_pos (fun m hm ↦ (Finset.mem_filter.mp hm).2) hIpos_ne
    by_contra hno; rw [Finset.not_nonempty_iff_eq_empty] at hno
    have hneg0 : ∑ m ∈ Ineg, (-w m) = 0 := by simp [hno]
    linarith
  have hcm_eq : Ipos.centerMass w pts = Ineg.centerMass (fun m ↦ -w m) pts := by
    have hvec_eq : ∑ m ∈ Ipos, w m • pts m = ∑ m ∈ Ineg, (-w m) • pts m := by
      simp only [neg_smul, Finset.sum_neg_distrib]
      exact eq_neg_of_add_eq_zero_left (hsplit_pts.symm.trans hw_pts)
    simp only [Finset.centerMass, ← hS_eq, hvec_eq]
  by_cases h0 : (0 : Fin (d + 2)) ∈ Ineg
  · exact ⟨Ineg, Ipos, fun m ↦ -w m, w, hIneg_ne, hIpos_ne, hdisj_pn.symm,
      Finset.disjoint_right.mp hdisj_pn h0,
      fun m hm ↦ neg_pos.mpr (Finset.mem_filter.mp hm).2,
      fun m hm ↦ (Finset.mem_filter.mp hm).2, hcm_eq.symm⟩
  · exact ⟨Ipos, Ineg, w, fun m ↦ -w m, hIpos_ne, hIneg_ne, hdisj_pn, h0,
      fun m hm ↦ (Finset.mem_filter.mp hm).2,
      fun m hm ↦ neg_pos.mpr (Finset.mem_filter.mp hm).2, hcm_eq⟩

/-- Radon-combination feasibility helper for `Fin.cases x₀ y`. -/
private theorem radon_centerMass_mem_scenarioFeasibleSet {E Ξ ι : Type*} [AddCommGroup E]
    [Module ℝ E] {X₀ : Set E} {Xset : Ξ → Set E} {s : Finset ι} {ω : ι → Ξ} {d : ℕ}
    (hX₀_conv : Convex ℝ X₀) (hXset_conv : ∀ i ∈ s, Convex ℝ (Xset (ω i)))
    {x₀ : E} (hx₀ : x₀ ∈ scenarioFeasibleSet X₀ Xset s ω) {idx : Fin (d + 1) → ι}
    (hidx_inj : Function.Injective idx) {y : Fin (d + 1) → E}
    (hy_X₀ : ∀ k, y k ∈ X₀) (hy_feas : ∀ k, ∀ j ∈ s, j ≠ idx k → y k ∈ Xset (ω j))
    {I J : Finset (Fin (d + 2))} {α β : Fin (d + 2) → ℝ} (hI_ne : I.Nonempty) (hJ_ne : J.Nonempty)
    (hdisj : Disjoint I J) (h0_not_J : (0 : Fin (d + 2)) ∉ J)
    (hα_pos : ∀ m ∈ I, 0 < α m) (hβ_pos : ∀ m ∈ J, 0 < β m)
    (hradon : I.centerMass α (Fin.cases x₀ y) = J.centerMass β (Fin.cases x₀ y)) :
    J.centerMass β (Fin.cases x₀ y) ∈ scenarioFeasibleSet X₀ Xset s ω := by
  obtain ⟨hx₀_X₀, hx₀_set⟩ := mem_scenarioFeasibleSet_iff.mp hx₀
  have hα_nonneg : ∀ m ∈ I, 0 ≤ α m := fun m hm ↦ (hα_pos m hm).le
  have hβ_nonneg : ∀ m ∈ J, 0 ≤ β m := fun m hm ↦ (hβ_pos m hm).le
  have hα_sum_pos : 0 < ∑ m ∈ I, α m := Finset.sum_pos hα_pos hI_ne
  have hβ_sum_pos : 0 < ∑ m ∈ J, β m := Finset.sum_pos hβ_pos hJ_ne
  refine mem_scenarioFeasibleSet_iff.mpr
    ⟨hX₀_conv.centerMass_mem hβ_nonneg hβ_sum_pos (fun m _ ↦ Fin.cases hx₀_X₀ hy_X₀ m),
      fun j hjs ↦ ?_⟩
  by_cases hex : ∃ m₀ ∈ J, ∃ k₀ : Fin (d + 1), m₀ = k₀.succ ∧ j = idx k₀
  · obtain ⟨m₀, hm₀J, k₀, rfl, rfl⟩ := hex
    rw [← hradon]
    refine (hXset_conv (idx k₀) hjs).centerMass_mem hα_nonneg hα_sum_pos fun m hmI ↦ ?_
    refine Fin.cases (fun _ ↦ hx₀_set (idx k₀) hjs) (fun k hmIk ↦ ?_) m hmI
    have hne_k : k ≠ k₀ := fun h ↦
      Finset.disjoint_left.mp hdisj ((congrArg Fin.succ h) ▸ hmIk) hm₀J
    exact hy_feas k (idx k₀) hjs (hidx_inj.ne hne_k).symm
  · push Not at hex
    refine (hXset_conv j hjs).centerMass_mem hβ_nonneg hβ_sum_pos fun m hmJ ↦ ?_
    refine Fin.cases (fun hm0 ↦ False.elim (h0_not_J hm0))
      (fun k hmk ↦ hy_feas k j hjs (hex k.succ hmk k rfl)) m hmJ

/-- Calafiore--Campi convex support bound via Radon's theorem: if `X₀` lies in an affine subspace
`A : AffineSubspace ℝ E` of finite direction dimension `d = Module.finrank ℝ A.direction`, `X₀` and
each sampled `Xset (ω i)` are convex, `c` is convex on `X₀`, and `scenarioFeasibleSet X₀ Xset s ω`
is nonempty with `c` bounded below thereon, then
`(supportScenarioFinset X₀ Xset c s ω).card ≤ d`. -/
theorem card_supportScenarioFinset_le_finrank {E Ξ ι : Type*} [AddCommGroup E] [Module ℝ E]
    {A : AffineSubspace ℝ E} [FiniteDimensional ℝ A.direction] {X₀ : Set E}
    {Xset : Ξ → Set E} {c : E → ℝ} {s : Finset ι} {ω : ι → Ξ}
    (hX₀_sub : X₀ ⊆ (A : Set E)) (hX₀_conv : Convex ℝ X₀)
    (hXset_conv : ∀ i ∈ s, Convex ℝ (Xset (ω i))) (hc_conv : ConvexOn ℝ X₀ c)
    (hfeas : (scenarioFeasibleSet X₀ Xset s ω).Nonempty)
    (hbdd : BddBelow (c '' scenarioFeasibleSet X₀ Xset s ω)) :
    (supportScenarioFinset X₀ Xset c s ω).card ≤ Module.finrank ℝ A.direction := by
  set d := Module.finrank ℝ A.direction
  by_contra hlt; push Not at hlt
  obtain ⟨t, ht_sub, ht_card⟩ := Finset.exists_subset_card_eq hlt
  let idx : Fin (d + 1) → ι := fun k ↦ ((t.equivFinOfCardEq ht_card).symm k).1
  have hidx_inj : Function.Injective idx := fun k₁ k₂ heq ↦
    (t.equivFinOfCardEq ht_card).symm.injective (Subtype.ext heq)
  set vStar := sInf (c '' scenarioFeasibleSet X₀ Xset s ω)
  have hwit : ∀ k : Fin (d + 1),
      ∃ y ∈ X₀, (∀ j ∈ s, j ≠ idx k → y ∈ Xset (ω j)) ∧ c y < vStar := fun k ↦
    (isSupportScenario_iff_forall_ne.mp
      (mem_supportScenarioFinset_iff.mp (ht_sub ((t.equivFinOfCardEq ht_card).symm k).2))).2
  choose y hy_X₀ hy_feas hy_lt using hwit
  obtain ⟨x₀, hx₀_feas⟩ := hfeas
  obtain ⟨hx₀_X₀, _⟩ := mem_scenarioFeasibleSet_iff.mp hx₀_feas
  obtain ⟨I, J, α, β, hI_ne, hJ_ne, hdisj, h0_not_J, hα_pos, hβ_pos, hradon⟩ :=
    exists_radon_split_of_affineSubspace (hX₀_sub hx₀_X₀) (fun k ↦ hX₀_sub (hy_X₀ k))
  let z : E := J.centerMass β (Fin.cases x₀ y)
  have hz_feas : z ∈ scenarioFeasibleSet X₀ Xset s ω :=
    radon_centerMass_mem_scenarioFeasibleSet hX₀_conv hXset_conv hx₀_feas hidx_inj hy_X₀ hy_feas
      hI_ne hJ_ne hdisj h0_not_J hα_pos hβ_pos hradon
  have hv_le_cz : vStar ≤ c z := csInf_le hbdd (mem_image_of_mem c hz_feas)
  have hcz_lt_v : c z < vStar := by
    have hβ_nonneg : ∀ m ∈ J, 0 ≤ β m := fun m hm ↦ (hβ_pos m hm).le
    have hβ_sum_pos : 0 < ∑ m ∈ J, β m := Finset.sum_pos hβ_pos hJ_ne
    have hjen : c z ≤ J.centerMass β (c ∘ Fin.cases x₀ y) :=
      hc_conv.map_centerMass_le hβ_nonneg hβ_sum_pos (fun m _ ↦ Fin.cases hx₀_X₀ hy_X₀ m)
    have hlt_terms : ∀ m ∈ J, β m * (c ∘ Fin.cases x₀ y) m < β m * vStar := fun m hmJ ↦
      Fin.cases (fun hm0 ↦ False.elim (h0_not_J hm0))
        (fun k hmk ↦ mul_lt_mul_of_pos_left (hy_lt k) (hβ_pos k.succ hmk)) m hmJ
    have hcm_lt : J.centerMass β (c ∘ Fin.cases x₀ y) < vStar := by
      rw [Finset.centerMass, smul_eq_mul, inv_mul_lt_iff₀ hβ_sum_pos]
      simpa only [smul_eq_mul, ← Finset.sum_mul] using
        Finset.sum_lt_sum_of_nonempty hJ_ne hlt_terms
    exact hjen.trans_lt hcm_lt
  linarith

/-- Empirical sample complexity `sampleComplexity X₀ Xset c s ω` is bounded above by
`Module.finrank ℝ A.direction` under the hypotheses of `card_supportScenarioFinset_le_finrank`. -/
theorem sampleComplexity_le_finrank {E Ξ ι : Type*} [AddCommGroup E] [Module ℝ E]
    {A : AffineSubspace ℝ E} [FiniteDimensional ℝ A.direction] {X₀ : Set E}
    {Xset : Ξ → Set E} {c : E → ℝ} {s : Finset ι} {ω : ι → Ξ}
    (hX₀_sub : X₀ ⊆ (A : Set E)) (hX₀_conv : Convex ℝ X₀)
    (hXset_conv : ∀ i ∈ s, Convex ℝ (Xset (ω i))) (hc_conv : ConvexOn ℝ X₀ c)
    (hfeas : (scenarioFeasibleSet X₀ Xset s ω).Nonempty)
    (hbdd : BddBelow (c '' scenarioFeasibleSet X₀ Xset s ω)) :
    sampleComplexity X₀ Xset c s ω ≤ Module.finrank ℝ A.direction := by
  rw [sampleComplexity_def]
  exact card_supportScenarioFinset_le_finrank hX₀_sub hX₀_conv hXset_conv hc_conv hfeas hbdd

/-- Almost-sure Helly bound `IsHellyBound P X₀ Xset c (Module.finrank ℝ A.direction)` for convex
scenario programs inside a finite-dimensional affine subspace `A : AffineSubspace ℝ E`. -/
theorem isHellyBound_finrank {E Ξ : Type*} [AddCommGroup E] [Module ℝ E]
    [MeasurableSpace Ξ] {P : Measure Ξ} {A : AffineSubspace ℝ E}
    [FiniteDimensional ℝ A.direction] {X₀ : Set E} {Xset : Ξ → Set E} {c : E → ℝ}
    (hX₀_sub : X₀ ⊆ (A : Set E)) (hX₀_conv : Convex ℝ X₀)
    (hXset_conv : ∀ ξ, Convex ℝ (Xset ξ)) (hc_conv : ConvexOn ℝ X₀ c)
    (hae : ∀ N : ℕ, 1 ≤ N →
      ∀ᵐ ω ∂Measure.pi (fun _ : Fin N ↦ P),
        (scenarioFeasibleSet X₀ Xset Finset.univ ω).Nonempty ∧
          BddBelow (c '' scenarioFeasibleSet X₀ Xset Finset.univ ω)) :
    IsHellyBound P X₀ Xset c (Module.finrank ℝ A.direction) := by
  rw [isHellyBound_iff]
  exact fun N hN ↦ (hae N hN).mono fun _ hω ↦
    sampleComplexity_le_finrank hX₀_sub hX₀_conv (fun _ _ ↦ hXset_conv _) hc_conv hω.1 hω.2

/-- Upper bound `hellyDimension P X₀ Xset c ≤ Module.finrank ℝ A.direction` on Helly's dimension for
convex scenario programs inside a finite-dimensional affine subspace `A : AffineSubspace ℝ E`. -/
theorem hellyDimension_le_finrank {E Ξ : Type*} [AddCommGroup E] [Module ℝ E]
    [MeasurableSpace Ξ] {P : Measure Ξ} {A : AffineSubspace ℝ E}
    [FiniteDimensional ℝ A.direction] {X₀ : Set E} {Xset : Ξ → Set E} {c : E → ℝ}
    (hX₀_sub : X₀ ⊆ (A : Set E)) (hX₀_conv : Convex ℝ X₀)
    (hXset_conv : ∀ ξ, Convex ℝ (Xset ξ)) (hc_conv : ConvexOn ℝ X₀ c)
    (hae : ∀ N : ℕ, 1 ≤ N →
      ∀ᵐ ω ∂Measure.pi (fun _ : Fin N ↦ P),
        (scenarioFeasibleSet X₀ Xset Finset.univ ω).Nonempty ∧
          BddBelow (c '' scenarioFeasibleSet X₀ Xset Finset.univ ω)) :
    hellyDimension P X₀ Xset c ≤ Module.finrank ℝ A.direction :=
  hellyDimension_le (isHellyBound_finrank hX₀_sub hX₀_conv hXset_conv hc_conv hae)

end RadonSupportBound

/-! ### 2. Affine coordinate charts, lexicographic order, and stagewise minimization -/

section LexicographicSolver

private noncomputable def affineSubspaceOrigin {E : Type*} [AddCommGroup E] [Module ℝ E]
    (A : AffineSubspace ℝ E) : E := by
  classical
  exact if h : (A : Set E).Nonempty then h.some else 0

private theorem affineSubspaceOrigin_mem {E : Type*} [AddCommGroup E] [Module ℝ E]
    {A : AffineSubspace ℝ E} (hA : (A : Set E).Nonempty) : affineSubspaceOrigin A ∈ A := by
  dsimp only [affineSubspaceOrigin]; classical
  split_ifs; exact hA.some_mem

private noncomputable def affineSubspaceCoordLin {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (A : AffineSubspace ℝ E) :
    E →ₗ[ℝ] (Fin (Module.finrank ℝ A.direction) → ℝ) := by
  classical
  exact (Module.finBasis ℝ A.direction).equivFun.toLinearMap.comp
    (Submodule.projectionOnto A.direction _ (Submodule.exists_isCompl A.direction).choose_spec)

private theorem affineSubspaceCoordLin_apply_dir {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (A : AffineSubspace ℝ E) (v : A.direction) :
    affineSubspaceCoordLin A (v : E) = (Module.finBasis ℝ A.direction).equivFun v := by
  dsimp only [affineSubspaceCoordLin]; classical
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
    Submodule.projectionOnto_apply_left (Submodule.exists_isCompl A.direction).choose_spec v]

/-- Continuous affine coordinate chart `E → (Fin (Module.finrank ℝ A.direction) → ℝ)` onto the
direction basis of `A : AffineSubspace ℝ E`. -/
noncomputable def affineSubspaceCoord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (A : AffineSubspace ℝ E) (x : E) :
    Fin (Module.finrank ℝ A.direction) → ℝ :=
  affineSubspaceCoordLin A (x - affineSubspaceOrigin A)

/-- Continuity of `affineSubspaceCoord A` on `E`. -/
theorem continuous_affineSubspaceCoord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (A : AffineSubspace ℝ E) :
    Continuous (affineSubspaceCoord A) :=
  (affineSubspaceCoordLin A).continuous_of_finiteDimensional.comp
    (continuous_id.sub continuous_const)

/-- Continuity of each coordinate projection `x ↦ affineSubspaceCoord A x r`. -/
theorem continuous_affineSubspaceCoord_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (A : AffineSubspace ℝ E)
    (r : Fin (Module.finrank ℝ A.direction)) :
    Continuous (fun x ↦ affineSubspaceCoord A x r) :=
  (continuous_apply r).comp (continuous_affineSubspaceCoord A)

/-- Affine combination identity for `affineSubspaceCoord A` across all of `E`. -/
theorem affineSubspaceCoord_affine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (A : AffineSubspace ℝ E) (x y : E) (t : ℝ) :
    affineSubspaceCoord A ((1 - t) • x + t • y) =
      (1 - t) • affineSubspaceCoord A x + t • affineSubspaceCoord A y := by
  have hsub : ((1 - t) • x + t • y) - affineSubspaceOrigin A =
      (1 - t) • (x - affineSubspaceOrigin A) + t • (y - affineSubspaceOrigin A) := by
    have h1 : ((1 - t) + t) • affineSubspaceOrigin A = affineSubspaceOrigin A := by
      rw [sub_add_cancel, one_smul]
    calc ((1 - t) • x + t • y) - affineSubspaceOrigin A
        = ((1 - t) • x + t • y) - ((1 - t) + t) • affineSubspaceOrigin A := by rw [h1]
      _ = (1 - t) • (x - affineSubspaceOrigin A) + t • (y - affineSubspaceOrigin A) := by
            rw [add_smul, smul_sub, smul_sub]; abel
  simp only [affineSubspaceCoord, hsub, map_add, map_smul]

/-- Injectivity of `affineSubspaceCoord A` on `(A : Set E)`. -/
theorem affineSubspaceCoord_injOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (A : AffineSubspace ℝ E) :
    Set.InjOn (affineSubspaceCoord A) (A : Set E) := by
  intro x hx y hy heq
  have hp₀ : affineSubspaceOrigin A ∈ A := affineSubspaceOrigin_mem ⟨x, hx⟩
  simp only [affineSubspaceCoord,
    affineSubspaceCoordLin_apply_dir A ⟨x - affineSubspaceOrigin A,
      AffineSubspace.vsub_mem_direction hx hp₀⟩,
    affineSubspaceCoordLin_apply_dir A ⟨y - affineSubspaceOrigin A,
      AffineSubspace.vsub_mem_direction hy hp₀⟩] at heq
  exact sub_left_inj.mp
    (congrArg Subtype.val ((Module.finBasis ℝ A.direction).equivFun.injective heq))

/-- Continuous right inverse to `affineSubspaceCoord A` on `(A : Set E)` when `A` is nonempty. -/
private theorem exists_affineSubspaceCoord_section {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (A : AffineSubspace ℝ E)
    (hA_ne : (A : Set E).Nonempty) :
    ∃ sec : (Fin (Module.finrank ℝ A.direction) → ℝ) → E,
      Continuous sec ∧ ∀ x ∈ (A : Set E), sec (affineSubspaceCoord A x) = x := by
  refine ⟨fun u ↦ affineSubspaceOrigin A + ((Module.finBasis ℝ A.direction).equivFun.symm u : E),
    continuous_const.add (A.direction.subtypeL.continuous.comp
      (Module.finBasis ℝ A.direction).equivFun.symm.toLinearMap.continuous_of_finiteDimensional),
    fun x hx ↦ ?_⟩
  simp only [affineSubspaceCoord,
    affineSubspaceCoordLin_apply_dir A ⟨x - affineSubspaceOrigin A,
      AffineSubspace.vsub_mem_direction hx (affineSubspaceOrigin_mem hA_ne)⟩,
    LinearEquiv.symm_apply_apply]
  exact add_sub_cancel (affineSubspaceOrigin A) x

/-- Lexicographic objective-and-coordinate key `(c x, φ x 0, ..., φ x (d - 1))` on `E`. -/
@[expose] noncomputable def lexTuple {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (A : AffineSubspace ℝ E) (c : E → ℝ) (x : E) :
    Fin (Module.finrank ℝ A.direction + 1) → ℝ :=
  Fin.cases (c x) (affineSubspaceCoord A x)

/-- Unfolded definition of `PaperLib.Optimization.lexTuple`. -/
theorem lexTuple_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (A : AffineSubspace ℝ E) (c : E → ℝ) (x : E) :
    lexTuple A c x = Fin.cases (c x) (affineSubspaceCoord A x) := rfl

@[simp] theorem lexTuple_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (A : AffineSubspace ℝ E) (c : E → ℝ) (x : E) :
    lexTuple A c x 0 = c x := rfl

@[simp] theorem lexTuple_succ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (A : AffineSubspace ℝ E) (c : E → ℝ) (x : E)
    (r : Fin (Module.finrank ℝ A.direction)) :
    lexTuple A c x r.succ = affineSubspaceCoord A x r := rfl

/-- Strict lexicographic comparison `x ≺_c y` on `E` induced by `lexTuple A c`. -/
@[expose] def LexLt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (A : AffineSubspace ℝ E) (c : E → ℝ) (x y : E) : Prop :=
  ∃ r : Fin (Module.finrank ℝ A.direction + 1),
    (∀ q < r, lexTuple A c x q = lexTuple A c y q) ∧ lexTuple A c x r < lexTuple A c y r

/-- Unfolded definition of `PaperLib.Optimization.LexLt`. -/
theorem lexLt_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (A : AffineSubspace ℝ E) (c : E → ℝ) (x y : E) :
    LexLt A c x y ↔ ∃ r : Fin (Module.finrank ℝ A.direction + 1),
      (∀ q < r, lexTuple A c x q = lexTuple A c y q) ∧ lexTuple A c x r < lexTuple A c y r :=
  Iff.rfl

/-- Irreflexivity of `LexLt A c`. -/
theorem LexLt.irrefl {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (A : AffineSubspace ℝ E) (c : E → ℝ) (x : E) : ¬LexLt A c x x := by
  rintro ⟨r, _, hlt⟩; exact lt_irrefl _ hlt

/-- Asymmetry of `LexLt A c`. -/
theorem LexLt.asym {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {A : AffineSubspace ℝ E} {c : E → ℝ} {x y : E} (hxy : LexLt A c x y) : ¬LexLt A c y x := by
  rintro ⟨r₂, heq₂, hlt₂⟩; obtain ⟨r₁, heq₁, hlt₁⟩ := hxy
  rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
  · have := heq₂ r₁ hlt; linarith
  · linarith
  · have := heq₁ r₂ hgt; linarith

/-- Trichotomy of `LexLt A c` on `(A : Set E)`. -/
theorem LexLt.trichotomy_on {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (A : AffineSubspace ℝ E) (c : E → ℝ) {x y : E}
    (hx : x ∈ A) (hy : y ∈ A) : LexLt A c x y ∨ x = y ∨ LexLt A c y x := by
  by_cases hxy : x = y
  · exact Or.inr (Or.inl hxy)
  · have htup_ne : lexTuple A c x ≠ lexTuple A c y := fun h ↦
      hxy (affineSubspaceCoord_injOn A hx hy (funext fun r ↦ congrFun h r.succ))
    have hex_diff : ∃ r, lexTuple A c x r ≠ lexTuple A c y r := by
      by_contra hall; push Not at hall; exact htup_ne (funext hall)
    classical
    let S := Finset.univ.filter fun r ↦ lexTuple A c x r ≠ lexTuple A c y r
    have hS_ne : S.Nonempty := by
      obtain ⟨r, hr⟩ := hex_diff; exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩⟩
    let r₀ := S.min' hS_ne
    have hr₀_ne : lexTuple A c x r₀ ≠ lexTuple A c y r₀ :=
      (Finset.mem_filter.mp (Finset.min'_mem S hS_ne)).2
    have hr₀_min : ∀ q < r₀, lexTuple A c x q = lexTuple A c y q := fun q hq ↦ by
      by_contra hq_ne
      exact not_lt_of_ge (Finset.min'_le S q (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq_ne⟩)) hq
    rcases lt_or_gt_of_ne hr₀_ne with hlt | hgt
    · exact Or.inl ⟨r₀, hr₀_min, hlt⟩
    · exact Or.inr (Or.inr ⟨r₀, fun q hq ↦ (hr₀_min q hq).symm, hgt⟩)

/-- Convex combination of two strictly `LexLt A c`-dominated points in `X₀` remains strictly
dominated by `y`. -/
private theorem LexLt.comb_lt_of_both_lt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {A : AffineSubspace ℝ E} {X₀ : Set E} {c : E → ℝ}
    (hc_conv : ConvexOn ℝ X₀ c) {u v y : E} (hu : u ∈ X₀) (hv : v ∈ X₀)
    (huy : LexLt A c u y) (hvy : LexLt A c v y) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    LexLt A c ((1 - t) • u + t • v) y := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  set z := (1 - t) • u + t • v
  have hc_le : c z ≤ (1 - t) * c u + t * c v :=
    hc_conv.2 hu hv h1t.le ht0.le (sub_add_cancel 1 t)
  by_cases hcz : c z < c y
  · exact ⟨0, fun _ hq0 ↦ False.elim (Nat.not_lt_zero _ hq0), by simpa using hcz⟩
  · push Not at hcz
    obtain ⟨r₁, heq₁, hlt₁⟩ := huy
    obtain ⟨r₂, heq₂, hlt₂⟩ := hvy
    set r := min r₁ r₂
    have hprefix : ∀ q < r, lexTuple A c z q = lexTuple A c y q := by
      intro q hq
      refine Fin.cases (fun h0₁ h0₂ ↦ ?_) (fun j hj₁ hj₂ ↦ ?_) q
        (lt_of_lt_of_le hq (min_le_left _ _)) (lt_of_lt_of_le hq (min_le_right _ _))
      · have hcu : c u = c y := heq₁ 0 h0₁
        have hcv : c v = c y := heq₂ 0 h0₂
        have hcy : (1 - t) * c u + t * c v = c y := by rw [hcu, hcv]; ring
        simp only [lexTuple_zero]; exact le_antisymm (hc_le.trans_eq hcy) hcz
      · have hju : affineSubspaceCoord A u j = affineSubspaceCoord A y j := heq₁ j.succ hj₁
        have hjv : affineSubspaceCoord A v j = affineSubspaceCoord A y j := heq₂ j.succ hj₂
        simp only [z, lexTuple_succ, affineSubspaceCoord_affine, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, hju, hjv]; ring
    have hu_le_r : lexTuple A c u r ≤ lexTuple A c y r := by
      rcases lt_or_eq_of_le (min_le_left r₁ r₂) with hlt | heq
      · exact (heq₁ r hlt).le
      · change lexTuple A c u (min r₁ r₂) ≤ lexTuple A c y (min r₁ r₂); rw [heq]; exact hlt₁.le
    have hv_le_r : lexTuple A c v r ≤ lexTuple A c y r := by
      rcases lt_or_eq_of_le (min_le_right r₁ r₂) with hlt | heq
      · exact (heq₂ r hlt).le
      · change lexTuple A c v (min r₁ r₂) ≤ lexTuple A c y (min r₁ r₂); rw [heq]; exact hlt₂.le
    have hstrict_r : (1 - t) * lexTuple A c u r + t * lexTuple A c v r < lexTuple A c y r := by
      rcases min_cases r₁ r₂ with ⟨hr, _⟩ | ⟨hr, _⟩
      · have hlt_r : lexTuple A c u r < lexTuple A c y r := by
          change lexTuple A c u (min r₁ r₂) < lexTuple A c y (min r₁ r₂); rw [hr]; exact hlt₁
        nlinarith
      · have hlt_r : lexTuple A c v r < lexTuple A c y r := by
          change lexTuple A c v (min r₁ r₂) < lexTuple A c y (min r₁ r₂); rw [hr]; exact hlt₂
        nlinarith
    refine ⟨r, hprefix, Fin.cases (fun _ _ hstr0 ↦ ?_) (fun j _ _ hstrj ↦ ?_)
      r hu_le_r hv_le_r hstrict_r⟩
    · simp only [lexTuple_zero] at hstr0 ⊢; linarith
    · simp only [z, lexTuple_succ, affineSubspaceCoord_affine, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul] at hstrj ⊢; linarith

/-- Convex combination stability of strict `LexLt A c` domination: if `J` is nonempty, `0 < β m`
on `J`, and every `pts m` (`m ∈ J`) lies in `X₀` with `LexLt A c (pts m) y`, then
`LexLt A c (J.centerMass β pts) y`. -/
theorem LexLt.centerMass_lt_of_forall_lt {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {A : AffineSubspace ℝ E} {X₀ : Set E} {c : E → ℝ}
    (hX₀_conv : Convex ℝ X₀) (hc_conv : ConvexOn ℝ X₀ c) {J : Finset ι} (hJ : J.Nonempty)
    {β : ι → ℝ} (hβ : ∀ m ∈ J, 0 < β m) {pts : ι → E} (hpts : ∀ m ∈ J, pts m ∈ X₀) {y : E}
    (hlt : ∀ m ∈ J, LexLt A c (pts m) y) :
    LexLt A c (J.centerMass β pts) y := by
  classical
  induction J using Finset.induction_on with
  | empty => exact False.elim (Finset.not_nonempty_empty hJ)
  | @insert a s ha ih =>
      by_cases hs : s.Nonempty
      · have hβ_a : 0 < β a := hβ a (Finset.mem_insert_self a s)
        have hβ_s : ∀ m ∈ s, 0 < β m := fun m hm ↦ hβ m (Finset.mem_insert_of_mem hm)
        have hsum_s : 0 < ∑ m ∈ s, β m := Finset.sum_pos hβ_s hs
        have hsum_ins : 0 < β a + ∑ m ∈ s, β m := add_pos hβ_a hsum_s
        set S := ∑ m ∈ s, β m
        set t := S / (β a + S)
        have ht0 : 0 < t := div_pos hsum_s hsum_ins
        have ht1 : t < 1 := (div_lt_one hsum_ins).mpr (lt_add_of_pos_left S hβ_a)
        have h1t : 1 - t = β a / (β a + S) := by dsimp only [t]; field_simp [hsum_ins.ne']; ring
        have hcm_eq : (insert a s).centerMass β pts =
            (1 - t) • pts a + t • s.centerMass β pts := by
          simp only [Finset.centerMass, Finset.sum_insert ha, h1t]
          dsimp only [t, S]
          rw [smul_add, smul_smul, smul_smul]; congr 1
          · congr 1; ring
          · congr 1; have h1 := hsum_s.ne'; have h2 := hsum_ins.ne'
            rw [inv_eq_one_div, inv_eq_one_div, div_mul_div_comm,
              div_eq_div_iff h2 (mul_ne_zero h2 h1)]; ring
        rw [hcm_eq]
        exact LexLt.comb_lt_of_both_lt hc_conv (hpts a (Finset.mem_insert_self a s))
          (hX₀_conv.centerMass_mem (fun m hm ↦ (hβ_s m hm).le) hsum_s
            (fun m hm ↦ hpts m (Finset.mem_insert_of_mem hm)))
          (hlt a (Finset.mem_insert_self a s))
          (ih hs hβ_s (fun m hm ↦ hpts m (Finset.mem_insert_of_mem hm))
            (fun m hm ↦ hlt m (Finset.mem_insert_of_mem hm))) ht0 ht1
      · rw [Finset.not_nonempty_iff_eq_empty] at hs; subst hs
        simpa [Finset.centerMass_singleton _ _ (hβ a (Finset.mem_singleton_self a)).ne'] using
          hlt a (Finset.mem_singleton_self a)

/-- Nested stagewise argmin sets `K_0 ⊇ K_1 ⊇ ... ⊇ K_d` for lexicographic minimization on `K`. -/
@[expose] noncomputable def lexStageSet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (A : AffineSubspace ℝ E) (c : E → ℝ) (K : Set E) : ℕ → Set E
  | 0 => {x ∈ K | IsMinOn c K x}
  | r + 1 =>
      if hr : r < Module.finrank ℝ A.direction then
        {x ∈ lexStageSet A c K r |
          IsMinOn (fun y ↦ affineSubspaceCoord A y ⟨r, hr⟩) (lexStageSet A c K r) x}
      else
        lexStageSet A c K r

/-- Stage `0` of `lexStageSet` is `{x ∈ K | IsMinOn c K x}`. -/
theorem lexStageSet_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (A : AffineSubspace ℝ E) (c : E → ℝ) (K : Set E) :
    lexStageSet A c K 0 = {x ∈ K | IsMinOn c K x} :=
  rfl

/-- Stage `r + 1` of `lexStageSet` for `r < Module.finrank ℝ A.direction`. -/
theorem lexStageSet_succ_of_lt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (A : AffineSubspace ℝ E) (c : E → ℝ) (K : Set E) {r : ℕ}
    (hr : r < Module.finrank ℝ A.direction) :
    lexStageSet A c K (r + 1) =
      {x ∈ lexStageSet A c K r |
        IsMinOn (fun y ↦ affineSubspaceCoord A y ⟨r, hr⟩) (lexStageSet A c K r) x} := by
  dsimp only [lexStageSet]; split_ifs; rfl

/-- Antitonicity `lexStageSet A c K r₂ ⊆ lexStageSet A c K r₁` for `r₁ ≤ r₂`. -/
theorem lexStageSet_anti {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (A : AffineSubspace ℝ E) (c : E → ℝ) (K : Set E) {r₁ r₂ : ℕ}
    (h : r₁ ≤ r₂) :
    lexStageSet A c K r₂ ⊆ lexStageSet A c K r₁ := by
  induction h with
  | refl => exact Subset.rfl
  | @step m _ ih =>
      refine Subset.trans ?_ ih
      dsimp only [lexStageSet]; split_ifs
      · exact fun _ hx ↦ hx.1
      · exact Subset.rfl

/-- Every stage `lexStageSet A c K r` is a subset of `K`. -/
theorem lexStageSet_subset {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (A : AffineSubspace ℝ E) (c : E → ℝ) (K : Set E) (r : ℕ) :
    lexStageSet A c K r ⊆ K :=
  (lexStageSet_anti A c K (Nat.zero_le r)).trans (fun _ hx ↦ hx.1)

/-- Compactness of `lexStageSet A c K r` when `K` is compact and `c` is continuous on `E`. -/
theorem isCompact_lexStageSet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (A : AffineSubspace ℝ E) {c : E → ℝ} (hc : Continuous c)
    {K : Set E} (hK : IsCompact K) (r : ℕ) :
    IsCompact (lexStageSet A c K r) := by
  induction r with
  | zero =>
      have heq : lexStageSet A c K 0 = K ∩ ⋂ y ∈ K, {x | c x ≤ c y} := by
        ext x; simp [lexStageSet_zero, IsMinOn, IsMinFilter]
      rw [heq]
      exact hK.inter_right (isClosed_iInter fun y ↦ isClosed_iInter fun _ ↦
        isClosed_le hc continuous_const)
  | succ r ih =>
      dsimp only [lexStageSet]; split_ifs with hr
      · have heq : {x ∈ lexStageSet A c K r |
            IsMinOn (fun y ↦ affineSubspaceCoord A y ⟨r, hr⟩) (lexStageSet A c K r) x} =
            lexStageSet A c K r ∩ ⋂ y ∈ lexStageSet A c K r,
              {x | affineSubspaceCoord A x ⟨r, hr⟩ ≤ affineSubspaceCoord A y ⟨r, hr⟩} := by
          ext x; simp [IsMinOn, IsMinFilter]
        rw [heq]
        exact ih.inter_right (isClosed_iInter fun y ↦ isClosed_iInter fun _ ↦
          isClosed_le (continuous_affineSubspaceCoord_apply A ⟨r, hr⟩) continuous_const)
      · exact ih

/-- Nonemptiness of `lexStageSet A c K r` when `K` is nonempty and compact and `c` is continuous. -/
theorem nonempty_lexStageSet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (A : AffineSubspace ℝ E) {c : E → ℝ} (hc : Continuous c)
    {K : Set E} (hK_compact : IsCompact K) (hK_ne : K.Nonempty) (r : ℕ) :
    (lexStageSet A c K r).Nonempty := by
  induction r with
  | zero => exact hK_compact.exists_isMinOn hK_ne hc.continuousOn
  | succ r ih =>
      dsimp only [lexStageSet]; split_ifs with hr
      · exact (isCompact_lexStageSet A hc hK_compact r).exists_isMinOn ih
          (continuous_affineSubspaceCoord_apply A ⟨r, hr⟩).continuousOn
      · exact ih

/-- At stage `d = Module.finrank ℝ A.direction`, `lexStageSet A c K d` is a subsingleton when
`K ⊆ (A : Set E)`. -/
theorem subsingleton_lexStageSet_finrank {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (A : AffineSubspace ℝ E) (c : E → ℝ) {K : Set E}
    (hK_sub : K ⊆ (A : Set E)) :
    (lexStageSet A c K (Module.finrank ℝ A.direction)).Subsingleton := by
  intro u hu v hv
  refine affineSubspaceCoord_injOn A (hK_sub (lexStageSet_subset A c K _ hu))
    (hK_sub (lexStageSet_subset A c K _ hv)) (funext fun r ↦ ?_)
  have hu_succ := lexStageSet_anti A c K (Nat.succ_le_of_lt r.2) hu
  have hv_succ := lexStageSet_anti A c K (Nat.succ_le_of_lt r.2) hv
  rw [lexStageSet_succ_of_lt A c K r.2] at hu_succ hv_succ
  exact le_antisymm (hu_succ.2 hv_succ.1) (hv_succ.2 hu_succ.1)

/-- Canonical lexicographic minimizer on `K : Set E` (defaulting to `xDef` when empty). -/
noncomputable def lexSetMinimizer {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (A : AffineSubspace ℝ E) (c : E → ℝ) (xDef : E) (K : Set E) : E := by
  classical
  exact if h : (lexStageSet A c K (Module.finrank ℝ A.direction)).Nonempty then h.some else xDef

@[simp] theorem lexSetMinimizer_empty {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (A : AffineSubspace ℝ E) (c : E → ℝ) (xDef : E) :
    lexSetMinimizer A c xDef ∅ = xDef := by
  dsimp only [lexSetMinimizer]; classical
  split_ifs with h
  · obtain ⟨x, hx⟩ := h; exact False.elim (lexStageSet_subset A c ∅ _ hx)
  · rfl

/-- Membership of `lexSetMinimizer A c xDef K` in `lexStageSet A c K d`. -/
theorem lexSetMinimizer_mem_lexStageSet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (A : AffineSubspace ℝ E) {c : E → ℝ} (xDef : E) (hc : Continuous c)
    {K : Set E} (hK_compact : IsCompact K) (hK_ne : K.Nonempty) :
    lexSetMinimizer A c xDef K ∈ lexStageSet A c K (Module.finrank ℝ A.direction) := by
  dsimp only [lexSetMinimizer]; classical
  have hne := nonempty_lexStageSet A hc hK_compact hK_ne (Module.finrank ℝ A.direction)
  split_ifs; exact hne.some_mem

/-- Singleton characterization `lexStageSet A c K d = {lexSetMinimizer A c xDef K}`. -/
theorem lexStageSet_finrank_eq_singleton {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (A : AffineSubspace ℝ E) {c : E → ℝ} (xDef : E) (hc : Continuous c)
    {K : Set E} (hK_sub : K ⊆ (A : Set E)) (hK_compact : IsCompact K) (hK_ne : K.Nonempty) :
    lexStageSet A c K (Module.finrank ℝ A.direction) = {lexSetMinimizer A c xDef K} :=
  (subsingleton_lexStageSet_finrank A c hK_sub).eq_singleton_of_mem
    (lexSetMinimizer_mem_lexStageSet A xDef hc hK_compact hK_ne)

/-- Feasibility and `c`-optimality of `lexSetMinimizer A c xDef K` on nonempty compact `K`. -/
theorem lexSetMinimizer_mem_and_isMinOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (A : AffineSubspace ℝ E) {c : E → ℝ} (xDef : E) (hc : Continuous c)
    {K : Set E} (hK_compact : IsCompact K) (hK_ne : K.Nonempty) :
    lexSetMinimizer A c xDef K ∈ K ∧ IsMinOn c K (lexSetMinimizer A c xDef K) :=
  lexStageSet_anti A c K (Nat.zero_le _)
    (lexSetMinimizer_mem_lexStageSet A xDef hc hK_compact hK_ne)

/-- Unique `LexLt A c`-minimality of `x* := lexSetMinimizer A c xDef K` on `K`. -/
theorem lexSetMinimizer_lexLt_of_ne {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (A : AffineSubspace ℝ E) {c : E → ℝ} (xDef : E) (hc : Continuous c)
    {K : Set E} (hK_sub : K ⊆ (A : Set E)) (hK_compact : IsCompact K) (hK_ne : K.Nonempty)
    {y : E} (hy : y ∈ K) (hne : y ≠ lexSetMinimizer A c xDef K) :
    LexLt A c (lexSetMinimizer A c xDef K) y := by
  set xStar := lexSetMinimizer A c xDef K
  have hxStar_stage : xStar ∈ lexStageSet A c K (Module.finrank ℝ A.direction) :=
    lexSetMinimizer_mem_lexStageSet A xDef hc hK_compact hK_ne
  rcases LexLt.trichotomy_on A c (hK_sub (lexStageSet_subset A c K _ hxStar_stage)) (hK_sub hy) with
    hlt | heq | hgt
  · exact hlt
  · exact False.elim (hne heq.symm)
  · exfalso
    obtain ⟨r, heq_prefix, hlt_r⟩ := hgt
    have hxStar0 : xStar ∈ lexStageSet A c K 0 :=
      lexStageSet_anti A c K (Nat.zero_le _) hxStar_stage
    cases r using Fin.cases with
    | zero =>
        have hc_le : c xStar ≤ c y := hxStar0.2 hy
        simp only [lexTuple_zero] at hlt_r; linarith
    | succ j =>
        have hy_in_stage : ∀ k ≤ j.1, y ∈ lexStageSet A c K k := by
          intro k hk
          induction k with
          | zero =>
              have hc_eq : c y = c xStar := heq_prefix 0 (Fin.succ_pos j)
              exact ⟨hy, fun z hz ↦ hc_eq.trans_le (hxStar0.2 hz)⟩
          | succ m ih =>
              have hm_lt_d : m < Module.finrank ℝ A.direction :=
                Nat.lt_of_le_of_lt (Nat.le_of_succ_le hk) j.2
              have hxStar_m1 := lexStageSet_anti A c K (Nat.succ_le_of_lt hm_lt_d) hxStar_stage
              rw [lexStageSet_succ_of_lt A c K hm_lt_d] at hxStar_m1 ⊢
              have hcoord_eq : affineSubspaceCoord A y ⟨m, hm_lt_d⟩ =
                  affineSubspaceCoord A xStar ⟨m, hm_lt_d⟩ :=
                heq_prefix (Fin.succ ⟨m, hm_lt_d⟩) (Fin.succ_lt_succ_iff.mpr (Fin.mk_lt_mk.mpr hk))
              exact ⟨ih (Nat.le_of_succ_le hk), fun z hz ↦ hcoord_eq.trans_le (hxStar_m1.2 hz)⟩
        have hxStar_succ := lexStageSet_anti A c K (Nat.succ_le_of_lt j.2) hxStar_stage
        rw [lexStageSet_succ_of_lt A c K j.2] at hxStar_succ
        have hcoord_le : affineSubspaceCoord A xStar j ≤ affineSubspaceCoord A y j :=
          hxStar_succ.2 (hy_in_stage j.1 le_rfl)
        simp only [lexTuple_succ] at hlt_r; linarith

/-- Converse uniqueness: any `x ∈ K` strictly dominating all `y ∈ K \ {x}` under `LexLt A c`
coincides with `lexSetMinimizer A c xDef K`. -/
theorem eq_lexSetMinimizer_of_forall_lexLt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (A : AffineSubspace ℝ E) {c : E → ℝ} (xDef : E) (hc : Continuous c)
    {K : Set E} (hK_sub : K ⊆ (A : Set E)) (hK_compact : IsCompact K) {x : E} (hx : x ∈ K)
    (hmin : ∀ y ∈ K, y ≠ x → LexLt A c x y) :
    x = lexSetMinimizer A c xDef K := by
  by_contra hne
  have hK_ne : K.Nonempty := ⟨x, hx⟩
  exact LexLt.asym
    (hmin _ (lexSetMinimizer_mem_and_isMinOn A xDef hc hK_compact hK_ne).1 (Ne.symm hne))
    (lexSetMinimizer_lexLt_of_ne A xDef hc hK_sub hK_compact hK_ne hx hne)

end LexicographicSolver

/-! ### 3. Canonical lexicographic scenario solver, consistency, compression, and measurability -/

section ScenarioLexSolver

/-- Canonical lexicographic convex scenario solver on `s : Finset ι` (defaulting to `xDef`). -/
@[expose] noncomputable def lexScenarioSolver {E Ξ ι : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (A : AffineSubspace ℝ E) (X₀ : Set E)
    (Xset : Ξ → Set E) (c : E → ℝ) (xDef : E) (s : Finset ι) (ω : ι → Ξ) : E :=
  lexSetMinimizer A c xDef (scenarioFeasibleSet X₀ Xset s ω)

/-- Unfolded definition of `PaperLib.Optimization.lexScenarioSolver`. -/
theorem lexScenarioSolver_def {E Ξ ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (A : AffineSubspace ℝ E) (X₀ : Set E) (Xset : Ξ → Set E)
    (c : E → ℝ) (xDef : E) (s : Finset ι) (ω : ι → Ξ) :
    lexScenarioSolver A X₀ Xset c xDef s ω =
      lexSetMinimizer A c xDef (scenarioFeasibleSet X₀ Xset s ω) := rfl

/-- Canonical lexicographic convex sample solver on `Fin M` samples `ω : Fin M → Ξ`. -/
@[expose] noncomputable def lexSampleSolver {E Ξ : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (A : AffineSubspace ℝ E) (X₀ : Set E)
    (Xset : Ξ → Set E) (c : E → ℝ) (xDef : E) (M : ℕ) (ω : Fin M → Ξ) : E :=
  lexScenarioSolver A X₀ Xset c xDef Finset.univ ω

/-- Unfolded definition of `PaperLib.Optimization.lexSampleSolver`. -/
theorem lexSampleSolver_def {E Ξ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (A : AffineSubspace ℝ E) (X₀ : Set E) (Xset : Ξ → Set E)
    (c : E → ℝ) (xDef : E) (M : ℕ) (ω : Fin M → Ξ) :
    lexSampleSolver A X₀ Xset c xDef M ω =
      lexScenarioSolver A X₀ Xset c xDef Finset.univ ω := rfl

/-- Default value `xDef` when `scenarioFeasibleSet X₀ Xset s ω` is empty. -/
theorem lexScenarioSolver_of_not_nonempty {E Ξ ι : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (A : AffineSubspace ℝ E) (X₀ : Set E)
    (Xset : Ξ → Set E) (c : E → ℝ) (xDef : E) (s : Finset ι) (ω : ι → Ξ)
    (hnot : ¬(scenarioFeasibleSet X₀ Xset s ω).Nonempty) :
    lexScenarioSolver A X₀ Xset c xDef s ω = xDef := by
  rw [lexScenarioSolver_def, Set.not_nonempty_iff_eq_empty.mp hnot, lexSetMinimizer_empty]

/-- Scenario feasibility and `c`-optimality of `lexScenarioSolver` on nonempty feasible sets. -/
theorem lexScenarioSolver_mem_and_isMinOn {E Ξ ι : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (A : AffineSubspace ℝ E) {X₀ : Set E}
    {Xset : Ξ → Set E} {c : E → ℝ} (xDef : E) {s : Finset ι} {ω : ι → Ξ}
    (hX₀_compact : IsCompact X₀) (hXset_closed : ∀ i ∈ s, IsClosed (Xset (ω i)))
    (hc : Continuous c) (hfeas : (scenarioFeasibleSet X₀ Xset s ω).Nonempty) :
    lexScenarioSolver A X₀ Xset c xDef s ω ∈ scenarioFeasibleSet X₀ Xset s ω ∧
      IsMinOn c (scenarioFeasibleSet X₀ Xset s ω) (lexScenarioSolver A X₀ Xset c xDef s ω) :=
  lexSetMinimizer_mem_and_isMinOn A xDef hc
    (isCompact_scenarioFeasibleSet hX₀_compact hXset_closed) hfeas

/-- Scenario feasibility of `lexScenarioSolver` on nonempty `scenarioFeasibleSet X₀ Xset s ω`. -/
theorem lexScenarioSolver_mem_scenarioFeasibleSet {E Ξ ι : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (A : AffineSubspace ℝ E) {X₀ : Set E}
    {Xset : Ξ → Set E} {c : E → ℝ} (xDef : E) {s : Finset ι} {ω : ι → Ξ}
    (hX₀_compact : IsCompact X₀) (hXset_closed : ∀ i ∈ s, IsClosed (Xset (ω i)))
    (hc : Continuous c) (hfeas : (scenarioFeasibleSet X₀ Xset s ω).Nonempty) :
    lexScenarioSolver A X₀ Xset c xDef s ω ∈ scenarioFeasibleSet X₀ Xset s ω :=
  (lexScenarioSolver_mem_and_isMinOn A xDef hX₀_compact hXset_closed hc hfeas).1

/-- Objective optimality `IsMinOn c (scenarioFeasibleSet X₀ Xset s ω)` of `lexScenarioSolver`. -/
theorem lexScenarioSolver_isMinOn {E Ξ ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (A : AffineSubspace ℝ E) {X₀ : Set E} {Xset : Ξ → Set E}
    {c : E → ℝ} (xDef : E) {s : Finset ι} {ω : ι → Ξ} (hX₀_compact : IsCompact X₀)
    (hXset_closed : ∀ i ∈ s, IsClosed (Xset (ω i))) (hc : Continuous c)
    (hfeas : (scenarioFeasibleSet X₀ Xset s ω).Nonempty) :
    IsMinOn c (scenarioFeasibleSet X₀ Xset s ω) (lexScenarioSolver A X₀ Xset c xDef s ω) :=
  (lexScenarioSolver_mem_and_isMinOn A xDef hX₀_compact hXset_closed hc hfeas).2

/-- Permutation invariance of `lexSampleSolver`. -/
theorem lexSampleSolver_perm {E Ξ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (A : AffineSubspace ℝ E) (X₀ : Set E) (Xset : Ξ → Set E)
    (c : E → ℝ) (xDef : E) (M : ℕ) (ω : Fin M → Ξ) (σ : Equiv.Perm (Fin M)) :
    lexSampleSolver A X₀ Xset c xDef M (ω ∘ σ) = lexSampleSolver A X₀ Xset c xDef M ω := by
  simp only [lexSampleSolver_def, lexScenarioSolver_def]; congr 1; ext x
  simp only [mem_scenarioFeasibleSet_iff, Finset.mem_univ, forall_true_left, Function.comp_apply]
  exact and_congr_right fun _ ↦ ⟨fun h i ↦ by simpa using h (σ.symm i), fun h i ↦ h (σ i)⟩

/-- Consistency under adding satisfied scenarios: if `s₁ ⊆ s₂`,
`(scenarioFeasibleSet X₀ Xset s₁ ω).Nonempty`, and
`lexScenarioSolver A X₀ Xset c xDef s₁ ω ∈ scenarioFeasibleSet X₀ Xset s₂ ω`, then
`lexScenarioSolver A X₀ Xset c xDef s₂ ω = lexScenarioSolver A X₀ Xset c xDef s₁ ω`. -/
theorem lexScenarioSolver_eq_of_subset_of_mem {E Ξ ι : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (A : AffineSubspace ℝ E) {X₀ : Set E}
    {Xset : Ξ → Set E} {c : E → ℝ} (xDef : E) {s₁ s₂ : Finset ι} {ω : ι → Ξ}
    (hsub : s₁ ⊆ s₂) (hX₀_sub : X₀ ⊆ (A : Set E)) (hX₀_compact : IsCompact X₀)
    (hXset_closed : ∀ i ∈ s₂, IsClosed (Xset (ω i))) (hc : Continuous c)
    (hfeas₁ : (scenarioFeasibleSet X₀ Xset s₁ ω).Nonempty)
    (hmem₂ : lexScenarioSolver A X₀ Xset c xDef s₁ ω ∈ scenarioFeasibleSet X₀ Xset s₂ ω) :
    lexScenarioSolver A X₀ Xset c xDef s₂ ω = lexScenarioSolver A X₀ Xset c xDef s₁ ω := by
  refine (eq_lexSetMinimizer_of_forall_lexLt A xDef hc
    (fun _ hx ↦ hX₀_sub (mem_scenarioFeasibleSet_iff.mp hx).1)
    (isCompact_scenarioFeasibleSet hX₀_compact hXset_closed) hmem₂ fun y hy hne ↦ ?_).symm
  exact lexSetMinimizer_lexLt_of_ne A xDef hc
    (fun _ hx ↦ hX₀_sub (mem_scenarioFeasibleSet_iff.mp hx).1)
    (isCompact_scenarioFeasibleSet hX₀_compact (fun i hi ↦ hXset_closed i (hsub hi)))
    hfeas₁ (scenarioFeasibleSet_anti hsub hy) hne

/-- Lexicographic support scenario finset on `s : Finset ι`. -/
noncomputable def lexSupportFinset {E Ξ ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (A : AffineSubspace ℝ E) (X₀ : Set E) (Xset : Ξ → Set E)
    (c : E → ℝ) (xDef : E) (s : Finset ι) (ω : ι → Ξ) : Finset ι := by
  classical
  exact s.filter fun i ↦
    lexScenarioSolver A X₀ Xset c xDef (s.erase i) ω ≠ lexScenarioSolver A X₀ Xset c xDef s ω

/-- Lexicographic support scenario finset on `Fin M` samples. -/
noncomputable def lexSampleSupportFinset {E Ξ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (A : AffineSubspace ℝ E) (X₀ : Set E) (Xset : Ξ → Set E)
    (c : E → ℝ) (xDef : E) (M : ℕ) (ω : Fin M → Ξ) : Finset (Fin M) :=
  lexSupportFinset A X₀ Xset c xDef Finset.univ ω

@[simp] theorem mem_lexSupportFinset_iff {E Ξ ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq ι] {A : AffineSubspace ℝ E} {X₀ : Set E}
    {Xset : Ξ → Set E} {c : E → ℝ} {xDef : E} {s : Finset ι} {ω : ι → Ξ} {i : ι} :
    i ∈ lexSupportFinset A X₀ Xset c xDef s ω ↔
      i ∈ s ∧ lexScenarioSolver A X₀ Xset c xDef (s.erase i) ω ≠
        lexScenarioSolver A X₀ Xset c xDef s ω := by
  dsimp only [lexSupportFinset]; classical
  rw [Finset.mem_filter]; refine and_congr_right fun _ ↦ ?_
  obtain rfl : Classical.decEq ι = ‹DecidableEq ι› := Subsingleton.elim _ _; rfl

/-- `lexSupportFinset` is a subset of `s`. -/
theorem lexSupportFinset_subset {E Ξ ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (A : AffineSubspace ℝ E) (X₀ : Set E) (Xset : Ξ → Set E)
    (c : E → ℝ) (xDef : E) (s : Finset ι) (ω : ι → Ξ) :
    lexSupportFinset A X₀ Xset c xDef s ω ⊆ s := by
  classical
  exact fun _ hi ↦ (mem_lexSupportFinset_iff.mp hi).1

/-- Every strict-improvement support scenario belongs to `lexSupportFinset`. -/
theorem supportScenarioFinset_subset_lexSupportFinset {E Ξ ι : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (A : AffineSubspace ℝ E) {X₀ : Set E}
    {Xset : Ξ → Set E} {c : E → ℝ} (xDef : E) {s : Finset ι} {ω : ι → Ξ}
    (hX₀_compact : IsCompact X₀) (hXset_closed : ∀ i ∈ s, IsClosed (Xset (ω i)))
    (hc : Continuous c) (hfeas : (scenarioFeasibleSet X₀ Xset s ω).Nonempty) :
    supportScenarioFinset X₀ Xset c s ω ⊆ lexSupportFinset A X₀ Xset c xDef s ω := by
  classical
  intro i hi
  obtain ⟨his, x, hx_erase, hlt⟩ := isSupportScenario_iff.mp (mem_supportScenarioFinset_iff.mp hi)
  obtain ⟨hxStar_mem, hxStar_min⟩ :=
    lexScenarioSolver_mem_and_isMinOn A xDef hX₀_compact hXset_closed hc hfeas
  have hsInf : sInf (c '' scenarioFeasibleSet X₀ Xset s ω) =
      c (lexScenarioSolver A X₀ Xset c xDef s ω) :=
    IsLeast.csInf_eq ⟨mem_image_of_mem c hxStar_mem, by rintro _ ⟨y, hy, rfl⟩; exact hxStar_min hy⟩
  rw [hsInf] at hlt
  have hle : c (lexScenarioSolver A X₀ Xset c xDef (s.erase i) ω) ≤ c x :=
    lexScenarioSolver_isMinOn A xDef hX₀_compact
      (fun j hj ↦ hXset_closed j (Finset.mem_of_mem_erase hj)) hc ⟨x, hx_erase⟩ hx_erase
  refine mem_lexSupportFinset_iff.mpr ⟨his, fun heq ↦ ?_⟩; rw [heq] at hle; linarith

/-- Calafiore--Campi / Campi--Garatti lexicographic support bound:
`(lexSupportFinset A X₀ Xset c xDef s ω).card ≤ Module.finrank ℝ A.direction`. -/
theorem card_lexSupportFinset_le_finrank {E Ξ ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (A : AffineSubspace ℝ E) {X₀ : Set E} {Xset : Ξ → Set E}
    {c : E → ℝ} (xDef : E) {s : Finset ι} {ω : ι → Ξ} (hX₀_sub : X₀ ⊆ (A : Set E))
    (hX₀_conv : Convex ℝ X₀) (hX₀_compact : IsCompact X₀)
    (hXset_conv : ∀ i ∈ s, Convex ℝ (Xset (ω i)))
    (hXset_closed : ∀ i ∈ s, IsClosed (Xset (ω i)))
    (hc_conv : ConvexOn ℝ X₀ c) (hc_cont : Continuous c)
    (hfeas : (scenarioFeasibleSet X₀ Xset s ω).Nonempty) :
    (lexSupportFinset A X₀ Xset c xDef s ω).card ≤ Module.finrank ℝ A.direction := by
  classical
  set d := Module.finrank ℝ A.direction
  by_contra hlt; push Not at hlt
  obtain ⟨t, ht_sub, ht_card⟩ := Finset.exists_subset_card_eq hlt
  let idx : Fin (d + 1) → ι := fun k ↦ ((t.equivFinOfCardEq ht_card).symm k).1
  have hidx_inj : Function.Injective idx := fun k₁ k₂ heq ↦
    (t.equivFinOfCardEq ht_card).symm.injective (Subtype.ext heq)
  set xStar := lexScenarioSolver A X₀ Xset c xDef s ω
  have hxStar_feas := lexScenarioSolver_mem_scenarioFeasibleSet A xDef hX₀_compact hXset_closed
    hc_cont hfeas
  obtain ⟨hxStar_X₀, _⟩ := mem_scenarioFeasibleSet_iff.mp hxStar_feas
  let y : Fin (d + 1) → E := fun k ↦ lexScenarioSolver A X₀ Xset c xDef (s.erase (idx k)) ω
  have hy_feas : ∀ k, y k ∈ scenarioFeasibleSet X₀ Xset (s.erase (idx k)) ω := fun k ↦
    lexScenarioSolver_mem_scenarioFeasibleSet A xDef hX₀_compact
      (fun j hj ↦ hXset_closed j (Finset.mem_of_mem_erase hj)) hc_cont
      ⟨xStar, scenarioFeasibleSet_erase_superset X₀ Xset s ω (idx k) hxStar_feas⟩
  have hy_X₀ : ∀ k, y k ∈ X₀ := fun k ↦ (mem_scenarioFeasibleSet_iff.mp (hy_feas k)).1
  have hy_lt : ∀ k : Fin (d + 1), LexLt A c (y k) xStar := fun k ↦
    lexSetMinimizer_lexLt_of_ne A xDef hc_cont
      (fun _ hx ↦ hX₀_sub (mem_scenarioFeasibleSet_iff.mp hx).1)
      (isCompact_scenarioFeasibleSet hX₀_compact
        (fun j hj ↦ hXset_closed j (Finset.mem_of_mem_erase hj)))
      ⟨xStar, scenarioFeasibleSet_erase_superset X₀ Xset s ω (idx k) hxStar_feas⟩
      (scenarioFeasibleSet_erase_superset X₀ Xset s ω (idx k) hxStar_feas)
      (mem_lexSupportFinset_iff.mp (ht_sub ((t.equivFinOfCardEq ht_card).symm k).2)).2.symm
  obtain ⟨I, J, α, β, hI_ne, hJ_ne, hdisj, h0_not_J, hα_pos, hβ_pos, hradon⟩ :=
    exists_radon_split_of_affineSubspace (hX₀_sub hxStar_X₀) (fun k ↦ hX₀_sub (hy_X₀ k))
  let z : E := J.centerMass β (Fin.cases xStar y)
  have hz_feas : z ∈ scenarioFeasibleSet X₀ Xset s ω :=
    radon_centerMass_mem_scenarioFeasibleSet hX₀_conv hXset_conv hxStar_feas hidx_inj hy_X₀
      (fun k j hjs hne ↦
        (mem_scenarioFeasibleSet_iff.mp (hy_feas k)).2 j (Finset.mem_erase.mpr ⟨hne, hjs⟩))
      hI_ne hJ_ne hdisj h0_not_J hα_pos hβ_pos hradon
  have hz_lt : LexLt A c z xStar :=
    LexLt.centerMass_lt_of_forall_lt hX₀_conv hc_conv hJ_ne hβ_pos
      (fun m _ ↦ Fin.cases hxStar_X₀ hy_X₀ m) fun m hmJ ↦
        Fin.cases (fun hm0 ↦ False.elim (h0_not_J hm0)) (fun k _ ↦ hy_lt k) m hmJ
  by_cases hzx : z = xStar
  · rw [hzx] at hz_lt; exact LexLt.irrefl A c xStar hz_lt
  · exact LexLt.asym hz_lt (lexSetMinimizer_lexLt_of_ne A xDef hc_cont
      (fun _ hx ↦ hX₀_sub (mem_scenarioFeasibleSet_iff.mp hx).1)
      (isCompact_scenarioFeasibleSet hX₀_compact hXset_closed) hfeas hz_feas hzx)

/-- Canonical greedy lexicographic compression subset on linearly ordered index types `ι`:
starting from `s`, iterates through `s.sort (· ≤ ·)` and drops each element `i` whose removal from
the current subset preserves `lexScenarioSolver A X₀ Xset c xDef s ω`. -/
noncomputable def lexCompressionFinset {E Ξ ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [LinearOrder ι] (A : AffineSubspace ℝ E) (X₀ : Set E)
    (Xset : Ξ → Set E) (c : E → ℝ) (xDef : E) (s : Finset ι) (ω : ι → Ξ) : Finset ι :=
  let xStar := lexScenarioSolver A X₀ Xset c xDef s ω
  (s.sort (· ≤ ·)).foldl
    (fun R i ↦ by
      classical
      exact if lexScenarioSolver A X₀ Xset c xDef (R.erase i) ω = xStar then R.erase i else R)
    s

/-- Canonical greedy lexicographic compression subset on `Fin M` samples. -/
@[expose] noncomputable def lexSampleCompressionFinset {E Ξ : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (A : AffineSubspace ℝ E) (X₀ : Set E)
    (Xset : Ξ → Set E) (c : E → ℝ) (xDef : E) (M : ℕ) (ω : Fin M → Ξ) : Finset (Fin M) :=
  lexCompressionFinset A X₀ Xset c xDef Finset.univ ω

/-- `lexCompressionFinset` is a subset of `s`, preserves `lexScenarioSolver`, and retains every
`i ∈ lexCompressionFinset` as a lexicographic support scenario of `lexCompressionFinset`. -/
private theorem lexCompressionFinset_spec {E Ξ ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [LinearOrder ι] (A : AffineSubspace ℝ E) {X₀ : Set E}
    {Xset : Ξ → Set E} {c : E → ℝ} (xDef : E) {s : Finset ι} {ω : ι → Ξ}
    (hX₀_sub : X₀ ⊆ (A : Set E)) (hX₀_compact : IsCompact X₀)
    (hXset_closed : ∀ i ∈ s, IsClosed (Xset (ω i))) (hc : Continuous c)
    (hfeas : (scenarioFeasibleSet X₀ Xset s ω).Nonempty) :
    let R := lexCompressionFinset A X₀ Xset c xDef s ω
    R ⊆ s ∧
      lexScenarioSolver A X₀ Xset c xDef R ω = lexScenarioSolver A X₀ Xset c xDef s ω ∧
      lexSupportFinset A X₀ Xset c xDef R ω = R := by
  set xStar := lexScenarioSolver A X₀ Xset c xDef s ω
  have hxStar_s : xStar ∈ scenarioFeasibleSet X₀ Xset s ω :=
    lexScenarioSolver_mem_scenarioFeasibleSet A xDef hX₀_compact hXset_closed hc hfeas
  let step : Finset ι → ι → Finset ι := fun R i ↦ by
    classical
    exact if lexScenarioSolver A X₀ Xset c xDef (R.erase i) ω = xStar then R.erase i else R
  have hfold : ∀ (l : List ι) (R₀ : Finset ι),
      R₀ ⊆ s → lexScenarioSolver A X₀ Xset c xDef R₀ ω = xStar →
      (∀ i ∈ R₀, i ∉ l → lexScenarioSolver A X₀ Xset c xDef (R₀.erase i) ω ≠ xStar) →
      let R := l.foldl step R₀
      R ⊆ s ∧ lexScenarioSolver A X₀ Xset c xDef R ω = xStar ∧
        ∀ i ∈ R, lexScenarioSolver A X₀ Xset c xDef (R.erase i) ω ≠ xStar := by
    intro l
    induction l with
    | nil => intro R₀ hsub hsol hsupp; exact ⟨hsub, hsol, fun i hi ↦ hsupp i hi List.not_mem_nil⟩
    | cons a l ih =>
        intro R₀ hsub hsol hsupp
        dsimp only [List.foldl_cons]
        have hstep_sub : step R₀ a ⊆ R₀ := by
          dsimp only [step]; split_ifs
          · exact Finset.erase_subset a R₀
          · exact Subset.rfl
        have hstep_sol : lexScenarioSolver A X₀ Xset c xDef (step R₀ a) ω = xStar := by
          dsimp only [step]; split_ifs with h
          · exact h
          · exact hsol
        refine ih (step R₀ a) (hstep_sub.trans hsub) hstep_sol fun i hi hil heq ↦ ?_
        have hiR₀ : i ∈ R₀ := hstep_sub hi
        by_cases hia : i = a
        · subst hia; dsimp only [step] at hi heq; split_ifs at hi heq with h
          · exact Finset.notMem_erase i R₀ hi
          · exact h heq
        · have herase_sub := Finset.erase_subset_erase i hstep_sub
          have hcons := lexScenarioSolver_eq_of_subset_of_mem A xDef herase_sub hX₀_sub
            hX₀_compact (fun j hj ↦ hXset_closed j (hsub (Finset.mem_of_mem_erase hj))) hc
            ⟨xStar, scenarioFeasibleSet_anti
              (herase_sub.trans ((Finset.erase_subset i R₀).trans hsub)) hxStar_s⟩
            (by
              rw [heq]
              exact scenarioFeasibleSet_anti ((Finset.erase_subset i R₀).trans hsub) hxStar_s)
          exact hsupp i hiR₀ (by rw [List.mem_cons]; push Not; exact ⟨hia, hil⟩) (hcons.trans heq)
  obtain ⟨hR_sub, hR_sol, hR_supp⟩ := hfold (s.sort (· ≤ ·)) s Subset.rfl rfl
    (fun i hi hnot ↦ False.elim (hnot ((Finset.mem_sort (· ≤ ·)).mpr hi)))
  refine ⟨hR_sub, hR_sol, ?_⟩
  ext i; rw [mem_lexSupportFinset_iff]
  refine ⟨fun h ↦ h.1, fun hi ↦ ⟨hi, ?_⟩⟩
  change lexScenarioSolver A X₀ Xset c xDef (((s.sort (· ≤ ·)).foldl step s).erase i) ω ≠
    lexScenarioSolver A X₀ Xset c xDef ((s.sort (· ≤ ·)).foldl step s) ω
  rw [hR_sol]; exact hR_supp i hi

/-- `lexCompressionFinset` is a subset of `s`. -/
theorem lexCompressionFinset_subset {E Ξ ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [LinearOrder ι] (A : AffineSubspace ℝ E) {X₀ : Set E}
    {Xset : Ξ → Set E} {c : E → ℝ} (xDef : E) {s : Finset ι} {ω : ι → Ξ}
    (hX₀_sub : X₀ ⊆ (A : Set E)) (hX₀_compact : IsCompact X₀)
    (hXset_closed : ∀ i ∈ s, IsClosed (Xset (ω i))) (hc : Continuous c)
    (hfeas : (scenarioFeasibleSet X₀ Xset s ω).Nonempty) :
    lexCompressionFinset A X₀ Xset c xDef s ω ⊆ s :=
  (lexCompressionFinset_spec A xDef hX₀_sub hX₀_compact hXset_closed hc hfeas).1

/-- `lexCompressionFinset` preserves the optimal decision `lexScenarioSolver`. -/
theorem lexScenarioSolver_lexCompressionFinset {E Ξ ι : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [LinearOrder ι] (A : AffineSubspace ℝ E)
    {X₀ : Set E} {Xset : Ξ → Set E} {c : E → ℝ} (xDef : E) {s : Finset ι} {ω : ι → Ξ}
    (hX₀_sub : X₀ ⊆ (A : Set E)) (hX₀_compact : IsCompact X₀)
    (hXset_closed : ∀ i ∈ s, IsClosed (Xset (ω i))) (hc : Continuous c)
    (hfeas : (scenarioFeasibleSet X₀ Xset s ω).Nonempty) :
    lexScenarioSolver A X₀ Xset c xDef (lexCompressionFinset A X₀ Xset c xDef s ω) ω =
      lexScenarioSolver A X₀ Xset c xDef s ω :=
  (lexCompressionFinset_spec A xDef hX₀_sub hX₀_compact hXset_closed hc hfeas).2.1

/-- Every strict-improvement support scenario belongs to `lexCompressionFinset`. -/
theorem supportScenarioFinset_subset_lexCompressionFinset {E Ξ ι : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [LinearOrder ι] (A : AffineSubspace ℝ E)
    {X₀ : Set E} {Xset : Ξ → Set E} {c : E → ℝ} (xDef : E) {s : Finset ι} {ω : ι → Ξ}
    (hX₀_sub : X₀ ⊆ (A : Set E)) (hX₀_compact : IsCompact X₀)
    (hXset_closed : ∀ i ∈ s, IsClosed (Xset (ω i))) (hc : Continuous c)
    (hfeas : (scenarioFeasibleSet X₀ Xset s ω).Nonempty) :
    supportScenarioFinset X₀ Xset c s ω ⊆ lexCompressionFinset A X₀ Xset c xDef s ω := by
  classical
  intro i hi
  obtain ⟨_, x, hx_erase, hlt⟩ := isSupportScenario_iff.mp (mem_supportScenarioFinset_iff.mp hi)
  obtain ⟨hxStar_mem, hxStar_min⟩ :=
    lexScenarioSolver_mem_and_isMinOn A xDef hX₀_compact hXset_closed hc hfeas
  have hsInf : sInf (c '' scenarioFeasibleSet X₀ Xset s ω) =
      c (lexScenarioSolver A X₀ Xset c xDef s ω) :=
    IsLeast.csInf_eq ⟨mem_image_of_mem c hxStar_mem, by rintro _ ⟨y, hy, rfl⟩; exact hxStar_min hy⟩
  rw [hsInf] at hlt
  by_contra hnot
  have hR_sub := lexCompressionFinset_subset A xDef hX₀_sub hX₀_compact hXset_closed hc hfeas
  have hR_sol :=
    lexScenarioSolver_lexCompressionFinset A xDef hX₀_sub hX₀_compact hXset_closed hc hfeas
  have hmin_R := lexScenarioSolver_isMinOn A xDef hX₀_compact
    (fun j hj ↦ hXset_closed j (hR_sub hj)) hc ⟨_, scenarioFeasibleSet_anti hR_sub hxStar_mem⟩
  rw [hR_sol] at hmin_R
  have hle_x : c (lexScenarioSolver A X₀ Xset c xDef s ω) ≤ c x :=
    hmin_R (scenarioFeasibleSet_anti
      (fun j hj ↦ Finset.mem_erase.mpr ⟨fun hji : j = i ↦ hnot (hji ▸ hj), hR_sub hj⟩) hx_erase)
  linarith

/-- Helly compression cardinality bound: `(lexCompressionFinset A X₀ Xset c xDef s ω).card ≤
Module.finrank ℝ A.direction`. -/
theorem card_lexCompressionFinset_le_finrank {E Ξ ι : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [LinearOrder ι] (A : AffineSubspace ℝ E)
    {X₀ : Set E} {Xset : Ξ → Set E} {c : E → ℝ} (xDef : E) {s : Finset ι} {ω : ι → Ξ}
    (hX₀_sub : X₀ ⊆ (A : Set E)) (hX₀_conv : Convex ℝ X₀) (hX₀_compact : IsCompact X₀)
    (hXset_conv : ∀ i ∈ s, Convex ℝ (Xset (ω i)))
    (hXset_closed : ∀ i ∈ s, IsClosed (Xset (ω i)))
    (hc_conv : ConvexOn ℝ X₀ c) (hc_cont : Continuous c)
    (hfeas : (scenarioFeasibleSet X₀ Xset s ω).Nonempty) :
    (lexCompressionFinset A X₀ Xset c xDef s ω).card ≤ Module.finrank ℝ A.direction := by
  obtain ⟨hR_sub, _, hR_supp⟩ :=
    lexCompressionFinset_spec A xDef hX₀_sub hX₀_compact hXset_closed hc_cont hfeas
  have hxStar_mem := lexScenarioSolver_mem_scenarioFeasibleSet A xDef hX₀_compact hXset_closed
    hc_cont hfeas
  rw [← hR_supp]
  exact card_lexSupportFinset_le_finrank A xDef hX₀_sub hX₀_conv hX₀_compact
    (fun j hj ↦ hXset_conv j (hR_sub hj)) (fun j hj ↦ hXset_closed j (hR_sub hj))
    hc_conv hc_cont ⟨_, scenarioFeasibleSet_anti hR_sub hxStar_mem⟩

/-- Re-indexed `Fin`-sample Helly compression identity: evaluating `lexSampleSolver` on the
ordered subsample `k ↦ ω ((lexSampleCompressionFinset ... M ω).orderEmbOfFin rfl k)` reproduces
`lexSampleSolver A X₀ Xset c xDef M ω`. -/
theorem lexSampleSolver_orderEmbOfFin_lexSampleCompressionFinset {E Ξ : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (A : AffineSubspace ℝ E)
    {X₀ : Set E} {Xset : Ξ → Set E} {c : E → ℝ} (xDef : E) (M : ℕ) (ω : Fin M → Ξ)
    (hX₀_sub : X₀ ⊆ (A : Set E)) (hX₀_compact : IsCompact X₀)
    (hXset_closed : ∀ i : Fin M, IsClosed (Xset (ω i))) (hc : Continuous c)
    (hfeas : (scenarioFeasibleSet X₀ Xset Finset.univ ω).Nonempty) :
    let R := lexSampleCompressionFinset A X₀ Xset c xDef M ω
    lexSampleSolver A X₀ Xset c xDef R.card (fun k ↦ ω (R.orderEmbOfFin rfl k)) =
      lexSampleSolver A X₀ Xset c xDef M ω := by
  intro R
  have hfeas_eq :
      scenarioFeasibleSet X₀ Xset Finset.univ (fun k ↦ ω (R.orderEmbOfFin rfl k)) =
        scenarioFeasibleSet X₀ Xset R ω := by
    ext x
    simp only [mem_scenarioFeasibleSet_iff, Finset.mem_univ, forall_true_left]
    refine and_congr_right fun _ ↦ ⟨fun h i hi ↦ ?_,
      fun h k ↦ h _ (Finset.orderEmbOfFin_mem R rfl k)⟩
    have himg : i ∈ Finset.image (R.orderEmbOfFin rfl) Finset.univ := by
      rwa [Finset.image_orderEmbOfFin_univ]
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp himg
    exact h k
  calc lexSampleSolver A X₀ Xset c xDef R.card (fun k ↦ ω (R.orderEmbOfFin rfl k))
      = lexSetMinimizer A c xDef
          (scenarioFeasibleSet X₀ Xset Finset.univ (fun k ↦ ω (R.orderEmbOfFin rfl k))) := rfl
    _ = lexSetMinimizer A c xDef (scenarioFeasibleSet X₀ Xset R ω) := by rw [hfeas_eq]
    _ = lexScenarioSolver A X₀ Xset c xDef R ω := rfl
    _ = lexSampleSolver A X₀ Xset c xDef M ω :=
          lexScenarioSolver_lexCompressionFinset A xDef hX₀_sub hX₀_compact
            (fun i _ ↦ hXset_closed i) hc hfeas

/-- Closedness of `{ω : Fin M → Ξ | (scenarioFeasibleSet X₀ Xset Finset.univ ω ∩ F).Nonempty}`
for closed `F ⊆ E`, via closedness of coordinate projection along the compact fiber `X₀ ∩ F`. -/
private theorem isClosed_hit_scenarioFeasibleSet {E Ξ : Type*} [TopologicalSpace E]
    [TopologicalSpace Ξ] {X₀ : Set E} {Xset : Ξ → Set E} (hX₀_compact : IsCompact X₀)
    (hGraph : IsClosed {p : E × Ξ | p.1 ∈ Xset p.2}) {F : Set E} (hF : IsClosed F) (M : ℕ) :
    IsClosed {ω : Fin M → Ξ | (scenarioFeasibleSet X₀ Xset Finset.univ ω ∩ F).Nonempty} := by
  have : CompactSpace ↑(X₀ ∩ F) := isCompact_iff_compactSpace.mp (hX₀_compact.inter_right hF)
  let inc : Set ((Fin M → Ξ) × ↑(X₀ ∩ F)) := {q |
    ∀ i : Fin M, ((q.2 : E), q.1 i) ∈ {p : E × Ξ | p.1 ∈ Xset p.2}}
  have hinc_closed : IsClosed inc := by
    have heq : inc = ⋂ i : Fin M,
        (fun q : (Fin M → Ξ) × ↑(X₀ ∩ F) ↦ ((q.2 : E), q.1 i)) ⁻¹'
          {p : E × Ξ | p.1 ∈ Xset p.2} := by ext q; simp [inc]
    rw [heq]
    exact isClosed_iInter fun i ↦ hGraph.preimage
      ((continuous_subtype_val.comp continuous_snd).prodMk
        ((continuous_apply i).comp continuous_fst))
  have hproj : Prod.fst '' inc =
      {ω : Fin M → Ξ | (scenarioFeasibleSet X₀ Xset Finset.univ ω ∩ F).Nonempty} := by
    ext ω
    simp only [Set.mem_image, Prod.exists, exists_and_right, exists_eq_right, Subtype.exists,
      Set.mem_inter_iff, inc, Set.mem_ofPred_eq]
    exact ⟨fun ⟨x, ⟨hx₀, hxF⟩, hω⟩ ↦
        ⟨x, mem_scenarioFeasibleSet_iff.mpr ⟨hx₀, fun i _ ↦ hω i⟩, hxF⟩,
      fun ⟨x, hxfeas, hxF⟩ ↦ by
        obtain ⟨hx₀, hω⟩ := mem_scenarioFeasibleSet_iff.mp hxfeas
        exact ⟨x, ⟨hx₀, hxF⟩, fun i ↦ hω i (Finset.mem_univ i)⟩⟩
  rw [← hproj]
  exact isClosedMap_fst_of_compactSpace inc hinc_closed

/-- Borel measurability of `lexSampleSolver A X₀ Xset c xDef M : (Fin M → Ξ) → E` when `X₀` is
compact, `{p : E × Ξ | p.1 ∈ Xset p.2}` is closed, `c` is continuous, and `Ξ` is second-countable
with `OpensMeasurableSpace Ξ`. -/
theorem measurable_lexSampleSolver {E Ξ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [TopologicalSpace Ξ]
    [SecondCountableTopology Ξ] [MeasurableSpace Ξ] [OpensMeasurableSpace Ξ]
    {A : AffineSubspace ℝ E} {X₀ : Set E} {Xset : Ξ → Set E} {c : E → ℝ} (xDef : E)
    (hX₀_sub : X₀ ⊆ (A : Set E)) (hX₀_compact : IsCompact X₀)
    (hGraph : IsClosed {p : E × Ξ | p.1 ∈ Xset p.2}) (hc : Continuous c) (M : ℕ) :
    Measurable (lexSampleSolver A X₀ Xset c xDef M) := by
  classical
  set d := Module.finrank ℝ A.direction
  let Ωfeas : Set (Fin M → Ξ) := {ω | (scenarioFeasibleSet X₀ Xset Finset.univ ω).Nonempty}
  have hΩfeas_closed : IsClosed Ωfeas := by
    have heq : Ωfeas =
        {ω : Fin M → Ξ | (scenarioFeasibleSet X₀ Xset Finset.univ ω ∩ Set.univ).Nonempty} := by
      ext ω; simp [Ωfeas]
    rw [heq]; exact isClosed_hit_scenarioFeasibleSet hX₀_compact hGraph isClosed_univ M
  have hΩfeas_meas : MeasurableSet Ωfeas := hΩfeas_closed.measurableSet
  have hXset_closed_all : ∀ (ω : Fin M → Ξ) (i : Fin M), IsClosed (Xset (ω i)) := fun ω i ↦
    hGraph.preimage (continuous_id.prodMk continuous_const)
  let val : Fin (d + 1) → (Fin M → Ξ) → ℝ := fun q ω ↦
    lexTuple A c (lexSampleSolver A X₀ Xset c xDef M ω) q
  have hval_meas : ∀ (k : ℕ) (hk : k ≤ d), Measurable (val ⟨k, Nat.lt_succ_of_le hk⟩) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
        cases k with
        | zero =>
            intro hk0
            refine measurable_of_Iic fun t ↦ ?_
            have hsplit : val ⟨0, Nat.lt_succ_of_le hk0⟩ ⁻¹' Set.Iic t =
                (Ωfeas ∩
                  {ω | (scenarioFeasibleSet X₀ Xset Finset.univ ω ∩ {x | c x ≤ t}).Nonempty}) ∪
                  (Ωfeasᶜ ∩ {_ω | c xDef ≤ t}) := by
              ext ω
              simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_union, Set.mem_inter_iff,
                Set.mem_compl_iff, Set.mem_ofPred_eq, val]
              by_cases hω : ω ∈ Ωfeas
              · simp only [hω, true_and, not_true_eq_false, false_and, or_false]
                obtain ⟨hxStar_mem, hxStar_min⟩ := lexScenarioSolver_mem_and_isMinOn A xDef
                  hX₀_compact (fun i _ ↦ hXset_closed_all ω i) hc hω
                exact ⟨fun hle ↦ ⟨lexSampleSolver A X₀ Xset c xDef M ω, hxStar_mem, hle⟩,
                  fun ⟨x, hx_feas, hxt⟩ ↦ (hxStar_min hx_feas).trans hxt⟩
              · have hdef := lexScenarioSolver_of_not_nonempty A X₀ Xset c xDef Finset.univ ω hω
                simp [hω, lexSampleSolver_def, hdef]
            rw [hsplit]
            exact (hΩfeas_meas.inter (isClosed_hit_scenarioFeasibleSet hX₀_compact hGraph
              (isClosed_le hc continuous_const) M).measurableSet).union
              (hΩfeas_meas.compl.inter (MeasurableSet.const _))
        | succ r =>
            intro hsr
            have hr_lt : r < d := Nat.lt_of_succ_le hsr
            have hr_le : r ≤ d := Nat.le_of_succ_le hsr
            let idxUp : Fin (r + 1) → Fin (d + 1) := fun j ↦
              ⟨j.1, Nat.lt_succ_of_le ((Nat.le_of_lt_succ j.2).trans hr_le)⟩
            have hprev : ∀ j : Fin (r + 1), Measurable (val (idxUp j)) := fun j ↦
              ih j.1 j.2 ((Nat.le_of_lt_succ j.2).trans hr_le)
            refine measurable_of_Iic fun t ↦ ?_
            let coordFn : Fin (r + 1) → E → ℝ := fun j x ↦ lexTuple A c x (idxUp j)
            have hcoordFn_cont : ∀ j : Fin (r + 1), Continuous (coordFn j) := fun j ↦
              Fin.cases hc (fun j' ↦ continuous_affineSubspaceCoord_apply A
                ⟨j'.1, Nat.lt_of_lt_of_le j'.2 hr_le⟩) j
            let prevVal : Fin (r + 1) → (Fin M → Ξ) → ℝ := fun j ω ↦ val (idxUp j) ω
            let appSet : Set (Fin M → Ξ) :=
              ⋂ n : ℕ, ⋃ q : Fin (r + 1) → ℚ,
                ({ω | ∀ j : Fin (r + 1), (q j : ℝ) ≤ prevVal j ω + 1 / ((n : ℝ) + 1)} ∩
                  {ω | (scenarioFeasibleSet X₀ Xset Finset.univ ω ∩
                    {x | (∀ j : Fin (r + 1), coordFn j x ≤ (q j : ℝ)) ∧
                      affineSubspaceCoord A x ⟨r, hr_lt⟩ ≤ t}).Nonempty})
            have happSet_meas : MeasurableSet appSet := by
              refine MeasurableSet.iInter fun n ↦ MeasurableSet.iUnion fun q ↦
                MeasurableSet.inter ?_ ?_
              · have heq : {ω | ∀ j : Fin (r + 1), (q j : ℝ) ≤ prevVal j ω + 1 / ((n : ℝ) + 1)} =
                    ⋂ j : Fin (r + 1), {ω | (q j : ℝ) ≤ prevVal j ω + 1 / ((n : ℝ) + 1)} := by
                  ext ω; simp
                rw [heq]
                exact MeasurableSet.iInter fun j ↦
                  measurableSet_le measurable_const ((hprev j).add measurable_const)
              · have hFq_closed : IsClosed {x | (∀ j : Fin (r + 1), coordFn j x ≤ (q j : ℝ)) ∧
                    affineSubspaceCoord A x ⟨r, hr_lt⟩ ≤ t} := by
                  have heq : {x | (∀ j : Fin (r + 1), coordFn j x ≤ (q j : ℝ)) ∧
                      affineSubspaceCoord A x ⟨r, hr_lt⟩ ≤ t} =
                      (⋂ j : Fin (r + 1), {x | coordFn j x ≤ (q j : ℝ)}) ∩
                        {x | affineSubspaceCoord A x ⟨r, hr_lt⟩ ≤ t} := by ext x; simp
                  rw [heq]
                  exact
                    (isClosed_iInter fun j ↦ isClosed_le (hcoordFn_cont j) continuous_const).inter
                      (isClosed_le (continuous_affineSubspaceCoord_apply A ⟨r, hr_lt⟩)
                        continuous_const)
                exact
                  (isClosed_hit_scenarioFeasibleSet hX₀_compact hGraph hFq_closed M).measurableSet
            have hstage_iff : ∀ ω ∈ Ωfeas, ∀ x ∈ scenarioFeasibleSet X₀ Xset Finset.univ ω,
                ∀ (k' : ℕ) (hk' : k' ≤ r),
                  x ∈ lexStageSet A c (scenarioFeasibleSet X₀ Xset Finset.univ ω) k' ↔
                    ∀ j : Fin (k' + 1),
                      coordFn ⟨j.1, Nat.lt_succ_of_le ((Nat.le_of_lt_succ j.2).trans hk')⟩ x ≤
                        prevVal ⟨j.1, Nat.lt_succ_of_le ((Nat.le_of_lt_succ j.2).trans hk')⟩
                          ω := by
              intro ω hω x hx_feas k'
              have hxStar_d := lexSetMinimizer_mem_lexStageSet A xDef hc
                (isCompact_scenarioFeasibleSet hX₀_compact (fun i _ ↦ hXset_closed_all ω i)) hω
              induction k' with
              | zero =>
                  intro _
                  have hxStar0 := lexStageSet_anti A c _ (Nat.zero_le _) hxStar_d
                  simp only [lexStageSet_zero, Set.mem_ofPred_eq, hx_feas, true_and,
                    coordFn, prevVal, val, idxUp]
                  exact ⟨fun hmin j ↦ by rw [Fin.eq_zero j]; exact hmin hxStar0.1,
                    fun hle y hy ↦ (hle 0).trans (hxStar0.2 hy)⟩
              | succ m ihm =>
                  intro hsm
                  have hm_lt : m < d := Nat.lt_of_le_of_lt (Nat.le_of_succ_le hsm) hr_lt
                  have hxStar_m1 := lexStageSet_anti A c _ (Nat.succ_le_of_lt hm_lt) hxStar_d
                  rw [lexStageSet_succ_of_lt A c _ hm_lt] at hxStar_m1 ⊢
                  rw [Set.mem_ofPred_eq]
                  have hlast_eq : idxUp ⟨(Fin.last (m + 1)).1,
                      Nat.lt_succ_of_le ((Nat.le_of_lt_succ (Fin.last (m + 1)).2).trans hsm)⟩ =
                      (⟨m, hm_lt⟩ : Fin d).succ := Fin.ext (Fin.val_last (m + 1))
                  constructor
                  · rintro ⟨hstage_m, hmin⟩ j
                    refine Fin.lastCases ?_
                      (fun i ↦ (ihm (Nat.le_of_succ_le hsm)).mp hstage_m i) j
                    simp only [coordFn, prevVal, val, hlast_eq, lexTuple_succ]
                    exact hmin hxStar_m1.1
                  · intro hall
                    refine ⟨(ihm (Nat.le_of_succ_le hsm)).mpr fun i ↦ hall i.castSucc,
                      fun y hy ↦ ?_⟩
                    have hlast := hall (Fin.last (m + 1))
                    simp only [coordFn, prevVal, val, hlast_eq, lexTuple_succ] at hlast
                    exact hlast.trans (hxStar_m1.2 hy)
            have hsplit : val ⟨r + 1, Nat.lt_succ_of_le hsr⟩ ⁻¹' Set.Iic t =
                (Ωfeas ∩ appSet) ∪ (Ωfeasᶜ ∩ {_ω | affineSubspaceCoord A xDef ⟨r, hr_lt⟩ ≤ t}) := by
              ext ω
              simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_union, Set.mem_inter_iff,
                Set.mem_compl_iff, Set.mem_ofPred_eq, val]
              by_cases hω : ω ∈ Ωfeas
              · simp only [hω, true_and, not_true_eq_false, false_and, or_false]
                have hxStar_d := lexSetMinimizer_mem_lexStageSet A xDef hc
                  (isCompact_scenarioFeasibleSet hX₀_compact (fun i _ ↦ hXset_closed_all ω i)) hω
                have hxStar_r1 := lexStageSet_anti A c _ hsr hxStar_d
                rw [lexStageSet_succ_of_lt A c _ hr_lt] at hxStar_r1
                constructor
                · intro hle
                  simp only [appSet, Set.mem_iInter, Set.mem_iUnion, Set.mem_inter_iff,
                    Set.mem_ofPred_eq]
                  intro n
                  have hex_q : ∀ j : Fin (r + 1), ∃ qj : ℚ,
                      prevVal j ω ≤ (qj : ℝ) ∧ (qj : ℝ) ≤ prevVal j ω + 1 / ((n : ℝ) + 1) := by
                    intro j
                    obtain ⟨qj, h1, h2⟩ := exists_rat_btwn
                      (lt_add_of_pos_right (prevVal j ω) (by positivity : (0 : ℝ) < 1 / (n + 1)))
                    exact ⟨qj, h1.le, h2.le⟩
                  choose q hq_ge hq_le using hex_q
                  refine ⟨q, hq_le, lexSampleSolver A X₀ Xset c xDef M ω,
                    lexStageSet_subset A c _ _ hxStar_r1.1, ⟨fun j ↦ ?_, hle⟩⟩
                  exact ((hstage_iff ω hω _ (lexStageSet_subset A c _ _ hxStar_r1.1) r le_rfl).mp
                    hxStar_r1.1 j).trans (hq_ge j)
                · intro happ
                  simp only [appSet, Set.mem_iInter, Set.mem_iUnion, Set.mem_inter_iff,
                    Set.mem_ofPred_eq] at happ
                  choose q hq_le x hx_feas hx_coord hxt using happ
                  obtain ⟨xLim, hxLim_mem, φ, hφ_mono, hφ_tendsto⟩ :=
                    (isCompact_scenarioFeasibleSet hX₀_compact
                      (fun i _ ↦ hXset_closed_all ω i)).tendsto_subseq hx_feas
                  have hxLim_r :
                      xLim ∈ lexStageSet A c (scenarioFeasibleSet X₀ Xset Finset.univ ω) r := by
                    rw [hstage_iff ω hω xLim hxLim_mem r le_rfl]
                    intro j
                    have hlim_rhs : Tendsto (fun m ↦ prevVal j ω + 1 / ((φ m : ℝ) + 1)) atTop
                        (𝓝 (prevVal j ω)) := by
                      have h1 : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((φ m : ℝ) + 1)) atTop (𝓝 0) :=
                        tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop
                      simpa using tendsto_const_nhds.add h1
                    exact le_of_tendsto_of_tendsto'
                      ((hcoordFn_cont j).continuousAt.tendsto.comp hφ_tendsto) hlim_rhs fun m ↦
                      (hx_coord (φ m) j).trans (hq_le (φ m) j)
                  have hxLim_t : affineSubspaceCoord A xLim ⟨r, hr_lt⟩ ≤ t :=
                    isClosed_Iic.mem_of_tendsto
                      ((continuous_affineSubspaceCoord_apply A ⟨r, hr_lt⟩).continuousAt.tendsto.comp
                        hφ_tendsto) (Eventually.of_forall fun m ↦ hxt (φ m))
                  exact (hxStar_r1.2 hxLim_r).trans hxLim_t
              · have hdef := lexScenarioSolver_of_not_nonempty A X₀ Xset c xDef Finset.univ ω hω
                simp only [hω, not_false_eq_true, true_and, false_and, false_or,
                  lexSampleSolver_def, hdef]
                rfl
            rw [hsplit]
            exact (hΩfeas_meas.inter happSet_meas).union
              (hΩfeas_meas.compl.inter (MeasurableSet.const _))
  by_cases hA_ne : (A : Set E).Nonempty
  · obtain ⟨sec, hsec_cont, hsec_right_inv⟩ := exists_affineSubspaceCoord_section A hA_ne
    have hcoord_meas : Measurable (fun ω : Fin M → Ξ ↦
        affineSubspaceCoord A (lexSampleSolver A X₀ Xset c xDef M ω)) :=
      Measurable.of_eval fun r ↦ hval_meas (r.1 + 1) (Nat.succ_le_of_lt r.2)
    have heq_piecewise : lexSampleSolver A X₀ Xset c xDef M =
        Ωfeas.piecewise (fun ω ↦ sec (affineSubspaceCoord A (lexSampleSolver A X₀ Xset c xDef M ω)))
          (fun _ ↦ xDef) := by
      ext ω
      by_cases hω : ω ∈ Ωfeas
      · simp only [Set.piecewise_eq_of_mem _ _ _ hω]
        have hxStar_feas := lexScenarioSolver_mem_scenarioFeasibleSet A xDef hX₀_compact
          (fun i _ ↦ hXset_closed_all ω i) hc hω
        exact (hsec_right_inv _ (hX₀_sub (mem_scenarioFeasibleSet_iff.mp hxStar_feas).1)).symm
      · simp only [Set.piecewise_eq_of_notMem _ _ _ hω]
        exact lexScenarioSolver_of_not_nonempty A X₀ Xset c xDef Finset.univ ω hω
    rw [heq_piecewise]
    exact Measurable.piecewise hΩfeas_meas (hsec_cont.measurable.comp hcoord_meas) measurable_const
  · have heq_const : lexSampleSolver A X₀ Xset c xDef M = fun _ ↦ xDef := by
      ext ω; refine lexScenarioSolver_of_not_nonempty A X₀ Xset c xDef Finset.univ ω ?_
      rintro ⟨x, hx⟩; exact hA_ne ⟨x, hX₀_sub (mem_scenarioFeasibleSet_iff.mp hx).1⟩
    rw [heq_const]; exact measurable_const

end ScenarioLexSolver

/-! ### 4. Two-dimensional convex support sharpness witness -/

section PlanarSharpness

/-- Planar box base domain `[-1, 2]^2 ⊆ (Fin 2 → ℝ)`. -/
@[expose] def planarSharpnessX0 : Set (Fin 2 → ℝ) :=
  Set.pi Set.univ fun _ : Fin 2 ↦ Set.Icc (-1 : ℝ) 2

/-- Three planar half-space constraints on `Fin 2 → ℝ`. -/
@[expose] def planarSharpnessXset : Fin 3 → Set (Fin 2 → ℝ)
  | 0 => {x | 0 ≤ x 0}
  | 1 => {x | 0 ≤ x 1}
  | 2 => {x | x 0 ≤ 1}

/-- Linear objective `c(x) = x 0 + x 1` on `Fin 2 → ℝ`. -/
@[expose] def planarSharpnessCost (x : Fin 2 → ℝ) : ℝ := x 0 + x 1

/-- Three-scenario identity sample `ω = id : Fin 3 → Fin 3`. -/
@[expose] def planarSharpnessOmega : Fin 3 → Fin 3 := id

/-- Convexity of `planarSharpnessX0`. -/
theorem convex_planarSharpnessX0 : Convex ℝ planarSharpnessX0 :=
  convex_pi fun _ _ ↦ convex_Icc _ _

/-- Compactness of `planarSharpnessX0`. -/
theorem isCompact_planarSharpnessX0 : IsCompact planarSharpnessX0 :=
  isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- Convexity of `planarSharpnessXset ξ` for every `ξ : Fin 3`. -/
theorem convex_planarSharpnessXset (ξ : Fin 3) : Convex ℝ (planarSharpnessXset ξ) := by
  fin_cases ξ
  · exact convex_halfSpace_ge (LinearMap.proj 0).isLinear 0
  · exact convex_halfSpace_ge (LinearMap.proj 1).isLinear 0
  · exact convex_halfSpace_le (LinearMap.proj 0).isLinear 1

/-- Closedness of `planarSharpnessXset ξ` for every `ξ : Fin 3`. -/
theorem isClosed_planarSharpnessXset (ξ : Fin 3) : IsClosed (planarSharpnessXset ξ) := by
  fin_cases ξ
  · exact isClosed_le continuous_const (continuous_apply 0)
  · exact isClosed_le continuous_const (continuous_apply 1)
  · exact isClosed_le (continuous_apply 0) continuous_const

/-- Convexity of `planarSharpnessCost` on `planarSharpnessX0`. -/
theorem convexOn_planarSharpnessCost : ConvexOn ℝ planarSharpnessX0 planarSharpnessCost := by
  refine ⟨convex_planarSharpnessX0, fun x _ y _ a b _ _ _ ↦ ?_⟩
  simp only [planarSharpnessCost, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith

/-- Exact support-scenario finset on the planar sharpness witness equals `{0, 1}`. -/
theorem supportScenarioFinset_planarSharpness :
    supportScenarioFinset planarSharpnessX0 planarSharpnessXset planarSharpnessCost Finset.univ
      planarSharpnessOmega = ({0, 1} : Finset (Fin 3)) := by
  have hsInf : sInf (planarSharpnessCost ''
      scenarioFeasibleSet planarSharpnessX0 planarSharpnessXset Finset.univ planarSharpnessOmega) =
      0 := by
    refine IsLeast.csInf_eq ⟨⟨0, ?_, by simp [planarSharpnessCost]⟩, ?_⟩
    · simp only [mem_scenarioFeasibleSet_iff, planarSharpnessX0, Set.mem_pi, Set.mem_univ,
        Set.mem_Icc, forall_true_left, planarSharpnessOmega, id_eq]
      exact ⟨fun _ ↦ ⟨by norm_num, by norm_num⟩,
        fun i ↦ by fin_cases i <;> simp [planarSharpnessXset]⟩
    · rintro _ ⟨x, hx, rfl⟩
      simp only [mem_scenarioFeasibleSet_iff, Finset.mem_univ, forall_true_left,
        planarSharpnessOmega, id_eq] at hx
      have hx0 : 0 ≤ x 0 := hx.2 0; have hx1 : 0 ≤ x 1 := hx.2 1
      simp only [planarSharpnessCost]; linarith
  ext i
  rw [mem_supportScenarioFinset_iff, isSupportScenario_iff, hsInf]
  fin_cases i
  · simp only [Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton,
      Fin.zero_eta, true_or, iff_true]
    refine ⟨![-1, 0], ?_, by simp [planarSharpnessCost]⟩
    simp only [mem_scenarioFeasibleSet_iff, planarSharpnessX0, Set.mem_pi, Set.mem_univ,
      Set.mem_Icc, forall_true_left, Finset.mem_erase, planarSharpnessOmega, id_eq]
    exact ⟨fun j ↦ by fin_cases j <;> norm_num,
      fun j hj ↦ by fin_cases j <;> simp_all [planarSharpnessXset]⟩
  · simp only [Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton,
      Fin.mk_one, or_true, iff_true]
    refine ⟨![0, -1], ?_, by simp [planarSharpnessCost]⟩
    simp only [mem_scenarioFeasibleSet_iff, planarSharpnessX0, Set.mem_pi, Set.mem_univ,
      Set.mem_Icc, forall_true_left, Finset.mem_erase, planarSharpnessOmega, id_eq]
    exact ⟨fun j ↦ by fin_cases j <;> norm_num,
      fun j hj ↦ by fin_cases j <;> simp_all [planarSharpnessXset]⟩
  · have hnot : ¬((⟨2, by decide⟩ : Fin 3) ∈ ({0, 1} : Finset (Fin 3))) := by decide
    simp only [Finset.mem_univ, true_and, hnot, iff_false, not_exists]
    intro x hx
    simp only [mem_scenarioFeasibleSet_iff, Finset.mem_erase, Finset.mem_univ, and_true,
      planarSharpnessOmega, id_eq] at hx
    have hx0 : 0 ≤ x 0 := hx.1.2 0 (by decide); have hx1 : 0 ≤ x 1 := hx.1.2 1 (by decide)
    have hlt : x 0 + x 1 < 0 := hx.2; linarith

/-- Empirical sample complexity on the planar sharpness witness equals `2`. -/
theorem sampleComplexity_planarSharpness :
    sampleComplexity planarSharpnessX0 planarSharpnessXset planarSharpnessCost Finset.univ
      planarSharpnessOmega = 2 := by
  rw [sampleComplexity_def, supportScenarioFinset_planarSharpness]; decide

/-- Exact sharpness equality `sampleComplexity = d = 2` on the planar witness. -/
theorem sampleComplexity_planarSharpness_eq_finrank :
    sampleComplexity planarSharpnessX0 planarSharpnessXset planarSharpnessCost Finset.univ
      planarSharpnessOmega =
      Module.finrank ℝ (⊤ : AffineSubspace ℝ (Fin 2 → ℝ)).direction := by
  rw [sampleComplexity_planarSharpness, AffineSubspace.direction_top, finrank_top,
    Module.finrank_pi, Fintype.card_fin]

end PlanarSharpness

end PaperLib.Optimization
