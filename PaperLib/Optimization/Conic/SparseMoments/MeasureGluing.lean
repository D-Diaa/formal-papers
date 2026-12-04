module

public import PaperLib.Optimization.Conic.SparseMoments.Cliques
public import PaperLib.Optimization.SumOfSquares.FlatTruncation
public import PaperLib.Probability.Moments.MultivariateHaviland

import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import PaperLib.Optimization.Conic.SparseMoments.FlatUniqueness
import TauCeti.Probability.Moments.CompactDeterminacy

/-!
# Borel Measure Gluing under the Running Intersection Property and Sparse Moment Measures

This module develops general Borel measure gluing along finite clique covers satisfying the
running intersection property (Lasserre's Lemma 6.4) and Lasserre's Archimedean correlatively
sparse multivariate moment theorem in namespace `PaperLib.Optimization.SparseMoments`:

1. **Coordinate partition measurable equivalences and pairwise Borel measure gluing**: explicit
   `MeasurableEquiv` decompositions `piPartitionEquiv`, `piInterLeftEquiv`, `piInterRightEquiv`,
   `piUnionSplitEquiv`, and `globalProjUnivEquiv`, together with conditional-kernel product gluing
   `exists_measure_gluing_pair` using `Measure.condKernel` and `Kernel.prod`.
2. **Inductive Borel measure gluing under `(RIP)`**: `exists_measure_gluing_rip` and its
   pairwise-consistent corollary `exists_measure_gluing_rip_of_pairwise`, constructing a global
   finite Borel measure on `σ → ℝ` whose clique marginals `μ.map (globalProj (Δ i))` recover
   the prescribed local measures `μ_loc i`, together with support localization
   `measure_compl_globalProj_preimage_eq_zero`.
3. **Quadratic module positivity and Lasserre's Archimedean sparse moment theorem**:
   `nonneg_of_mem_quadraticModuleClosure_of_posSemidef`, the single-clique Putinar–Haviland bridge
   `exists_isMvMomentMeasure_of_archimedean_psd`, and
   `exists_sparse_representing_measure_of_archimedean`, gluing local Putinar–Haviland measures
   whose overlap marginals agree by compact multivariate moment determinacy.
4. **Concrete `Fin 3` witness**: inconsistent-marginal impossibility witness
   `not_exists_measure_gluing_fin3_inconsistent`.

## Main definitions

- `PaperLib.Optimization.SparseMoments.piPartitionEquiv`,
  `PaperLib.Optimization.SparseMoments.piInterLeftEquiv`,
  `PaperLib.Optimization.SparseMoments.piInterRightEquiv`,
  `PaperLib.Optimization.SparseMoments.piUnionSplitEquiv`,
  `PaperLib.Optimization.SparseMoments.globalProjUnivEquiv`.

## Main results

- `PaperLib.Optimization.SparseMoments.exists_measure_gluing_pair`,
  `PaperLib.Optimization.SparseMoments.exists_measure_gluing_rip`,
  `PaperLib.Optimization.SparseMoments.exists_measure_gluing_rip_of_pairwise`,
  `PaperLib.Optimization.SparseMoments.measure_compl_globalProj_preimage_eq_zero`.
- `PaperLib.Optimization.SparseMoments.nonneg_of_mem_quadraticModuleClosure_of_posSemidef`,
  `PaperLib.Optimization.SparseMoments.exists_isMvMomentMeasure_of_archimedean_psd`,
  `PaperLib.Optimization.SparseMoments.exists_sparse_representing_measure_of_archimedean`.
- `PaperLib.Optimization.SparseMoments.not_exists_measure_gluing_fin3_inconsistent`.

## References

- J. B. Lasserre, *Convergent SDP-Relaxations in Polynomial Optimization with Sparsity*, SIAM
  Journal on Optimization (2006), DOI `10.1137/05064504x`.
- H. Waki, S. Kim, M. Kojima, and M. Muramatsu, *Sums of Squares and Semidefinite Program
  Relaxations for Polynomial Optimization Problems with Structured Sparsity*, SIAM Journal on
  Optimization (2006), DOI `10.1137/050623802`.
- V. I. Bogachev, *Measure Theory*, Springer (2007), DOI `10.1007/978-3-540-34514-5`.
- J. B. Lasserre, *Moments, Positive Polynomials and Their Applications*, World Scientific (2009),
  DOI `10.1142/p665`.
-/

public section

open MeasureTheory MvPolynomial ProbabilityTheory Optimization.SumOfSquares
open scoped ENNReal

namespace PaperLib.Optimization.SparseMoments

/-! ### 1. Coordinate Partition Equivalences and Pairwise Borel Measure Gluing -/

section PartitionEquivs

/-- Measurable equivalence splitting `S → ℝ` into `(T → ℝ) × (U → ℝ)` for a disjoint
partition `Disjoint T U` with `T ∪ U = S`. -/
def piPartitionEquiv {σ : Type*} [DecidableEq σ] {S T U : Finset σ}
    (hdisj : Disjoint T U) (hcov : T ∪ U = S) :
    (S → ℝ) ≃ᵐ ((T → ℝ) × (U → ℝ)) where
  toFun z :=
    (subsetProj (hcov ▸ Finset.subset_union_left) z,
      subsetProj (hcov ▸ Finset.subset_union_right) z)
  invFun p x :=
    if hx : x.1 ∈ T then p.1 ⟨x.1, hx⟩
    else p.2 ⟨x.1, (Finset.mem_union.mp (hcov.symm ▸ x.2)).resolve_left hx⟩
  left_inv z := by
    ext x
    by_cases hx : x.1 ∈ T
    · simp [hx, subsetProj_apply]
    · simp [hx, subsetProj_apply]
  right_inv p := by
    ext x
    · simp [x.2, subsetProj_apply]
    · have hnot : x.1 ∉ T := Finset.disjoint_right.mp hdisj x.2
      simp [hnot, subsetProj_apply]
  measurable_toFun :=
    (measurable_subsetProj (hcov ▸ Finset.subset_union_left)).prodMk
      (measurable_subsetProj (hcov ▸ Finset.subset_union_right))
  measurable_invFun := by
    refine measurable_pi_iff.mpr fun x ↦ ?_
    change Measurable fun p : (T → ℝ) × (U → ℝ) ↦
      if hx : x.1 ∈ T then p.1 ⟨x.1, hx⟩
      else p.2 ⟨x.1, (Finset.mem_union.mp (hcov.symm ▸ x.2)).resolve_left hx⟩
    by_cases hx : x.1 ∈ T
    · have hfun : (fun p : (T → ℝ) × (U → ℝ) ↦
          if h : x.1 ∈ T then p.1 ⟨x.1, h⟩
          else p.2 ⟨x.1, (Finset.mem_union.mp (hcov.symm ▸ x.2)).resolve_left h⟩) =
          fun p ↦ p.1 ⟨x.1, hx⟩ := funext fun _ ↦ dite_eq_left hx
      rw [hfun]
      exact (measurable_pi_apply (⟨x.1, hx⟩ : T)).comp measurable_fst
    · have hU : x.1 ∈ U := (Finset.mem_union.mp (hcov.symm ▸ x.2)).resolve_left hx
      have hfun : (fun p : (T → ℝ) × (U → ℝ) ↦
          if h : x.1 ∈ T then p.1 ⟨x.1, h⟩
          else p.2 ⟨x.1, (Finset.mem_union.mp (hcov.symm ▸ x.2)).resolve_left h⟩) =
          fun p ↦ p.2 ⟨x.1, hU⟩ := funext fun _ ↦ dite_eq_right hx
      rw [hfun]
      exact (measurable_pi_apply (⟨x.1, hU⟩ : U)).comp measurable_snd

/-- Definitional formula for `PaperLib.Optimization.SparseMoments.piPartitionEquiv`. -/
theorem piPartitionEquiv_def {σ : Type*} [DecidableEq σ] {S T U : Finset σ}
    (hdisj : Disjoint T U) (hcov : T ∪ U = S) (z : S → ℝ) :
    piPartitionEquiv hdisj hcov z =
      (subsetProj (hcov ▸ Finset.subset_union_left) z,
        subsetProj (hcov ▸ Finset.subset_union_right) z) := by rfl

/-- Evaluation formula for `PaperLib.Optimization.SparseMoments.piPartitionEquiv`. -/
@[simp, grind =]
theorem piPartitionEquiv_apply {σ : Type*} [DecidableEq σ] {S T U : Finset σ}
    (hdisj : Disjoint T U) (hcov : T ∪ U = S) (z : S → ℝ) :
    piPartitionEquiv hdisj hcov z =
      (subsetProj (hcov ▸ Finset.subset_union_left) z,
        subsetProj (hcov ▸ Finset.subset_union_right) z) := by rfl

/-- Left-branch inverse evaluation formula for
`PaperLib.Optimization.SparseMoments.piPartitionEquiv`. -/
@[simp]
theorem piPartitionEquiv_symm_apply_left {σ : Type*} [DecidableEq σ] {S T U : Finset σ}
    (hdisj : Disjoint T U) (hcov : T ∪ U = S) (p : (T → ℝ) × (U → ℝ))
    (x : S) (hx : x.1 ∈ T) :
    (piPartitionEquiv hdisj hcov).symm p x = p.1 ⟨x.1, hx⟩ :=
  dite_eq_left hx

/-- Right-branch inverse evaluation formula for
`PaperLib.Optimization.SparseMoments.piPartitionEquiv`. -/
@[simp]
theorem piPartitionEquiv_symm_apply_right {σ : Type*} [DecidableEq σ] {S T U : Finset σ}
    (hdisj : Disjoint T U) (hcov : T ∪ U = S) (p : (T → ℝ) × (U → ℝ))
    (x : S) (hx : x.1 ∉ T) :
    (piPartitionEquiv hdisj hcov).symm p x =
      p.2 ⟨x.1, (Finset.mem_union.mp (hcov.symm ▸ x.2)).resolve_left hx⟩ :=
  dite_eq_right hx

/-- Measurable equivalence splitting `(S₁ → ℝ)` into overlap `S₁ ∩ S₂` and complement
`S₁ \ S₂`. -/
def piInterLeftEquiv {σ : Type*} [DecidableEq σ] (S₁ S₂ : Finset σ) :
    (S₁ → ℝ) ≃ᵐ ((↥(S₁ ∩ S₂) → ℝ) × (↥(S₁ \ S₂) → ℝ)) :=
  piPartitionEquiv
    (Finset.disjoint_left.mpr fun _ h1 h2 ↦
      (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2)
    (by
      ext x
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      tauto)

/-- Definitional formula for `PaperLib.Optimization.SparseMoments.piInterLeftEquiv`. -/
theorem piInterLeftEquiv_def {σ : Type*} [DecidableEq σ] (S₁ S₂ : Finset σ) (z : S₁ → ℝ) :
    piInterLeftEquiv S₁ S₂ z =
      (subsetProj Finset.inter_subset_left z, subsetProj Finset.sdiff_subset z) := by rfl

/-- Evaluation formula for `PaperLib.Optimization.SparseMoments.piInterLeftEquiv`. -/
@[simp, grind =]
theorem piInterLeftEquiv_apply {σ : Type*} [DecidableEq σ] (S₁ S₂ : Finset σ) (z : S₁ → ℝ) :
    piInterLeftEquiv S₁ S₂ z =
      (subsetProj Finset.inter_subset_left z, subsetProj Finset.sdiff_subset z) := by rfl

/-- Measurable equivalence splitting `(S₂ → ℝ)` into overlap `S₁ ∩ S₂` and complement
`S₂ \ S₁`. -/
def piInterRightEquiv {σ : Type*} [DecidableEq σ] (S₁ S₂ : Finset σ) :
    (S₂ → ℝ) ≃ᵐ ((↥(S₁ ∩ S₂) → ℝ) × (↥(S₂ \ S₁) → ℝ)) :=
  piPartitionEquiv
    (Finset.disjoint_left.mpr fun _ h1 h2 ↦
      (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).1)
    (by
      ext x
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      tauto)

/-- Definitional formula for `PaperLib.Optimization.SparseMoments.piInterRightEquiv`. -/
theorem piInterRightEquiv_def {σ : Type*} [DecidableEq σ] (S₁ S₂ : Finset σ) (z : S₂ → ℝ) :
    piInterRightEquiv S₁ S₂ z =
      (subsetProj Finset.inter_subset_right z, subsetProj Finset.sdiff_subset z) := by rfl

/-- Evaluation formula for `PaperLib.Optimization.SparseMoments.piInterRightEquiv`. -/
@[simp, grind =]
theorem piInterRightEquiv_apply {σ : Type*} [DecidableEq σ] (S₁ S₂ : Finset σ) (z : S₂ → ℝ) :
    piInterRightEquiv S₁ S₂ z =
      (subsetProj Finset.inter_subset_right z, subsetProj Finset.sdiff_subset z) := by rfl

/-- Measurable equivalence decomposing `(↥(S₁ ∪ S₂) → ℝ)` into the overlap `S₁ ∩ S₂` and the
disjoint complements `S₁ \ S₂` and `S₂ \ S₁`. -/
def piUnionSplitEquiv {σ : Type*} [DecidableEq σ] (S₁ S₂ : Finset σ) :
    (↥(S₁ ∪ S₂) → ℝ) ≃ᵐ
      ((↥(S₁ ∩ S₂) → ℝ) × ((↥(S₁ \ S₂) → ℝ) × (↥(S₂ \ S₁) → ℝ))) :=
  (piPartitionEquiv
    (Finset.disjoint_union_right.mpr
      ⟨Finset.disjoint_left.mpr fun _ h1 h2 ↦
        (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2,
       Finset.disjoint_left.mpr fun _ h1 h2 ↦
        (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).1⟩)
    (by
      ext x
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      tauto)).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl _)
      (piPartitionEquiv
        (Finset.disjoint_left.mpr fun _ h1 h2 ↦
          (Finset.mem_sdiff.mp h2).2 (Finset.mem_sdiff.mp h1).1)
        rfl))

/-- Definitional formula for `PaperLib.Optimization.SparseMoments.piUnionSplitEquiv`. -/
theorem piUnionSplitEquiv_def {σ : Type*} [DecidableEq σ] (S₁ S₂ : Finset σ)
    (w : ↥(S₁ ∪ S₂) → ℝ) :
    piUnionSplitEquiv S₁ S₂ w =
      (subsetProj (Finset.inter_subset_left.trans Finset.subset_union_left) w,
        (subsetProj (Finset.sdiff_subset.trans Finset.subset_union_left) w,
          subsetProj (Finset.sdiff_subset.trans Finset.subset_union_right) w)) := by
  change (subsetProj _ w,
      (subsetProj _ (subsetProj _ w), subsetProj _ (subsetProj _ w))) = _
  ext <;> simp [subsetProj_apply]

/-- Evaluation formula for `PaperLib.Optimization.SparseMoments.piUnionSplitEquiv`. -/
@[simp, grind =]
theorem piUnionSplitEquiv_apply {σ : Type*} [DecidableEq σ] (S₁ S₂ : Finset σ)
    (w : ↥(S₁ ∪ S₂) → ℝ) :
    piUnionSplitEquiv S₁ S₂ w =
      (subsetProj (Finset.inter_subset_left.trans Finset.subset_union_left) w,
        (subsetProj (Finset.sdiff_subset.trans Finset.subset_union_left) w,
          subsetProj (Finset.sdiff_subset.trans Finset.subset_union_right) w)) :=
  piUnionSplitEquiv_def S₁ S₂ w

/-- Canonical measurable equivalence `globalProj Finset.univ : (σ → ℝ) ≃ᵐ (↥Finset.univ → ℝ)`
for a finite variable type `[Fintype σ]`. -/
def globalProjUnivEquiv (σ : Type*) [Fintype σ] :
    (σ → ℝ) ≃ᵐ (↥(Finset.univ : Finset σ) → ℝ) where
  toFun := globalProj (Finset.univ : Finset σ)
  invFun z s := z ⟨s, Finset.mem_univ s⟩
  left_inv x := funext fun s ↦
    globalProj_apply (Finset.univ : Finset σ) x ⟨s, Finset.mem_univ s⟩
  right_inv z := funext fun s ↦
    globalProj_apply (Finset.univ : Finset σ) (fun t ↦ z ⟨t, Finset.mem_univ t⟩) s
  measurable_toFun := measurable_globalProj (Finset.univ : Finset σ)
  measurable_invFun := measurable_pi_iff.mpr fun s ↦
    measurable_pi_apply (⟨s, Finset.mem_univ s⟩ : ↥(Finset.univ : Finset σ))

/-- Definitional formula for `PaperLib.Optimization.SparseMoments.globalProjUnivEquiv`. -/
theorem globalProjUnivEquiv_def (σ : Type*) [Fintype σ] (x : σ → ℝ) :
    globalProjUnivEquiv σ x = globalProj (Finset.univ : Finset σ) x := by rfl

/-- Evaluation formula for `PaperLib.Optimization.SparseMoments.globalProjUnivEquiv`. -/
@[simp, grind =]
theorem globalProjUnivEquiv_apply (σ : Type*) [Fintype σ] (x : σ → ℝ) :
    globalProjUnivEquiv σ x = globalProj (Finset.univ : Finset σ) x := by rfl

/-- Inverse evaluation formula for `PaperLib.Optimization.SparseMoments.globalProjUnivEquiv`. -/
@[simp, grind =]
theorem globalProjUnivEquiv_symm_apply (σ : Type*) [Fintype σ]
    (z : ↥(Finset.univ : Finset σ) → ℝ) (s : σ) :
    (globalProjUnivEquiv σ).symm z s = z ⟨s, Finset.mem_univ s⟩ := by rfl

end PartitionEquivs

section PairwiseGluing

private lemma map_prodMap_id_fst_compProd {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (ν : Measure α) [SFinite ν] (κ₁ : Kernel α β) [IsSFiniteKernel κ₁]
    (κ₂ : Kernel α γ) [IsMarkovKernel κ₂] :
    (ν ⊗ₘ (κ₁ ×ₖ κ₂)).map (Prod.map (id : α → α) (Prod.fst : β × γ → β)) = ν ⊗ₘ κ₁ := by
  ext s hs
  rw [Measure.map_apply (measurable_id.prodMap measurable_fst) hs,
    Measure.compProd_apply (hs.preimage (measurable_id.prodMap measurable_fst)),
    Measure.compProd_apply hs]
  refine lintegral_congr fun a ↦ ?_
  rw [Kernel.prod_apply]
  have hpre :
      Prod.mk a ⁻¹' (Prod.map (id : α → α) (Prod.fst : β × γ → β) ⁻¹' s) =
        (Prod.fst : β × γ → β) ⁻¹' (Prod.mk a ⁻¹' s) := by
    ext ⟨b, c⟩; rfl
  rw [hpre, ← Measure.map_apply measurable_fst (measurable_prodMk_left hs)]
  change ((κ₁ a).prod (κ₂ a)).fst (Prod.mk a ⁻¹' s) = κ₁ a (Prod.mk a ⁻¹' s)
  rw [Measure.fst_prod]

private lemma map_prodMap_id_snd_compProd {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (ν : Measure α) [SFinite ν] (κ₁ : Kernel α β) [IsMarkovKernel κ₁]
    (κ₂ : Kernel α γ) [IsSFiniteKernel κ₂] :
    (ν ⊗ₘ (κ₁ ×ₖ κ₂)).map (Prod.map (id : α → α) (Prod.snd : β × γ → γ)) = ν ⊗ₘ κ₂ := by
  ext s hs
  rw [Measure.map_apply (measurable_id.prodMap measurable_snd) hs,
    Measure.compProd_apply (hs.preimage (measurable_id.prodMap measurable_snd)),
    Measure.compProd_apply hs]
  refine lintegral_congr fun a ↦ ?_
  rw [Kernel.prod_apply]
  have hpre :
      Prod.mk a ⁻¹' (Prod.map (id : α → α) (Prod.snd : β × γ → γ) ⁻¹' s) =
        (Prod.snd : β × γ → γ) ⁻¹' (Prod.mk a ⁻¹' s) := by
    ext ⟨b, c⟩; rfl
  rw [hpre, ← Measure.map_apply measurable_snd (measurable_prodMk_left hs)]
  change ((κ₁ a).prod (κ₂ a)).snd (Prod.mk a ⁻¹' s) = κ₂ a (Prod.mk a ⁻¹' s)
  rw [Measure.snd_prod]

/-- **Pairwise Borel Measure Gluing**: if finite Borel measures `μ₁ : Measure (S₁ → ℝ)` and
`μ₂ : Measure (S₂ → ℝ)` agree on the overlap `S₁ ∩ S₂` under `subsetProj`, then there exists a
finite Borel measure `μ : Measure (↥(S₁ ∪ S₂) → ℝ)` whose marginals on `S₁` and `S₂` are `μ₁`
and `μ₂`. -/
theorem exists_measure_gluing_pair {σ : Type*} [DecidableEq σ] {S₁ S₂ : Finset σ}
    (μ₁ : Measure (S₁ → ℝ)) (μ₂ : Measure (S₂ → ℝ))
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (hcons : μ₁.map (subsetProj Finset.inter_subset_left) =
      μ₂.map (subsetProj Finset.inter_subset_right)) :
    ∃ μ : Measure (↥(S₁ ∪ S₂) → ℝ), IsFiniteMeasure μ ∧
      μ.map (subsetProj Finset.subset_union_left) = μ₁ ∧
      μ.map (subsetProj Finset.subset_union_right) = μ₂ := by
  let e₁ := piInterLeftEquiv S₁ S₂
  let e₂ := piInterRightEquiv S₁ S₂
  let eU := piUnionSplitEquiv S₁ S₂
  let ρ₁ : Measure ((↥(S₁ ∩ S₂) → ℝ) × (↥(S₁ \ S₂) → ℝ)) := μ₁.map e₁
  let ρ₂ : Measure ((↥(S₁ ∩ S₂) → ℝ) × (↥(S₂ \ S₁) → ℝ)) := μ₂.map e₂
  have hfst₁ : ρ₁.fst = μ₁.map (subsetProj Finset.inter_subset_left) := by
    dsimp only [ρ₁, Measure.fst]
    rw [Measure.map_map measurable_fst e₁.measurable]
    rfl
  have hfst₂ : ρ₂.fst = μ₂.map (subsetProj Finset.inter_subset_right) := by
    dsimp only [ρ₂, Measure.fst]
    rw [Measure.map_map measurable_fst e₂.measurable]
    rfl
  have hfst_eq : ρ₁.fst = ρ₂.fst := hfst₁.trans (hcons.trans hfst₂.symm)
  let κ : Kernel (↥(S₁ ∩ S₂) → ℝ) ((↥(S₁ \ S₂) → ℝ) × (↥(S₂ \ S₁) → ℝ)) :=
    ρ₁.condKernel ×ₖ ρ₂.condKernel
  let η : Measure ((↥(S₁ ∩ S₂) → ℝ) × ((↥(S₁ \ S₂) → ℝ) × (↥(S₂ \ S₁) → ℝ))) := ρ₁.fst ⊗ₘ κ
  let μ : Measure (↥(S₁ ∪ S₂) → ℝ) := η.map eU.symm
  refine ⟨μ, inferInstance, ?_, ?_⟩
  · have hcomp : (e₁ ∘ subsetProj Finset.subset_union_left) = Prod.map id Prod.fst ∘ eU := by
      ext w <;> simp [e₁, eU, subsetProj_apply]
    have hmap : (μ.map (subsetProj Finset.subset_union_left)).map e₁ = μ₁.map e₁ := by
      rw [Measure.map_map e₁.measurable (measurable_subsetProj _), hcomp,
        ← Measure.map_map (measurable_id.prodMap measurable_fst) eU.measurable]
      have hμeU : μ.map eU = η := by
        dsimp only [μ]
        rw [Measure.map_map eU.measurable eU.symm.measurable]
        simp
      rw [hμeU]
      exact (map_prodMap_id_fst_compProd ρ₁.fst ρ₁.condKernel ρ₂.condKernel).trans
        (Measure.disintegrate ρ₁ ρ₁.condKernel)
    exact e₁.measurableEmbedding.map_injective hmap
  · have hcomp : (e₂ ∘ subsetProj Finset.subset_union_right) = Prod.map id Prod.snd ∘ eU := by
      ext w <;> simp [e₂, eU, subsetProj_apply]
    have hmap : (μ.map (subsetProj Finset.subset_union_right)).map e₂ = μ₂.map e₂ := by
      rw [Measure.map_map e₂.measurable (measurable_subsetProj _), hcomp,
        ← Measure.map_map (measurable_id.prodMap measurable_snd) eU.measurable]
      have hμeU : μ.map eU = η := by
        dsimp only [μ]
        rw [Measure.map_map eU.measurable eU.symm.measurable]
        simp
      rw [hμeU]
      exact (map_prodMap_id_snd_compProd ρ₁.fst ρ₁.condKernel ρ₂.condKernel).trans
        (by rw [hfst_eq]; exact Measure.disintegrate ρ₂ ρ₂.condKernel)
    exact e₂.measurableEmbedding.map_injective hmap

end PairwiseGluing

/-! ### 2. Inductive Borel Measure Gluing under `(RIP)` -/

section RipGluing

/-- **Inductive Borel Measure Gluing under `(RIP)`** (Lasserre's Lemma 6.4): given a positive-length
clique cover `Δ : Fin m → Finset σ` of `[Fintype σ]` and finite local Borel measures `μ_loc i` on
`Δ i → ℝ` satisfying the running intersection and overlap marginal consistency condition `hcons`,
there exists a global finite Borel measure `μ : Measure (σ → ℝ)` whose `Δ i`-marginal equals
`μ_loc i` for every `i : Fin m`. -/
theorem exists_measure_gluing_rip {σ : Type*} [Fintype σ] [DecidableEq σ] {m : ℕ}
    (hm : 0 < m) {Δ : Fin m → Finset σ} (hcov : IsCliqueCover Δ)
    (μ_loc : ∀ i : Fin m, Measure (Δ i → ℝ)) [∀ i : Fin m, IsFiniteMeasure (μ_loc i)]
    (hcons : ∀ i : Fin m, 0 < i.1 →
      ∃ j : Fin m, j < i ∧ Δ i ∩ (Finset.Iio i).biUnion Δ ⊆ Δ j ∧
        (μ_loc i).map (subsetProj Finset.inter_subset_left) =
          (μ_loc j).map (subsetProj Finset.inter_subset_right)) :
    ∃ μ : Measure (σ → ℝ), IsFiniteMeasure μ ∧
      ∀ i : Fin m, μ.map (globalProj (Δ i)) = μ_loc i := by
  have : NeZero m := ⟨hm.ne'⟩
  have hrec : ∀ k : ℕ, ∀ (hk : k < m),
      ∃ ν : Measure (partialCliqueUnion Δ ⟨k, hk⟩ → ℝ), IsFiniteMeasure ν ∧
        ∀ r : Fin m, (hr : r ≤ ⟨k, hk⟩) →
          ν.map (subsetProj (subset_partialCliqueUnion_of_le Δ hr)) = μ_loc r := by
    intro k
    induction k with
    | zero =>
      intro hk
      have h0 : (⟨0, hk⟩ : Fin m) = 0 := rfl
      have hsub_back : partialCliqueUnion Δ ⟨0, hk⟩ ⊆ Δ ⟨0, hk⟩ := by
        rw [h0, partialCliqueUnion_zero]
      refine ⟨(μ_loc ⟨0, hk⟩).map (subsetProj hsub_back), inferInstance, fun r hr ↦ ?_⟩
      have hr0 : r = ⟨0, hk⟩ := Fin.ext (Nat.eq_zero_of_le_zero hr)
      subst hr0
      rw [map_subsetProj_comp]
      have hid : subsetProj ((subset_partialCliqueUnion_of_le Δ hr).trans hsub_back) = id :=
        funext fun z ↦ funext fun t ↦ subsetProj_apply _ z t
      rw [hid]
      exact Measure.map_id
    | succ k ih =>
      intro hk'
      have hk : k < m := Nat.lt_of_succ_lt hk'
      obtain ⟨ν_k, hfin_k, hmarg_k⟩ := ih hk
      let p : Fin m := ⟨k, hk⟩
      let i : Fin m := ⟨k + 1, hk'⟩
      obtain ⟨j, hj, hrip_j, hcons_j⟩ := hcons i (Nat.succ_pos k)
      have hjp : j ≤ p := Nat.lt_succ_iff.mp hj
      have hU_eq : partialCliqueUnion Δ p = (Finset.Iio i).biUnion Δ := by
        simpa [p, i] using partialCliqueUnion_pred_eq_biUnion_Iio Δ (i := i) (Nat.succ_pos k)
      have hinter_sub : partialCliqueUnion Δ p ∩ Δ i ⊆ Δ i ∩ Δ j := by
        intro x hx
        rw [Finset.mem_inter, hU_eq] at hx
        exact Finset.mem_inter.mpr ⟨hx.2, hrip_j (Finset.mem_inter.mpr ⟨hx.2, hx.1⟩)⟩
      have hpair :
          ν_k.map (subsetProj Finset.inter_subset_left) =
            (μ_loc i).map (subsetProj Finset.inter_subset_right) := by
        calc ν_k.map (subsetProj
              (Finset.inter_subset_left : partialCliqueUnion Δ p ∩ Δ i ⊆ partialCliqueUnion Δ p))
            = (ν_k.map (subsetProj (subset_partialCliqueUnion_of_le Δ hjp))).map
                (subsetProj (hinter_sub.trans Finset.inter_subset_right)) := by
                  rw [map_subsetProj_comp]
          _ = (μ_loc j).map (subsetProj (hinter_sub.trans Finset.inter_subset_right)) := by
                rw [hmarg_k j hjp]
          _ = ((μ_loc j).map (subsetProj Finset.inter_subset_right)).map
                (subsetProj hinter_sub) := by
                rw [map_subsetProj_comp]
          _ = ((μ_loc i).map (subsetProj Finset.inter_subset_left)).map
                (subsetProj hinter_sub) := by
                rw [← hcons_j]
          _ = (μ_loc i).map (subsetProj Finset.inter_subset_right) := by
                rw [map_subsetProj_comp]
      obtain ⟨ν_union, hfin_u, hleft, hright⟩ := exists_measure_gluing_pair ν_k (μ_loc i) hpair
      have hU'_eq : partialCliqueUnion Δ i = partialCliqueUnion Δ p ∪ Δ i :=
        partialCliqueUnion_succ Δ (i := p) hk'
      have hU'_sub : partialCliqueUnion Δ i ⊆ partialCliqueUnion Δ p ∪ Δ i := hU'_eq.le
      refine ⟨ν_union.map (subsetProj hU'_sub), inferInstance, fun r hr ↦ ?_⟩
      rcases eq_or_lt_of_le hr with rfl | hr_lt
      · rw [map_subsetProj_comp]
        exact hright
      · have hrp : r ≤ p := Nat.lt_succ_iff.mp hr_lt
        calc ((ν_union.map (subsetProj hU'_sub)).map
              (subsetProj (subset_partialCliqueUnion_of_le Δ hr)))
            = ν_union.map (subsetProj
                ((subset_partialCliqueUnion_of_le Δ hr).trans hU'_sub)) := by
                  rw [map_subsetProj_comp]
          _ = (ν_union.map (subsetProj Finset.subset_union_left)).map
                (subsetProj (subset_partialCliqueUnion_of_le Δ hrp)) := by
                  rw [map_subsetProj_comp]
          _ = ν_k.map (subsetProj (subset_partialCliqueUnion_of_le Δ hrp)) := by
                rw [hleft]
          _ = μ_loc r := hmarg_k r hrp
  obtain ⟨ν_last, hfin_last, hmarg_last⟩ := hrec (m - 1) (Nat.sub_lt hm zero_lt_one)
  have h_univ_sub : Finset.univ ⊆ partialCliqueUnion Δ ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ := by
    rw [partialCliqueUnion_last_eq_univ hcov hm]
  let e := globalProjUnivEquiv σ
  let μ : Measure (σ → ℝ) := (ν_last.map (subsetProj h_univ_sub)).map e.symm
  refine ⟨μ, inferInstance, fun i ↦ ?_⟩
  have hle_last : i ≤ ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ := by
    change i.1 ≤ m - 1
    omega
  have hμ_univ : μ.map (globalProj Finset.univ) = ν_last.map (subsetProj h_univ_sub) := by
    rw [show globalProj (Finset.univ : Finset σ) = e from
      funext fun x ↦ (globalProjUnivEquiv_apply σ x).symm]
    dsimp only [μ]
    rw [Measure.map_map e.measurable e.symm.measurable]
    simp
  calc μ.map (globalProj (Δ i))
      = (μ.map (globalProj Finset.univ)).map (subsetProj (Finset.subset_univ (Δ i))) :=
          (map_subsetProj_globalProj μ (Finset.subset_univ (Δ i))).symm
    _ = (ν_last.map (subsetProj h_univ_sub)).map (subsetProj (Finset.subset_univ (Δ i))) := by
          rw [hμ_univ]
    _ = ν_last.map (subsetProj (subset_partialCliqueUnion_of_le Δ hle_last)) := by
          rw [map_subsetProj_comp]
    _ = μ_loc i := hmarg_last i hle_last

/-- **Pairwise-Consistent `(RIP)` Measure Gluing**: specialization of `exists_measure_gluing_rip`
for a clique cover satisfying `HasRunningIntersection Δ` whose local measures `μ_loc` agree on all
pairwise overlaps `Δ i ∩ Δ j`. -/
theorem exists_measure_gluing_rip_of_pairwise {σ : Type*} [Fintype σ] [DecidableEq σ] {m : ℕ}
    (hm : 0 < m) {Δ : Fin m → Finset σ} (hcov : IsCliqueCover Δ)
    (hrip : HasRunningIntersection Δ) (μ_loc : ∀ i : Fin m, Measure (Δ i → ℝ))
    [∀ i : Fin m, IsFiniteMeasure (μ_loc i)]
    (hcons : ∀ i j : Fin m,
      (μ_loc i).map (subsetProj Finset.inter_subset_left) =
        (μ_loc j).map (subsetProj Finset.inter_subset_right)) :
    ∃ μ : Measure (σ → ℝ), IsFiniteMeasure μ ∧
      ∀ i : Fin m, μ.map (globalProj (Δ i)) = μ_loc i :=
  exists_measure_gluing_rip hm hcov μ_loc fun i hi ↦
    let ⟨j, hj, hsub⟩ := (hasRunningIntersection_iff.mp hrip) i hi
    ⟨j, hj, hsub, hcons i j⟩

/-- If every clique marginal `μ.map (globalProj (Δ i)) = μ_loc i` is supported on a measurable
set `K_loc i`, then `μ` assigns measure zero to the complement of
`{x : σ → ℝ | ∀ i : Fin m, globalProj (Δ i) x ∈ K_loc i}`. -/
theorem measure_compl_globalProj_preimage_eq_zero {σ : Type*} {m : ℕ} {Δ : Fin m → Finset σ}
    {μ : Measure (σ → ℝ)} {μ_loc : ∀ i : Fin m, Measure (Δ i → ℝ)}
    (hmarg : ∀ i : Fin m, μ.map (globalProj (Δ i)) = μ_loc i)
    (K_loc : ∀ i : Fin m, Set (Δ i → ℝ))
    (hK_meas : ∀ i : Fin m, MeasurableSet (K_loc i))
    (hK_null : ∀ i : Fin m, μ_loc i (K_loc i)ᶜ = 0) :
    μ {x : σ → ℝ | ∀ i : Fin m, globalProj (Δ i) x ∈ K_loc i}ᶜ = 0 := by
  have hcompl_eq :
      {x : σ → ℝ | ∀ i : Fin m, globalProj (Δ i) x ∈ K_loc i}ᶜ =
        ⋃ i : Fin m, globalProj (Δ i) ⁻¹' (K_loc i)ᶜ := by
    ext x
    simp
  rw [hcompl_eq]
  refine measure_iUnion_null fun i ↦ ?_
  rw [← Measure.map_apply (measurable_globalProj (Δ i)) (hK_meas i).compl, hmarg i, hK_null i]

end RipGluing

/-! ### 3. Quadratic Module Positivity and Lasserre's Archimedean Sparse Moment Theorem -/

section ArchimedeanSparseMoment

/-- **Quadratic Module Positivity from PSD Moment and Localizing Matrices**: if
`L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ` over `[Finite σ]` has positive semidefinite moment matrices and
`G`-localizing matrices of every order `d`, then `0 ≤ L p` for every
`p ∈ AddSubmonoid.quadraticModuleClosure G`. -/
theorem nonneg_of_mem_quadraticModuleClosure_of_posSemidef {σ : Type*} [Finite σ]
    {G : Set (MvPolynomial σ ℝ)} {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ}
    (hmom : ∀ d : ℕ, (momentMatrix d L).PosSemidef)
    (hloc : ∀ g ∈ G, ∀ d : ℕ, (localizingMatrix d g L).PosSemidef)
    {p : MvPolynomial σ ℝ} (hp : p ∈ AddSubmonoid.quadraticModuleClosure G) :
    0 ≤ L p := by
  rw [AddSubmonoid.quadraticModuleClosure_def] at hp
  induction hp using AddSubmonoid.closure_induction with
  | mem y hy =>
    rcases hy with ⟨a, rfl⟩ | ⟨a, g, hg, rfl⟩
    · exact (posSemidef_momentMatrix_iff.mp (hmom a.totalDegree)) (a ^ 2)
        (isBoundedDegreeSOS_sq le_rfl)
    · rw [mul_comm]
      exact (posSemidef_localizingMatrix_iff.mp (hloc g hg a.totalDegree)) (a ^ 2)
        (isBoundedDegreeSOS_sq le_rfl)
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add]
    exact add_nonneg hx hy

/-- **Single-Clique Putinar–Haviland Theorem**: over finitely many variables `[Finite σ]`, if
`AddSubmonoid.quadraticModuleClosure G` is Archimedean and `L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ` has
positive semidefinite moment matrices and `G`-localizing matrices of every order `d`, then `L` is
represented by a regular, inner-regular, finite Borel measure supported on
`MvPolynomial.basicClosedSet G`. -/
theorem exists_isMvMomentMeasure_of_archimedean_psd {σ : Type*} [Finite σ]
    {G : Set (MvPolynomial σ ℝ)}
    (harch : (AddSubmonoid.quadraticModuleClosure G).IsArchimedeanQuadraticModule)
    {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ}
    (hmom : ∀ d : ℕ, (momentMatrix d L).PosSemidef)
    (hloc : ∀ g ∈ G, ∀ d : ℕ, (localizingMatrix d g L).PosSemidef) :
    ∃ μ : Measure (σ → ℝ),
      ProbabilityTheory.IsMvMomentMeasure L (MvPolynomial.basicClosedSet G) μ := by
  refine (ProbabilityTheory.exists_isMvMomentMeasure_iff
    (MvPolynomial.isClosed_basicClosedSet G) L).mpr fun p hp ↦ ?_
  have hp_nonneg : ∀ x ∈ MvPolynomial.basicClosedSet G, 0 ≤ eval x p :=
    MvPolynomial.mem_posCone_iff.mp hp
  have hpeps : ∀ ε : ℝ, 0 < ε → 0 ≤ L p + ε * L 1 := fun ε hε ↦ by
    have hmem : p + C ε ∈ AddSubmonoid.quadraticModuleClosure G := by
      refine MvPolynomial.mem_of_forall_eval_pos_of_isArchimedeanQuadraticModule harch
        fun x hx ↦ ?_
      rw [MvPolynomial.basicClosedSet_quadraticModuleClosure] at hx
      rw [map_add, eval_C]
      linarith [hp_nonneg x hx]
    have hL := nonneg_of_mem_quadraticModuleClosure_of_posSemidef hmom hloc hmem
    rwa [map_add, C_eq_smul_one, map_smul, smul_eq_mul] at hL
  by_contra! hlt
  let ε : ℝ := (-L p) / (2 * (|L 1| + 1))
  have hden_pos : 0 < |L 1| + 1 := by positivity
  have hε_pos : 0 < ε := div_pos (neg_pos.mpr hlt) (by positivity)
  have h1 : ε * (|L 1| + 1) = (-L p) / 2 := by
    dsimp [ε]
    field_simp [hden_pos.ne']
  have h2 : ε * L 1 ≤ ε * (|L 1| + 1) :=
    mul_le_mul_of_nonneg_left ((le_abs_self (L 1)).trans (le_add_of_nonneg_right zero_le_one))
      hε_pos.le
  linarith [hpeps ε hε_pos]

/-- **Lasserre's Archimedean Correlatively Sparse Moment Theorem**: let `Δ : Fin m → Finset σ` be
a positive-length clique cover satisfying `HasRunningIntersection Δ`, let `g i : Fin (N i) →
MvPolynomial (Δ i) ℝ` cut out an Archimedean quadratic module on each clique, and let
`y : FullSparseExponentIndex Δ → ℝ`. If the local moment and `g i`-localizing matrices of
`cliqueRieszMap (Δ i) (fullSparseRieszLinearMap Δ y)` are positive semidefinite of every order
`ω : ℕ`, then there exists a finite Borel measure `μ : Measure (σ → ℝ)` concentrated on
`{x | ∀ i j, 0 ≤ eval (globalProj (Δ i) x) (g i j)}` that integrates and represents every sparse
monomial `y α`. -/
theorem exists_sparse_representing_measure_of_archimedean {σ : Type*} [Fintype σ]
    [DecidableEq σ] {m : ℕ} (hm : 0 < m) {Δ : Fin m → Finset σ}
    (hcov : IsCliqueCover Δ) (hrip : HasRunningIntersection Δ)
    {N : Fin m → ℕ} (g : ∀ i : Fin m, Fin (N i) → MvPolynomial (Δ i) ℝ)
    (y : FullSparseExponentIndex Δ → ℝ)
    (hpsd : ∀ (i : Fin m) (ω : ℕ),
      (momentMatrix ω (cliqueRieszMap (Δ i) (fullSparseRieszLinearMap Δ y))).PosSemidef ∧
        ∀ j : Fin (N i),
          (localizingMatrix ω (g i j)
            (cliqueRieszMap (Δ i) (fullSparseRieszLinearMap Δ y))).PosSemidef)
    (harch : ∀ i : Fin m,
      (AddSubmonoid.quadraticModuleClosure (Set.range (g i))).IsArchimedeanQuadraticModule) :
    ∃ μ : Measure (σ → ℝ), IsFiniteMeasure μ ∧
      μ {x : σ → ℝ | ∀ (i : Fin m) (j : Fin (N i)),
        0 ≤ eval (globalProj (Δ i) x) (g i j)}ᶜ = 0 ∧
      ∀ α : FullSparseExponentIndex Δ,
        Integrable (fun x : σ → ℝ ↦ eval x (monomial α.1 1)) μ ∧
          y α = ∫ x : σ → ℝ, eval x (monomial α.1 1) ∂μ := by
  let L := fullSparseRieszLinearMap Δ y
  have hloc_exists : ∀ i : Fin m, ∃ μi : Measure (Δ i → ℝ),
      IsMvMomentMeasure (cliqueRieszMap (Δ i) L) (basicClosedSet (Set.range (g i))) μi := by
    intro i
    refine exists_isMvMomentMeasure_of_archimedean_psd (harch i) (fun ω ↦ (hpsd i ω).1) ?_
    rintro h ⟨j, rfl⟩ ω
    exact (hpsd i ω).2 j
  choose μ_loc hμ_loc using hloc_exists
  have hμ_spec : ∀ i : Fin m, IsFiniteMeasure (μ_loc i) ∧
      μ_loc i (basicClosedSet (Set.range (g i)))ᶜ = 0 ∧
      ∀ p : MvPolynomial (Δ i) ℝ,
        Integrable (fun z : Δ i → ℝ ↦ eval z p) (μ_loc i) ∧
          cliqueRieszMap (Δ i) L p = ∫ z : Δ i → ℝ, eval z p ∂(μ_loc i) := by
    intro i
    rcases (isMvMomentMeasure_iff _ _ _).mp (hμ_loc i) with ⟨_, _, hfin, hnull, hrep⟩
    exact ⟨hfin, hnull, hrep⟩
  have hfin_loc : ∀ i : Fin m, IsFiniteMeasure (μ_loc i) := fun i ↦ (hμ_spec i).1
  have hK_compact : ∀ i : Fin m, IsCompact (basicClosedSet (Set.range (g i))) := fun i ↦ by
    have hcomp := (harch i).isCompact_basicClosedSet
    rwa [MvPolynomial.basicClosedSet_quadraticModuleClosure] at hcomp
  have hcons : ∀ i j : Fin m,
      (μ_loc i).map (subsetProj Finset.inter_subset_left) =
        (μ_loc j).map (subsetProj Finset.inter_subset_right) := by
    intro i j
    let K_ij : Set (↥(Δ i ∩ Δ j) → ℝ) :=
      (subsetProj (Finset.inter_subset_left : Δ i ∩ Δ j ⊆ Δ i) ''
          basicClosedSet (Set.range (g i))) ∪
        (subsetProj (Finset.inter_subset_right : Δ i ∩ Δ j ⊆ Δ j) ''
          basicClosedSet (Set.range (g j)))
    have hK_ij_compact : IsCompact K_ij :=
      ((hK_compact i).image (continuous_subsetProj _)).union
        ((hK_compact j).image (continuous_subsetProj _))
    have hK_ij_meas : MeasurableSet K_ij := hK_ij_compact.isClosed.measurableSet
    have hsub_i : subsetProj Finset.inter_subset_left ⁻¹' K_ijᶜ ⊆
        (basicClosedSet (Set.range (g i)))ᶜ := fun z hz hzi ↦ hz (Or.inl ⟨z, hzi, rfl⟩)
    have hnull_i : ((μ_loc i).map (subsetProj Finset.inter_subset_left)) K_ijᶜ = 0 := by
      rw [Measure.map_apply (measurable_subsetProj _) hK_ij_meas.compl]
      exact measure_mono_null hsub_i (hμ_spec i).2.1
    have hsub_j : subsetProj Finset.inter_subset_right ⁻¹' K_ijᶜ ⊆
        (basicClosedSet (Set.range (g j)))ᶜ := fun z hz hzj ↦ hz (Or.inr ⟨z, hzj, rfl⟩)
    have hnull_j : ((μ_loc j).map (subsetProj Finset.inter_subset_right)) K_ijᶜ = 0 := by
      rw [Measure.map_apply (measurable_subsetProj _) hK_ij_meas.compl]
      exact measure_mono_null hsub_j (hμ_spec j).2.1
    refine TauCeti.Measure.ext_of_forall_integral_monomial_eq_of_support hK_ij_compact
      hnull_i hnull_j fun n ↦ ?_
    let α : ↥(Δ i ∩ Δ j) →₀ ℕ := Finsupp.equivFunOnFinite.symm n
    have hprod_eq : (fun x : ↥(Δ i ∩ Δ j) → ℝ ↦ ∏ t, x t ^ n t) =
        fun x ↦ eval x (monomial α 1) := by
      ext x
      rw [eval_monomial, one_mul, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
      rfl
    rw [hprod_eq,
      integral_map (measurable_subsetProj _).aemeasurable
        (MvPolynomial.continuous_eval _).aestronglyMeasurable,
      integral_map (measurable_subsetProj _).aemeasurable
        (MvPolynomial.continuous_eval _).aestronglyMeasurable]
    have hev_i : (fun z : Δ i → ℝ ↦ eval (subsetProj Finset.inter_subset_left z) (monomial α 1)) =
        fun z ↦ eval z (subsetLiftPoly Finset.inter_subset_left (monomial α 1)) :=
      funext fun z ↦ (eval_subsetLiftPoly Finset.inter_subset_left z (monomial α 1)).symm
    have hev_j : (fun z : Δ j → ℝ ↦ eval (subsetProj Finset.inter_subset_right z) (monomial α 1)) =
        fun z ↦ eval z (subsetLiftPoly Finset.inter_subset_right (monomial α 1)) :=
      funext fun z ↦ (eval_subsetLiftPoly Finset.inter_subset_right z (monomial α 1)).symm
    rw [hev_i, hev_j, ← ((hμ_spec i).2.2 _).2, ← ((hμ_spec j).2.2 _).2]
    rw [cliqueRieszMap_apply, cliqueRieszMap_apply, globalLiftPoly_subsetLiftPoly,
      globalLiftPoly_subsetLiftPoly]
  obtain ⟨μ, hfin, hmarg⟩ := exists_measure_gluing_rip_of_pairwise hm hcov hrip μ_loc hcons
  refine ⟨μ, hfin, ?_, ?_⟩
  · have hset_eq : {x : σ → ℝ | ∀ (i : Fin m) (j : Fin (N i)),
        0 ≤ eval (globalProj (Δ i) x) (g i j)} =
        {x : σ → ℝ | ∀ i : Fin m, globalProj (Δ i) x ∈ basicClosedSet (Set.range (g i))} := by
      ext x
      simp [mem_basicClosedSet_iff]
    rw [hset_eq]
    exact measure_compl_globalProj_preimage_eq_zero hmarg
      (fun i ↦ basicClosedSet (Set.range (g i)))
      (fun i ↦ (MvPolynomial.isClosed_basicClosedSet _).measurableSet)
      (fun i ↦ (hμ_spec i).2.1)
  · intro α
    obtain ⟨i, hsupp⟩ := α.2
    let β : Δ i →₀ ℕ := α.1.comapDomain Subtype.val Subtype.val_injective.injOn
    have hmap : liftFinsupp (Δ i) β = α.1 := by
      rw [liftFinsupp_def]
      exact Finsupp.mapDomain_comapDomain Subtype.val Subtype.val_injective α.1 fun s hs ↦
        ⟨⟨s, hsupp hs⟩, rfl⟩
    have hpoly : globalLiftPoly (Δ i) (monomial β (1 : ℝ)) = monomial α.1 1 := by
      rw [globalLiftPoly_monomial, hmap]
    have heval : (fun x : σ → ℝ ↦ eval x (monomial α.1 1)) =
        fun x ↦ eval (globalProj (Δ i) x) (monomial β (1 : ℝ)) := by
      ext x
      rw [← hpoly, eval_globalLiftPoly]
    rw [heval]
    have hint_loc : Integrable (fun z : Δ i → ℝ ↦ eval z (monomial β (1 : ℝ)))
        (μ.map (globalProj (Δ i))) := by
      rw [hmarg i]
      exact ((hμ_spec i).2.2 _).1
    have hint : Integrable (fun x : σ → ℝ ↦ eval (globalProj (Δ i) x) (monomial β (1 : ℝ))) μ :=
      (integrable_map_measure (MvPolynomial.continuous_eval _).aestronglyMeasurable
        (measurable_globalProj (Δ i)).aemeasurable).mp hint_loc
    refine ⟨hint, ?_⟩
    rw [← integral_map (measurable_globalProj (Δ i)).aemeasurable
      (MvPolynomial.continuous_eval _).aestronglyMeasurable, hmarg i,
      ← ((hμ_spec i).2.2 _).2, cliqueRieszMap_apply, hpoly]
    exact (fullSparseRieszLinearMap_monomial Δ y α).symm

end ArchimedeanSparseMoment

/-! ### 4. Concrete `Fin 3` Gluing Witnesses -/

section Witnesses

/-- Positive gluing witness on `Fin 3`: gluing `(1/2) δ_{(1,0)} + (1/2) δ_{(-1,0)}` on
`{0, 1}` and `(1/2) δ_{(0,1)} + (1/2) δ_{(0,-1)}` on `{1, 2}` yields a finite Borel measure on
`Fin 3 → ℝ` matching both clique marginals. -/
private theorem exists_measure_gluing_fin3_chain_witness :
    let Δ : Fin 2 → Finset (Fin 3) := ![{0, 1}, {1, 2}]
    let μ₀ : Measure (Δ 0 → ℝ) :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac (globalProj (Δ 0) ![1, 0, 0]) +
        (1 / 2 : ℝ≥0∞) • Measure.dirac (globalProj (Δ 0) ![-1, 0, 0])
    let μ₁ : Measure (Δ 1 → ℝ) :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac (globalProj (Δ 1) ![0, 0, 1]) +
        (1 / 2 : ℝ≥0∞) • Measure.dirac (globalProj (Δ 1) ![0, 0, -1])
    ∃ μ : Measure (Fin 3 → ℝ), IsFiniteMeasure μ ∧
      μ.map (globalProj (Δ 0)) = μ₀ ∧ μ.map (globalProj (Δ 1)) = μ₁ := by
  intro Δ μ₀ μ₁
  let w : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let pts₀ : Fin 2 → (Δ 0 → ℝ) := ![globalProj (Δ 0) ![1, 0, 0], globalProj (Δ 0) ![-1, 0, 0]]
  let pts₁ : Fin 2 → (Δ 1 → ℝ) := ![globalProj (Δ 1) ![0, 0, 1], globalProj (Δ 1) ![0, 0, -1]]
  have hhalf : ENNReal.ofReal (1 / 2 : ℝ) = (1 / 2 : ℝ≥0∞) := by
    rw [ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  have hμ₀_eq : μ₀ = atomicMeasure w pts₀ := by
    rw [atomicMeasure_def, Fin.sum_univ_two]
    simp only [w, pts₀, Matrix.cons_val_zero, Matrix.cons_val_one, hhalf]
    rfl
  have hμ₁_eq : μ₁ = atomicMeasure w pts₁ := by
    rw [atomicMeasure_def, Fin.sum_univ_two]
    simp only [w, pts₁, Matrix.cons_val_zero, Matrix.cons_val_one, hhalf]
    rfl
  let μ_loc : ∀ i : Fin 2, Measure (Δ i → ℝ)
    | ⟨0, _⟩ => atomicMeasure w pts₀
    | ⟨1, _⟩ => atomicMeasure w pts₁
  have hfin : ∀ i : Fin 2, IsFiniteMeasure (μ_loc i) := by
    intro i
    fin_cases i
    · change IsFiniteMeasure (atomicMeasure w pts₀)
      infer_instance
    · change IsFiniteMeasure (atomicMeasure w pts₁)
      infer_instance
  have hcons : ∀ i : Fin 2, 0 < i.1 →
      ∃ j : Fin 2, j < i ∧ Δ i ∩ (Finset.Iio i).biUnion Δ ⊆ Δ j ∧
        (μ_loc i).map (subsetProj Finset.inter_subset_left) =
          (μ_loc j).map (subsetProj Finset.inter_subset_right) := by
    intro i hi
    fin_cases i
    · exact absurd hi (by decide)
    · refine ⟨0, by decide, by decide, ?_⟩
      change (atomicMeasure w pts₁).map (subsetProj Finset.inter_subset_left) =
        (atomicMeasure w pts₀).map (subsetProj Finset.inter_subset_right)
      rw [atomicMeasure_map w pts₁ (measurable_subsetProj _),
        atomicMeasure_map w pts₀ (measurable_subsetProj _)]
      congr 1
      ext k ⟨t, ht⟩
      have ht1 : t = 1 := by
        fin_cases t <;> simp_all [Δ]
      subst ht1
      fin_cases k <;> simp [pts₀, pts₁, subsetProj_apply, globalProj_apply]
  obtain ⟨μ, hfin_μ, hmarg⟩ :=
    exists_measure_gluing_rip zero_lt_two
      (isMinimalCliqueCover_iff.mp isMinimalCliqueCover_fin3_chain).1 μ_loc hcons
  exact ⟨μ, hfin_μ, (hmarg 0).trans hμ₀_eq.symm, (hmarg 1).trans hμ₁_eq.symm⟩

/-- Negative sharpness witness on `Fin 3`: incompatible marginals `δ_{(0, 0)}` on `{0, 1}` and
`δ_{(1, 0)}` on `{1, 2}` (which assign different values at coordinate `1`) cannot be realized as
the marginals of any measure on `Fin 3 → ℝ`. -/
theorem not_exists_measure_gluing_fin3_inconsistent :
    let Δ : Fin 2 → Finset (Fin 3) := ![{0, 1}, {1, 2}]
    let ν₀ : Measure (Δ 0 → ℝ) := Measure.dirac (globalProj (Δ 0) ![0, 0, 0])
    let ν₁ : Measure (Δ 1 → ℝ) := Measure.dirac (globalProj (Δ 1) ![0, 1, 0])
    ¬ ∃ μ : Measure (Fin 3 → ℝ),
      μ.map (globalProj (Δ 0)) = ν₀ ∧ μ.map (globalProj (Δ 1)) = ν₁ := by
  intro Δ ν₀ ν₁ ⟨μ, h0, h1⟩
  have hmem : (1 : Fin 3) ∈ Δ 0 ∩ Δ 1 := by decide
  let p0 : ↥(Δ 0 ∩ Δ 1) → ℝ := fun _ ↦ 0
  let p1 : ↥(Δ 0 ∩ Δ 1) → ℝ := fun _ ↦ 1
  have hm_eq : Measure.dirac p0 = Measure.dirac p1 := by
    have hL : (μ.map (globalProj (Δ 0))).map (subsetProj Finset.inter_subset_left) =
        Measure.dirac p0 := by
      rw [h0, Measure.map_dirac' (measurable_subsetProj _)]
      congr 1
      ext ⟨t, ht⟩
      have ht1 : t = 1 := by fin_cases t <;> simp_all [Δ]
      subst ht1
      simp [p0, subsetProj_apply, globalProj_apply]
    have hR : (μ.map (globalProj (Δ 1))).map (subsetProj Finset.inter_subset_right) =
        Measure.dirac p1 := by
      rw [h1, Measure.map_dirac' (measurable_subsetProj _)]
      congr 1
      ext ⟨t, ht⟩
      have ht1 : t = 1 := by fin_cases t <;> simp_all [Δ]
      subst ht1
      simp [p1, subsetProj_apply, globalProj_apply]
    rw [map_subsetProj_globalProj, ← map_subsetProj_globalProj μ Finset.inter_subset_right] at hL
    exact hL.symm.trans hR
  have hne : p0 ≠ p1 := fun h ↦ by
    have hv := congrFun h ⟨1, hmem⟩
    norm_num [p0, p1] at hv
  have hdirac := congrArg (fun ν : Measure (↥(Δ 0 ∩ Δ 1) → ℝ) ↦ ν {p0}) hm_eq
  simp [hne] at hdirac

end Witnesses

end PaperLib.Optimization.SparseMoments
