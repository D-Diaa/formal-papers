module

public import PaperLib.Analysis.InnerProductSpace.ExactSystem

import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Riesz–Fischer Families, Minimality, and Nina Bari's Characterization

Foundational Hilbert-space theory of Riesz–Fischer families over `𝕜` (`[RCLike 𝕜]`):

1. **Riesz–Fischer moment solubility (`PaperLib.InnerProductSpace.IsRieszFischerFamily`)**:
   equivalence between `⟪v i, x⟫_𝕜 = c i` and `⟪x, v i⟫_𝕜 = c i` for `c : lp (fun _ : ι ↦ 𝕜) 2`
   and for square-summable coordinate families `Summable (fun i ↦ ‖c i‖ ^ 2)`.
2. **Invariance and minimality**: invariance under index equivalences `ι' ≃ ι`, surjective
   linear isometries `H ≃ₗᵢ[𝕜] H'`, and topological linear isomorphisms `H ≃L[𝕜] H'`; every
   Riesz–Fischer family is minimal (`IsMinimalFamily`), nonvanishing, injective, and linearly
   independent; every orthonormal family and every Riesz sequence in a complete Hilbert space is
   a Riesz–Fischer family.
3. **Closed-graph minimal-norm moment operator & Nina Bari's characterizations**: construction of
   `PaperLib.InnerProductSpace.IsRieszFischerFamily.momentSolutionCLM`
   (`lp (fun _ : ι ↦ 𝕜) 2 →L[𝕜] H`) via Banach's Closed Graph Theorem, Nina Bari's finite-sum
   lower bound characterization `isRieszFischerFamily_iff_finset`, Nina Bari's finite-sum Bessel
   upper bound characterization `isBesselFamily_iff_finset`, and characterization of Riesz
   sequences as Bessel Riesz–Fischer families.

## Main definitions

- `PaperLib.InnerProductSpace.IsRieszFischerFamily`: predicate characterizing families whose
  moment equations `⟪v i, x⟫_𝕜 = c i` are solvable for all `c ∈ ℓ²(ι, 𝕜)`.
- `PaperLib.InnerProductSpace.IsRieszFischerFamily.momentSolutionCLM`: bounded linear minimal-norm
  moment solution operator `ℓ²(ι, 𝕜) →L[𝕜] H` landing in the closed span of `v`.

## Main results

- `PaperLib.InnerProductSpace.isRieszFischerFamily_def`,
  `PaperLib.InnerProductSpace.isRieszFischerFamily_iff`,
  `PaperLib.InnerProductSpace.isRieszFischerFamily_iff_inner_right`,
  `PaperLib.InnerProductSpace.isRieszFischerFamily_iff_forall_summable_norm_sq`,
  `PaperLib.InnerProductSpace.isRieszFischerFamily_iff_forall_summable_norm_sq_inner_right`.
- `PaperLib.InnerProductSpace.isRieszFischerFamily_comp_equiv_iff`,
  `PaperLib.InnerProductSpace.isRieszFischerFamily_map_linearIsometryEquiv_iff`,
  `PaperLib.InnerProductSpace.IsRieszFischerFamily.map_continuousLinearEquiv`,
  `PaperLib.InnerProductSpace.isRieszFischerFamily_map_continuousLinearEquiv_iff`,
  `PaperLib.InnerProductSpace.IsRieszFischerFamily.isMinimalFamily`,
  `PaperLib.InnerProductSpace.IsRieszFischerFamily.ne_zero`,
  `PaperLib.InnerProductSpace.IsRieszFischerFamily.injective`,
  `PaperLib.InnerProductSpace.IsRieszFischerFamily.linearIndependent`,
  `PaperLib.Orthonormal.isRieszFischerFamily`,
  `PaperLib.InnerProductSpace.IsRieszSequence.isRieszFischerFamily`.
- `PaperLib.InnerProductSpace.IsRieszFischerFamily.inner_momentSolutionCLM`,
  `PaperLib.InnerProductSpace.IsRieszFischerFamily.momentSolutionCLM_mem`,
  `PaperLib.InnerProductSpace.IsRieszFischerFamily.eq_momentSolutionCLM`,
  `PaperLib.InnerProductSpace.isRieszFischerFamily_iff_finset`,
  `PaperLib.InnerProductSpace.isBesselFamily_iff_finset`,
  `PaperLib.InnerProductSpace.isRieszSequence_of_isRieszFischerFamily_of_isBesselFamily`,
  `exists_isRieszSequence_iff_isRieszFischerFamily_and_exists_isBesselFamily`
  (in `PaperLib.InnerProductSpace`).

## References

- P. G. Casazza, O. Christensen, S. Li, and A. M. Lindner, *Riesz-Fischer Sequences and Lower
  Frame Bounds*, Z. Anal. Anwend. **21** (2002), 305–314, `doi:10.4171/zaa/1079`.
- I. Amemiya, *A generalization of Riesz-Fischer's theorem*, J. Math. Soc. Japan **5** (1953),
  353–354, `doi:10.2969/jmsj/00530353`.
- O. Christensen, *An Introduction to Frames and Riesz Bases*, Birkhäuser, 2003,
  `doi:10.1007/978-0-8176-8224-8`.
- C. Heil, *A Basis Theory Primer*, Birkhäuser, 2010, `doi:10.1007/978-0-8176-4687-5`.
-/

public noncomputable section

open Filter Set Topology ContinuousLinearMap _root_.InnerProductSpace
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate lp

namespace PaperLib.InnerProductSpace

/-! ### Riesz–Fischer moment definition, equivalences, and invariance -/

section Defs

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

variable (𝕜) in
/-- An indexed family `v : ι → H` over `𝕜` is a Riesz–Fischer family if for every
square-summable family `c : lp (fun _ : ι ↦ 𝕜) 2`, there exists `x : H` solving the moment
equations `⟪v i, x⟫_𝕜 = c i` for all `i : ι`. -/
def IsRieszFischerFamily (v : ι → H) : Prop :=
  ∀ c : lp (fun _ : ι ↦ 𝕜) 2, ∃ x : H, ∀ i : ι, ⟪v i, x⟫_𝕜 = c i

variable (𝕜) in
/-- Definitional equation for `PaperLib.InnerProductSpace.IsRieszFischerFamily`. -/
theorem isRieszFischerFamily_def (v : ι → H) :
    IsRieszFischerFamily 𝕜 v =
      (∀ c : lp (fun _ : ι ↦ 𝕜) 2, ∃ x : H, ∀ i : ι, ⟪v i, x⟫_𝕜 = c i) := by rfl

/-- Characterization of `PaperLib.InnerProductSpace.IsRieszFischerFamily`. -/
@[grind =]
theorem isRieszFischerFamily_iff {v : ι → H} :
    IsRieszFischerFamily 𝕜 v ↔
      ∀ c : lp (fun _ : ι ↦ 𝕜) 2, ∃ x : H, ∀ i : ι, ⟪v i, x⟫_𝕜 = c i := by rfl

/-- Characterization of `IsRieszFischerFamily` in terms of coordinate families
`c : ι → 𝕜` satisfying `Summable (fun i ↦ ‖c i‖ ^ 2)`. -/
theorem isRieszFischerFamily_iff_forall_summable_norm_sq {v : ι → H} :
    IsRieszFischerFamily 𝕜 v ↔
      ∀ c : ι → 𝕜, Summable (fun i ↦ ‖c i‖ ^ 2) → ∃ x : H, ∀ i : ι, ⟪v i, x⟫_𝕜 = c i := by
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  have hpos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by rw [h2]; positivity
  rw [isRieszFischerFamily_iff]
  refine ⟨fun h c hc ↦ ?_, fun h c ↦ ?_⟩
  · exact h ⟨c, (memℓp_gen_iff hpos).mpr (by simpa [h2, Real.rpow_two] using hc)⟩
  · exact h c (by simpa [h2, Real.rpow_two] using (memℓp_gen_iff hpos).mp (lp.memℓp c))

/-- Characterization of `IsRieszFischerFamily` via right-inner moment solubility
`⟪x, v i⟫_𝕜 = c i` for square-summable coordinate families `c : ι → 𝕜`. -/
theorem isRieszFischerFamily_iff_forall_summable_norm_sq_inner_right {v : ι → H} :
    IsRieszFischerFamily 𝕜 v ↔
      ∀ c : ι → 𝕜, Summable (fun i ↦ ‖c i‖ ^ 2) → ∃ x : H, ∀ i : ι, ⟪x, v i⟫_𝕜 = c i := by
  rw [isRieszFischerFamily_iff_forall_summable_norm_sq]
  refine ⟨fun h c hc ↦ ?_, fun h c hc ↦ ?_⟩
  · obtain ⟨x, hx⟩ := h (fun i ↦ star (c i)) (by simpa [norm_star] using hc)
    refine ⟨x, fun i ↦ ?_⟩
    rw [← inner_conj_symm, hx i, starRingEnd_apply, star_star]
  · obtain ⟨x, hx⟩ := h (fun i ↦ star (c i)) (by simpa [norm_star] using hc)
    refine ⟨x, fun i ↦ ?_⟩
    rw [← inner_conj_symm, hx i, starRingEnd_apply, star_star]

/-- Equivalence between `IsRieszFischerFamily` and right-inner moment solubility
`⟪x, v i⟫_𝕜 = c i` for all `c : lp (fun _ : ι ↦ 𝕜) 2`. -/
theorem isRieszFischerFamily_iff_inner_right {v : ι → H} :
    IsRieszFischerFamily 𝕜 v ↔
      ∀ c : lp (fun _ : ι ↦ 𝕜) 2, ∃ x : H, ∀ i : ι, ⟪x, v i⟫_𝕜 = c i := by
  rw [isRieszFischerFamily_iff_forall_summable_norm_sq_inner_right]
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  have hpos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by rw [h2]; positivity
  refine ⟨fun h c ↦ ?_, fun h c hc ↦ ?_⟩
  · exact h c (by simpa [h2, Real.rpow_two] using (memℓp_gen_iff hpos).mp (lp.memℓp c))
  · exact h ⟨c, (memℓp_gen_iff hpos).mpr (by simpa [h2, Real.rpow_two] using hc)⟩

/-- Equivalence of `IsRieszFischerFamily` under index reparametrization by `σ : ι' ≃ ι`. -/
theorem isRieszFischerFamily_comp_equiv_iff {ι' : Type*} {v : ι → H} (σ : ι' ≃ ι) :
    IsRieszFischerFamily 𝕜 (v ∘ σ) ↔ IsRieszFischerFamily 𝕜 v := by
  rw [isRieszFischerFamily_iff_forall_summable_norm_sq,
    isRieszFischerFamily_iff_forall_summable_norm_sq]
  refine ⟨fun h c hc ↦ ?_, fun h c hc ↦ ?_⟩
  · have hc' : Summable (fun i' : ι' ↦ ‖c (σ i')‖ ^ 2) :=
      (σ.summable_iff (f := fun i ↦ ‖c i‖ ^ 2)).mpr hc
    obtain ⟨x, hx⟩ := h (c ∘ σ) hc'
    refine ⟨x, fun i ↦ ?_⟩
    simpa [Function.comp_def] using hx (σ.symm i)
  · have hc' : Summable (fun i : ι ↦ ‖c (σ.symm i)‖ ^ 2) :=
      (σ.symm.summable_iff (f := fun i' ↦ ‖c i'‖ ^ 2)).mpr hc
    obtain ⟨x, hx⟩ := h (c ∘ σ.symm) hc'
    refine ⟨x, fun i' ↦ ?_⟩
    simpa [Function.comp_def] using hx (σ i')

/-- Invariance of `IsRieszFischerFamily` under a surjective linear isometry `e : H ≃ₗᵢ[𝕜] H'`. -/
theorem isRieszFischerFamily_map_linearIsometryEquiv_iff {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace 𝕜 H'] {v : ι → H} (e : H ≃ₗᵢ[𝕜] H') :
    IsRieszFischerFamily 𝕜 (fun i ↦ e (v i)) ↔ IsRieszFischerFamily 𝕜 v := by
  simp only [isRieszFischerFamily_iff]
  refine ⟨fun h c ↦ ?_, fun h c ↦ ?_⟩
  · obtain ⟨y, hy⟩ := h c
    refine ⟨e.symm y, fun i ↦ ?_⟩
    rw [← e.inner_map_map (v i) (e.symm y), e.apply_symm_apply, hy i]
  · obtain ⟨x, hx⟩ := h c
    refine ⟨e x, fun i ↦ ?_⟩
    rw [e.inner_map_map, hx i]

/-- Every Riesz–Fischer family in an inner product space is minimal. -/
theorem IsRieszFischerFamily.isMinimalFamily {v : ι → H} (hv : IsRieszFischerFamily 𝕜 v) :
    IsMinimalFamily 𝕜 v := by
  classical
  have hbio : ∃ g : ι → H, IsBiorthogonal 𝕜 v g := by
    choose g hg using fun j : ι ↦ hv (lp.single 2 j (1 : 𝕜))
    refine ⟨g, isBiorthogonal_iff_ite.mpr fun i j ↦ ?_⟩
    rw [hg j i, lp.single_apply, Pi.single_apply]
  exact hbio.choose_spec.isMinimalFamily

/-- Every vector in a Riesz–Fischer family is nonzero. -/
theorem IsRieszFischerFamily.ne_zero {v : ι → H} (hv : IsRieszFischerFamily 𝕜 v) (i : ι) :
    v i ≠ 0 :=
  hv.isMinimalFamily.ne_zero i

/-- Every Riesz–Fischer family is injective. -/
theorem IsRieszFischerFamily.injective {v : ι → H} (hv : IsRieszFischerFamily 𝕜 v) :
    Function.Injective v :=
  hv.isMinimalFamily.injective

/-- Every Riesz–Fischer family is `𝕜`-linearly independent. -/
theorem IsRieszFischerFamily.linearIndependent {v : ι → H} (hv : IsRieszFischerFamily 𝕜 v) :
    LinearIndependent 𝕜 v :=
  hv.isMinimalFamily.linearIndependent

end Defs

/-! ### Complete-space invariance, orthonormal/Riesz bridges, and Closed Graph operator -/

section CompleteSpaceTheory

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- Transport of `IsRieszFischerFamily` along a topological linear isomorphism `e : H ≃L[𝕜] H'`. -/
theorem IsRieszFischerFamily.map_continuousLinearEquiv {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace 𝕜 H'] [CompleteSpace H'] {v : ι → H} (hv : IsRieszFischerFamily 𝕜 v)
    (e : H ≃L[𝕜] H') : IsRieszFischerFamily 𝕜 (fun i ↦ e (v i)) := by
  rw [isRieszFischerFamily_iff]
  intro c
  obtain ⟨x, hx⟩ := hv c
  refine ⟨(e.symm : H' →L[𝕜] H).adjoint x, fun i ↦ ?_⟩
  calc ⟪e (v i), (e.symm : H' →L[𝕜] H).adjoint x⟫_𝕜
      = ⟪(e.symm : H' →L[𝕜] H) (e (v i)), x⟫_𝕜 :=
        (e.symm : H' →L[𝕜] H).adjoint_inner_right (e (v i)) x
    _ = ⟪v i, x⟫_𝕜 := by rw [ContinuousLinearEquiv.coe_coe, e.symm_apply_apply]
    _ = c i := hx i

/-- Invariance of `IsRieszFischerFamily` under a topological linear isomorphism `e : H ≃L[𝕜] H'`. -/
theorem isRieszFischerFamily_map_continuousLinearEquiv_iff {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace 𝕜 H'] [CompleteSpace H'] {v : ι → H} (e : H ≃L[𝕜] H') :
    IsRieszFischerFamily 𝕜 (fun i ↦ e (v i)) ↔ IsRieszFischerFamily 𝕜 v :=
  ⟨fun h ↦ by simpa using h.map_continuousLinearEquiv e.symm,
    fun h ↦ h.map_continuousLinearEquiv e⟩

omit [CompleteSpace H] in
private lemma mem_closure_span_orthogonal_iff {v : ι → H} {z : H} :
    z ∈ ((Submodule.span 𝕜 (Set.range v)).topologicalClosure)ᗮ ↔ ∀ i : ι, ⟪v i, z⟫_𝕜 = 0 := by
  rw [Submodule.mem_orthogonal]
  refine ⟨fun hz i ↦ hz (v i) (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨i, rfl⟩)),
    fun hz y hy ↦ ?_⟩
  have hclosed : IsClosed {w : H | ⟪w, z⟫_𝕜 = 0} :=
    isClosed_eq (continuous_id.inner continuous_const) continuous_const
  have hsub : (Submodule.span 𝕜 (Set.range v) : Set H) ⊆ {w : H | ⟪w, z⟫_𝕜 = 0} := by
    intro w hw
    refine Submodule.span_induction ?_ (by simp)
      (fun a b _ _ ha hb ↦ by
        change ⟪a, z⟫_𝕜 = 0 at ha; change ⟪b, z⟫_𝕜 = 0 at hb
        change ⟪a + b, z⟫_𝕜 = 0; rw [inner_add_left, ha, hb, add_zero])
      (fun c a _ ha ↦ by
        change ⟪a, z⟫_𝕜 = 0 at ha; change ⟪c • a, z⟫_𝕜 = 0
        rw [inner_smul_left, ha, mul_zero]) hw
    rintro _ ⟨i, rfl⟩
    exact hz i
  exact closure_minimal hsub hclosed hy

private lemma existsUnique_momentSolution_subspace {v : ι → H} (hv : IsRieszFischerFamily 𝕜 v)
    (c : lp (fun _ : ι ↦ 𝕜) 2) :
    ∃! u : (Submodule.span 𝕜 (Set.range v)).topologicalClosure,
      ∀ i : ι, ⟪v i, (u : H)⟫_𝕜 = c i := by
  set U : Submodule 𝕜 H := (Submodule.span 𝕜 (Set.range v)).topologicalClosure
  have : CompleteSpace U := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  obtain ⟨x, hx⟩ := hv c
  refine ⟨U.orthogonalProjectionOnto x, fun i ↦ ?_, fun u hu ↦ ?_⟩
  · have hvi : v i ∈ U := Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨i, rfl⟩)
    have horth : x - (U.orthogonalProjectionOnto x : H) ∈ Uᗮ := by
      have hsp := U.sub_starProjection_mem_orthogonal x
      rwa [U.starProjection_apply] at hsp
    have hzero : ⟪v i, x - (U.orthogonalProjectionOnto x : H)⟫_𝕜 = 0 :=
      (Submodule.mem_orthogonal U _).mp horth (v i) hvi
    rw [inner_sub_right, sub_eq_zero] at hzero
    exact hzero.symm.trans (hx i)
  · rw [← sub_eq_zero]
    have horth : ((u - U.orthogonalProjectionOnto x : U) : H) ∈ Uᗮ := by
      rw [mem_closure_span_orthogonal_iff]
      intro i
      have hvi : v i ∈ U := Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨i, rfl⟩)
      have horthx : x - (U.orthogonalProjectionOnto x : H) ∈ Uᗮ := by
        have hsp := U.sub_starProjection_mem_orthogonal x
        rwa [U.starProjection_apply] at hsp
      have hproj : ⟪v i, (U.orthogonalProjectionOnto x : H)⟫_𝕜 = c i := by
        have hz := (Submodule.mem_orthogonal U _).mp horthx (v i) hvi
        rw [inner_sub_right, sub_eq_zero] at hz
        exact hz.symm.trans (hx i)
      rw [Submodule.coe_sub, inner_sub_right, hu i, hproj, sub_self]
    have hself : ⟪((u - U.orthogonalProjectionOnto x : U) : H),
        ((u - U.orthogonalProjectionOnto x : U) : H)⟫_𝕜 = 0 :=
      (Submodule.mem_orthogonal U _).mp horth _ (u - U.orthogonalProjectionOnto x).2
    exact Subtype.ext (inner_self_eq_zero.mp hself)

private def momentSolutionSubLinearMap {v : ι → H} (hv : IsRieszFischerFamily 𝕜 v) :
    lp (fun _ : ι ↦ 𝕜) 2 →ₗ[𝕜] (Submodule.span 𝕜 (Set.range v)).topologicalClosure where
  toFun c := (existsUnique_momentSolution_subspace hv c).choose
  map_add' c₁ c₂ := by
    have hspec := (existsUnique_momentSolution_subspace hv (c₁ + c₂)).choose_spec
    exact (hspec.2
      ((existsUnique_momentSolution_subspace hv c₁).choose +
        (existsUnique_momentSolution_subspace hv c₂).choose) fun i ↦ by
      rw [Submodule.coe_add, inner_add_right,
        (existsUnique_momentSolution_subspace hv c₁).choose_spec.1 i,
        (existsUnique_momentSolution_subspace hv c₂).choose_spec.1 i, lp.coeFn_add,
        Pi.add_apply]).symm
  map_smul' a c := by
    have hspec := (existsUnique_momentSolution_subspace hv (a • c)).choose_spec
    refine (hspec.2 (a • (existsUnique_momentSolution_subspace hv c).choose) fun i ↦ ?_).symm
    rw [Submodule.coe_smul, inner_smul_right,
      (existsUnique_momentSolution_subspace hv c).choose_spec.1 i, lp.coeFn_smul, Pi.smul_apply,
      smul_eq_mul]

private lemma continuous_lp_eval (i : ι) :
    Continuous (fun c : lp (fun _ : ι ↦ 𝕜) 2 ↦ c i) := by
  rw [Metric.continuous_iff]
  intro c ε hε
  refine ⟨ε, hε, fun d hd ↦ ?_⟩
  rw [dist_eq_norm] at hd ⊢
  calc ‖d i - c i‖ = ‖(d - c) i‖ := rfl
    _ ≤ ‖d - c‖ := lp.norm_apply_le_norm (by norm_num) (d - c) i
    _ < ε := hd

private def momentSolutionSubCLM {v : ι → H} (hv : IsRieszFischerFamily 𝕜 v) :
    lp (fun _ : ι ↦ 𝕜) 2 →L[𝕜] (Submodule.span 𝕜 (Set.range v)).topologicalClosure :=
  have : CompleteSpace (Submodule.span 𝕜 (Set.range v)).topologicalClosure :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  ContinuousLinearMap.ofSeqClosedGraph (g := momentSolutionSubLinearMap hv)
    fun u c y hu hy ↦ by
      have hspec := (existsUnique_momentSolution_subspace hv c).choose_spec
      refine hspec.2 y fun i ↦ ?_
      have hsub : Tendsto (fun n : ℕ ↦ ((u n : lp (fun _ : ι ↦ 𝕜) 2) i)) atTop (𝓝 (c i)) :=
        (continuous_lp_eval i).continuousAt.tendsto.comp hu
      have hval : Tendsto
          (fun n : ℕ ↦ ⟪v i, ((momentSolutionSubLinearMap hv (u n) :
            (Submodule.span 𝕜 (Set.range v)).topologicalClosure) : H)⟫_𝕜)
          atTop (𝓝 ⟪v i, (y : H)⟫_𝕜) := by
        have hcont : Continuous
            (fun z : (Submodule.span 𝕜 (Set.range v)).topologicalClosure ↦ ⟪v i, (z : H)⟫_𝕜) :=
          (innerSL 𝕜 (v i)).continuous.comp continuous_subtype_val
        exact hcont.continuousAt.tendsto.comp hy
      have heq : (fun n : ℕ ↦ ⟪v i, ((momentSolutionSubLinearMap hv (u n) :
          (Submodule.span 𝕜 (Set.range v)).topologicalClosure) : H)⟫_𝕜) =
          fun n : ℕ ↦ (u n : lp (fun _ : ι ↦ 𝕜) 2) i := funext fun n ↦
        (existsUnique_momentSolution_subspace hv (u n)).choose_spec.1 i
      rw [heq] at hval
      exact tendsto_nhds_unique hval hsub

/-- Bounded linear minimal-norm moment solution operator `R : ℓ²(ι, 𝕜) →L[𝕜] H` associated to a
Riesz–Fischer family `v` in a complete Hilbert space `H`, mapping `c` into the closed span of `v`
with `⟪v i, R c⟫_𝕜 = c i`. -/
def IsRieszFischerFamily.momentSolutionCLM {v : ι → H} (hv : IsRieszFischerFamily 𝕜 v) :
    lp (fun _ : ι ↦ 𝕜) 2 →L[𝕜] H :=
  (Submodule.span 𝕜 (Set.range v)).topologicalClosure.subtypeL.comp (momentSolutionSubCLM hv)

/-- Moment equation `⟪v i, hv.momentSolutionCLM c⟫_𝕜 = c i` for all `c : ℓ²(ι, 𝕜)` and `i : ι`. -/
@[simp]
theorem IsRieszFischerFamily.inner_momentSolutionCLM {v : ι → H} (hv : IsRieszFischerFamily 𝕜 v)
    (c : lp (fun _ : ι ↦ 𝕜) 2) (i : ι) :
    ⟪v i, hv.momentSolutionCLM c⟫_𝕜 = c i :=
  (existsUnique_momentSolution_subspace hv c).choose_spec.1 i

/-- Range membership
`hv.momentSolutionCLM c ∈ (Submodule.span 𝕜 (Set.range v)).topologicalClosure`. -/
theorem IsRieszFischerFamily.momentSolutionCLM_mem {v : ι → H} (hv : IsRieszFischerFamily 𝕜 v)
    (c : lp (fun _ : ι ↦ 𝕜) 2) :
    hv.momentSolutionCLM c ∈ (Submodule.span 𝕜 (Set.range v)).topologicalClosure :=
  (momentSolutionSubCLM hv c).2

/-- Uniqueness of the closed-span moment solution `hv.momentSolutionCLM c`. -/
theorem IsRieszFischerFamily.eq_momentSolutionCLM {v : ι → H} (hv : IsRieszFischerFamily 𝕜 v)
    {c : lp (fun _ : ι ↦ 𝕜) 2} {x : H}
    (hx_mem : x ∈ (Submodule.span 𝕜 (Set.range v)).topologicalClosure)
    (hx_mom : ∀ i : ι, ⟪v i, x⟫_𝕜 = c i) :
    x = hv.momentSolutionCLM c := by
  have hspec := (existsUnique_momentSolution_subspace hv c).choose_spec
  exact congrArg Subtype.val (hspec.2 ⟨x, hx_mem⟩ hx_mom)

end CompleteSpaceTheory

/-! ### Nina Bari's finite-sum characterization of Bessel families -/

section BesselFinsetCharacterization

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- **Nina Bari's finite-sum characterization of Bessel families**: for any `0 ≤ B`, a family
`v : ι → H` is a `B`-Bessel family if and only if every finite linear combination satisfies
`‖∑ i ∈ s, β i • v i‖ ^ 2 ≤ B * ∑ i ∈ s, ‖β i‖ ^ 2`. -/
theorem isBesselFamily_iff_finset {v : ι → H} {B : ℝ} (hB : 0 ≤ B) :
    IsBesselFamily 𝕜 v B ↔
      ∀ (s : Finset ι) (β : ι → 𝕜),
        ‖∑ i ∈ s, β i • v i‖ ^ 2 ≤ B * (∑ i ∈ s, ‖β i‖ ^ 2) := by
  refine ⟨fun hv s β ↦ ?_, fun hfin ↦ ?_⟩
  · let y : H := ∑ i ∈ s, β i • v i
    have hcs : (∑ i ∈ s, ‖β i‖ * ‖⟪v i, y⟫_𝕜‖) ^ 2 ≤
        (∑ i ∈ s, ‖β i‖ ^ 2) * (∑ i ∈ s, ‖⟪v i, y⟫_𝕜‖ ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq s (fun i ↦ ‖β i‖) (fun i ↦ ‖⟪v i, y⟫_𝕜‖)
    have hre : ‖y‖ ^ 2 ≤ ∑ i ∈ s, ‖β i‖ * ‖⟪v i, y⟫_𝕜‖ := by
      have h1 : ‖y‖ ^ 2 = RCLike.re ⟪y, y⟫_𝕜 := (inner_self_eq_norm_sq (𝕜 := 𝕜) y).symm
      rw [h1]
      simp only [y, sum_inner, inner_smul_left, map_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      calc RCLike.re (star (β i) * ⟪v i, y⟫_𝕜)
          ≤ ‖star (β i) * ⟪v i, y⟫_𝕜‖ := RCLike.re_le_norm _
        _ = ‖β i‖ * ‖⟪v i, y⟫_𝕜‖ := by rw [norm_mul, norm_star]
    have hsum_inner : ∑ i ∈ s, ‖⟪v i, y⟫_𝕜‖ ^ 2 ≤ B * ‖y‖ ^ 2 :=
      ((hv.summable y).sum_le_tsum s fun _ _ ↦ sq_nonneg _).trans (hv.tsum_le y)
    rcases eq_or_lt_of_le (norm_nonneg y) with hy0 | hypos
    · rw [← hy0, zero_pow two_ne_zero]
      exact mul_nonneg hB (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    · have hy_sq_pos : 0 < ‖y‖ ^ 2 := sq_pos_of_pos hypos
      have h4 : ‖y‖ ^ 2 * ‖y‖ ^ 2 ≤ ‖y‖ ^ 2 * (B * ∑ i ∈ s, ‖β i‖ ^ 2) := by
        calc ‖y‖ ^ 2 * ‖y‖ ^ 2
            = (‖y‖ ^ 2) ^ 2 := (sq _).symm
          _ ≤ (∑ i ∈ s, ‖β i‖ * ‖⟪v i, y⟫_𝕜‖) ^ 2 :=
              pow_le_pow_left₀ (sq_nonneg _) hre 2
          _ ≤ (∑ i ∈ s, ‖β i‖ ^ 2) * (∑ i ∈ s, ‖⟪v i, y⟫_𝕜‖ ^ 2) := hcs
          _ ≤ (∑ i ∈ s, ‖β i‖ ^ 2) * (B * ‖y‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hsum_inner (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          _ = ‖y‖ ^ 2 * (B * ∑ i ∈ s, ‖β i‖ ^ 2) := by ring
      exact le_of_mul_le_mul_left h4 hy_sq_pos
  · have hb := isBesselFamily_of_finset_synthesis_bound (𝕜 := 𝕜) (w := v) (C := √B) fun s β ↦ by
      rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_mul hB]
      exact Real.sqrt_le_sqrt (hfin s β)
    rwa [Real.sq_sqrt hB] at hb

end BesselFinsetCharacterization

/-! ### Nina Bari's finite-sum characterization of Riesz–Fischer families & Riesz sequences -/

section NinaBariRieszFischer

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

private lemma rieszFischer_finset_bound_of_momentSolutionCLM {v : ι → H}
    (hv : IsRieszFischerFamily 𝕜 v) :
    ∃ A > 0, ∀ (s : Finset ι) (β : ι → 𝕜),
      A * (∑ i ∈ s, ‖β i‖ ^ 2) ≤ ‖∑ i ∈ s, β i • v i‖ ^ 2 := by
  classical
  let R := hv.momentSolutionCLM
  let M : ℝ := max ‖R‖ 1
  have hM_one : 1 ≤ M := le_max_right _ _
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_one
  have hM_sq_pos : 0 < M ^ 2 := sq_pos_of_pos hM_pos
  refine ⟨(M ^ 2)⁻¹, inv_pos.mpr hM_sq_pos, fun s β ↦ ?_⟩
  let c : lp (fun _ : ι ↦ 𝕜) 2 := ∑ i ∈ s, lp.single 2 i (β i)
  let y : H := ∑ i ∈ s, β i • v i
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  have hc_norm : ‖c‖ ^ 2 = ∑ i ∈ s, ‖β i‖ ^ 2 := by
    have hn := lp.norm_sum_single (E := fun _ : ι ↦ 𝕜) (p := 2) (by rw [h2]; positivity) β s
    rw [h2] at hn
    simpa [c, Real.rpow_two] using hn
  have hci : ∀ i ∈ s, c i = β i := fun i hi ↦ by
    simp only [c, lp.coeFn_sum, Finset.sum_apply, lp.single_apply, Pi.single_apply]
    exact (Finset.sum_ite_eq s i β).trans (ite_eq_left_iff.mpr fun hnot ↦ (hnot hi).elim)
  have hinner : ⟪R c, y⟫_𝕜 = ∑ i ∈ s, ((‖β i‖ ^ 2 : ℝ) : 𝕜) := by
    simp only [y, inner_sum, inner_smul_right]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [← inner_conj_symm, hv.inner_momentSolutionCLM, hci i hi, RCLike.mul_conj,
      RCLike.ofReal_pow]
  have hre : ∑ i ∈ s, ‖β i‖ ^ 2 = RCLike.re ⟪R c, y⟫_𝕜 := by
    rw [hinner, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ (RCLike.ofReal_re _).symm
  have hle : ∑ i ∈ s, ‖β i‖ ^ 2 ≤ M * ‖c‖ * ‖y‖ := by
    calc ∑ i ∈ s, ‖β i‖ ^ 2
        = RCLike.re ⟪R c, y⟫_𝕜 := hre
      _ ≤ ‖⟪R c, y⟫_𝕜‖ := RCLike.re_le_norm _
      _ ≤ ‖R c‖ * ‖y‖ := norm_inner_le_norm (R c) y
      _ ≤ (‖R‖ * ‖c‖) * ‖y‖ := mul_le_mul_of_nonneg_right (R.le_opNorm c) (norm_nonneg y)
      _ ≤ (M * ‖c‖) * ‖y‖ := by
          gcongr
          exact le_max_left _ _
      _ = M * ‖c‖ * ‖y‖ := by ring
  set S : ℝ := ∑ i ∈ s, ‖β i‖ ^ 2
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rcases eq_or_lt_of_le hS_nonneg with hS0 | hSpos
  · rw [← hS0, mul_zero]
    exact sq_nonneg _
  · have hsq : S * S ≤ S * (M ^ 2 * ‖y‖ ^ 2) := by
      calc S * S = S ^ 2 := (sq S).symm
        _ ≤ (M * ‖c‖ * ‖y‖) ^ 2 := pow_le_pow_left₀ hS_nonneg hle 2
        _ = M ^ 2 * ‖c‖ ^ 2 * ‖y‖ ^ 2 := by ring
        _ = S * (M ^ 2 * ‖y‖ ^ 2) := by rw [hc_norm]; ring
    have hmul : S ≤ M ^ 2 * ‖y‖ ^ 2 := le_of_mul_le_mul_left hsq hSpos
    exact (inv_mul_le_iff₀ hM_sq_pos).mpr hmul

private lemma isRieszFischerFamily_of_finset_lower_bound {v : ι → H} {A : ℝ} (hA : 0 < A)
    (hfin : ∀ (s : Finset ι) (β : ι → 𝕜),
      A * (∑ i ∈ s, ‖β i‖ ^ 2) ≤ ‖∑ i ∈ s, β i • v i‖ ^ 2) :
    IsRieszFischerFamily 𝕜 v := by
  classical
  have hli : LinearIndependent 𝕜 v := by
    rw [linearIndependent_iff]
    intro c hc
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at hc
    have hbound := hfin c.support c
    rw [hc, norm_zero, zero_pow two_ne_zero] at hbound
    have hsum_le : ∑ i ∈ c.support, ‖c i‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hbound hA
    have hsum_eq : ∑ i ∈ c.support, ‖c i‖ ^ 2 = 0 :=
      le_antisymm hsum_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hterm_zero : ∀ i ∈ c.support, ‖c i‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum_eq
    ext i
    by_cases hi : i ∈ c.support
    · exact norm_eq_zero.mp (sq_eq_zero_iff.mp (hterm_zero i hi))
    · exact Finsupp.notMem_support_iff.mp hi
  let W : Submodule 𝕜 H := Submodule.span 𝕜 (Set.range v)
  let U : Submodule 𝕜 H := W.topologicalClosure
  have : CompleteSpace U := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let b : Module.Basis ι 𝕜 W := Module.Basis.span hli
  let f₀ : ι → lp (fun _ : ι ↦ 𝕜) 2 := fun i ↦ lp.single 2 i (1 : 𝕜)
  let T₀ : W →ₗ[𝕜] lp (fun _ : ι ↦ 𝕜) 2 :=
    (Finsupp.linearCombination 𝕜 f₀).comp b.repr.toLinearMap
  have hT₀_norm : ∀ w : W, ‖T₀ w‖ ^ 2 ≤ A⁻¹ * ‖w‖ ^ 2 := fun w ↦ by
    let d : ι →₀ 𝕜 := b.repr w
    have hT₀w : T₀ w = ∑ i ∈ d.support, lp.single 2 i (d i) := by
      simp only [T₀, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        Finsupp.linearCombination_apply, Finsupp.sum, f₀]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hsm := lp.single_smul (E := fun _ : ι ↦ 𝕜) (2 : ℝ≥0∞) i (d i) (1 : 𝕜)
      simpa [smul_eq_mul, mul_one] using hsm.symm
    have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
    have hnorm_sq : ‖T₀ w‖ ^ 2 = ∑ i ∈ d.support, ‖d i‖ ^ 2 := by
      rw [hT₀w]
      have hn := lp.norm_sum_single (E := fun _ : ι ↦ 𝕜) (p := 2)
        (by rw [h2]; positivity) d d.support
      rw [h2] at hn
      simpa [Real.rpow_two] using hn
    have hw_eq : (w : H) = ∑ i ∈ d.support, d i • v i := by
      have hlin := b.linearCombination_repr w
      rw [Finsupp.linearCombination_apply, Finsupp.sum] at hlin
      have hcoe := congrArg (fun z : W ↦ (z : H)) hlin
      simp only [Submodule.coe_sum, SetLike.val_smul] at hcoe
      rw [← hcoe]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hbi : (b i : H) = v i := congrArg Subtype.val (Module.Basis.span_apply hli i)
      rw [hbi]
    have hlow := hfin d.support d
    rw [← hw_eq, Submodule.norm_coe, ← hnorm_sq] at hlow
    exact (le_inv_mul_iff₀ hA).mpr hlow
  let incl : W →ₗ[𝕜] U := Submodule.inclusion (Submodule.le_topologicalClosure W)
  have hd_incl : DenseRange incl := by
    rw [Metric.denseRange_iff]
    intro u r hr
    have hu : (u : H) ∈ closure (W : Set H) := u.2
    obtain ⟨x, hxW, hdist⟩ := Metric.mem_closure_iff.mp hu r hr
    exact ⟨⟨x, hxW⟩, by simpa [incl, Subtype.dist_eq] using hdist⟩
  have hbound_incl : ∃ C : ℝ, ∀ w : W, ‖T₀ w‖ ≤ C * ‖incl w‖ := by
    refine ⟨√(A⁻¹), fun w ↦ ?_⟩
    have h1 : ‖T₀ w‖ ^ 2 ≤ A⁻¹ * ‖incl w‖ ^ 2 := by
      simpa [incl] using hT₀_norm w
    have h2 : √(‖T₀ w‖ ^ 2) ≤ √(A⁻¹ * ‖incl w‖ ^ 2) := Real.sqrt_le_sqrt h1
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (inv_nonneg.mpr hA.le),
      Real.sqrt_sq (norm_nonneg _)] at h2
    exact h2
  let T_ext : U →L[𝕜] lp (fun _ : ι ↦ 𝕜) 2 := T₀.extendOfNorm incl
  have hT_ext_basis : ∀ i : ι,
      T_ext ⟨v i, Submodule.le_topologicalClosure W (Submodule.subset_span ⟨i, rfl⟩)⟩ =
        lp.single 2 i (1 : 𝕜) := fun i ↦ by
    let wi : W := ⟨v i, Submodule.subset_span ⟨i, rfl⟩⟩
    have hincl : incl wi =
        ⟨v i, Submodule.le_topologicalClosure W (Submodule.subset_span ⟨i, rfl⟩)⟩ := rfl
    rw [← hincl, T₀.extendOfNorm_eq hd_incl hbound_incl wi]
    have hwi : wi = b i := (Module.Basis.span_apply hli i).symm
    simp only [T₀, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hwi,
      Module.Basis.repr_self, Finsupp.linearCombination_single, one_smul, f₀]
  let Ψ : H →L[𝕜] lp (fun _ : ι ↦ 𝕜) 2 := T_ext.comp U.orthogonalProjectionOnto
  rw [isRieszFischerFamily_iff]
  intro c
  refine ⟨Ψ.adjoint c, fun i ↦ ?_⟩
  have hvi_U : U.orthogonalProjectionOnto (v i) =
      ⟨v i, Submodule.le_topologicalClosure W (Submodule.subset_span ⟨i, rfl⟩)⟩ :=
    Subtype.ext <| U.starProjection_eq_self_iff.mpr
      (Submodule.le_topologicalClosure W (Submodule.subset_span ⟨i, rfl⟩))
  have hΨ : Ψ (v i) = lp.single 2 i (1 : 𝕜) := by
    simp only [Ψ, ContinuousLinearMap.comp_apply, hvi_U, hT_ext_basis]
  calc ⟪v i, Ψ.adjoint c⟫_𝕜
      = ⟪Ψ (v i), c⟫_𝕜 := Ψ.adjoint_inner_right (v i) c
    _ = ⟪lp.single 2 i (1 : 𝕜), c⟫_𝕜 := by rw [hΨ]
    _ = c i := by simp [lp.inner_single_left]

/-- **Nina Bari's finite-sum characterization of Riesz–Fischer families**: in a complete Hilbert
space `H`, `v : ι → H` is a Riesz–Fischer family if and only if there exists `A > 0` such that
`A * ∑ i ∈ s, ‖β i‖ ^ 2 ≤ ‖∑ i ∈ s, β i • v i‖ ^ 2` for every `s : Finset ι` and `β : ι → 𝕜`. -/
theorem isRieszFischerFamily_iff_finset {v : ι → H} :
    IsRieszFischerFamily 𝕜 v ↔
      ∃ A > 0, ∀ (s : Finset ι) (β : ι → 𝕜),
        A * (∑ i ∈ s, ‖β i‖ ^ 2) ≤ ‖∑ i ∈ s, β i • v i‖ ^ 2 :=
  ⟨rieszFischer_finset_bound_of_momentSolutionCLM,
    fun ⟨_, hA, hfin⟩ ↦ isRieszFischerFamily_of_finset_lower_bound hA hfin⟩

/-- Every `(A, B)`-Riesz sequence in a complete Hilbert space is a Riesz–Fischer family. -/
theorem IsRieszSequence.isRieszFischerFamily {v : ι → H} {A B : ℝ}
    (hr : IsRieszSequence 𝕜 v A B) : IsRieszFischerFamily 𝕜 v :=
  isRieszFischerFamily_iff_finset.mpr ⟨A, (isRieszSequence_iff.mp hr).1, hr.le_norm_sum_sq⟩

/-- In a complete Hilbert space, if `v` is a Riesz–Fischer family and a `B`-Bessel family with
`0 < B`, then there exists `0 < A ≤ B` such that `v` is an `(A, B)`-Riesz sequence. -/
theorem isRieszSequence_of_isRieszFischerFamily_of_isBesselFamily {v : ι → H} {B : ℝ}
    (hrf : IsRieszFischerFamily 𝕜 v) (hb : IsBesselFamily 𝕜 v B) (hB : 0 < B) :
    ∃ A > 0, A ≤ B ∧ IsRieszSequence 𝕜 v A B := by
  obtain ⟨A₀, hA₀, hlow⟩ := isRieszFischerFamily_iff_finset.mp hrf
  have hupp := (isBesselFamily_iff_finset hb.nonneg).mp hb
  refine ⟨min A₀ B, lt_min hA₀ hB, min_le_right A₀ B,
    isRieszSequence_iff_finset.mpr ⟨lt_min hA₀ hB, min_le_right A₀ B, fun s β ↦ ⟨?_, hupp s β⟩⟩⟩
  exact (mul_le_mul_of_nonneg_right (min_le_left A₀ B)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans (hlow s β)

/-- Characterization of Riesz sequences in a complete Hilbert space as families that are both
Riesz–Fischer families and Bessel families. -/
theorem exists_isRieszSequence_iff_isRieszFischerFamily_and_exists_isBesselFamily {v : ι → H} :
    (∃ A B : ℝ, IsRieszSequence 𝕜 v A B) ↔
      IsRieszFischerFamily 𝕜 v ∧ ∃ B : ℝ, IsBesselFamily 𝕜 v B := by
  refine ⟨fun ⟨A, B, hr⟩ ↦ ⟨IsRieszSequence.isRieszFischerFamily hr, B, hr.isBesselFamily⟩,
    fun ⟨hrf, B, hb⟩ ↦ ?_⟩
  let B' : ℝ := max B 1
  have hB'_pos : 0 < B' := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
  obtain ⟨A, _, _, hr⟩ :=
    isRieszSequence_of_isRieszFischerFamily_of_isBesselFamily
      hrf (hb.mono (le_max_left B 1)) hB'_pos
  exact ⟨A, B', hr⟩

end NinaBariRieszFischer

end PaperLib.InnerProductSpace

namespace PaperLib.Orthonormal

section

open PaperLib.InnerProductSpace

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H]

/-- Every orthonormal family in a complete Hilbert space is a Riesz–Fischer family. -/
theorem isRieszFischerFamily {v : ι → H} (hv : Orthonormal 𝕜 v) :
    PaperLib.InnerProductSpace.IsRieszFischerFamily 𝕜 v := by
  classical
  rw [PaperLib.InnerProductSpace.isRieszFischerFamily_iff]
  intro c
  let x : H := hv.isBesselFamily.synthesisCLM c
  refine ⟨x, fun i ↦ ?_⟩
  have hsum : HasSum (fun j ↦ ⟪v i, c j • v j⟫_𝕜) ⟪v i, x⟫_𝕜 :=
    (hv.isBesselFamily.hasSum_synthesisCLM c).mapL (innerSL 𝕜 (v i))
  have hterm : (fun j ↦ ⟪v i, c j • v j⟫_𝕜) = Pi.single i (c i) := by
    ext j
    simp only [inner_smul_right, Pi.single_apply]
    by_cases hji : j = i
    · subst hji; simp [hv.1]
    · simp [hv.2 (Ne.symm hji), hji]
  rw [hterm] at hsum
  exact ((hasSum_pi_single i (c i)).unique hsum).symm

end

end PaperLib.Orthonormal
