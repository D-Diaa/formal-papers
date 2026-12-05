module

public import PaperLib.Analysis.OperatorTheory.TreeWeightedShift.Basic

import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Basic
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Map

/-!
# Adjoint-Kernel Decomposition, Generation Cardinal Recursion, and Wandering Subspaces

Coordinate and defect subspaces (`PaperLib.Digraph.coordSubspace`,
`PaperLib.Digraph.childDefectSubspace`, `PaperLib.Digraph.genDefectSubspace`), orthogonal
Hilbert-sum decompositions of $\ker S_{\boldsymbol{\lambda}}^*$, generation cardinal recursions
via `HilbertBasis` cardinalities and `Module.finrank`, and Shimorin's wandering subspace property
(`PaperLib.ContinuousLinearMap.HasWanderingSubspaceProperty`,
`PaperLib.Digraph.hasWanderingSubspaceProperty_weightedShift`).

## Main declarations

- `PaperLib.Digraph.coordSubspace`, `PaperLib.Digraph.coordSubspaceHilbertBasis`,
  `PaperLib.Digraph.lift_mk_eq_of_hilbertBasis_coordSubspace`,
  `PaperLib.Digraph.mk_eq_of_hilbertBasis_coordSubspace`, `PaperLib.Digraph.childDefectSubspace`,
  `PaperLib.Digraph.genDefectSubspace`, `PaperLib.Digraph.kerChildDefectSubspace`,
  `PaperLib.Digraph.kerGenDefectSubspace`
- `PaperLib.Digraph.hasSum_starProjection_childDefectSubspace`,
  `PaperLib.Digraph.childDefectSubspace_eq_bot_iff`,
  `PaperLib.Digraph.topologicalClosure_sup_childDefectSubspace_eq_ker_adjoint`,
  `PaperLib.Digraph.hasSum_starProjection_genDefectSubspace`,
  `PaperLib.Digraph.topologicalClosure_iSup_genDefectSubspace_eq_ker_adjoint`,
  `PaperLib.Digraph.genDefectSubspace_eq_bot_of_branchingIndex_lt`
- `PaperLib.Digraph.finrank_genDefectSubspace_zero`,
  `PaperLib.Digraph.mk_eq_one_of_hilbertBasis_genDefectSubspace_zero`,
  `PaperLib.Digraph.lift_mk_outNeighborSet_eq_one_add_of_hilbertBasis_childDefectSubspace`,
  `PaperLib.Digraph.mk_outNeighborSet_eq_one_add_of_hilbertBasis_childDefectSubspace`,
  `PaperLib.Digraph.lift_mk_treeGeneration_succ_eq_add_of_hilbertBasis_genDefectSubspace`,
  `PaperLib.Digraph.mk_treeGeneration_succ_eq_add_of_hilbertBasis_genDefectSubspace`,
  `PaperLib.Digraph.natCard_treeGeneration_succ_eq_add_finrank_genDefectSubspace`
- `PaperLib.ContinuousLinearMap.HasWanderingSubspaceProperty`,
  `PaperLib.Digraph.single_mem_iSup_map_weightedShift_pow_ker_adjoint`,
  `PaperLib.Digraph.hasWanderingSubspaceProperty_weightedShift`

## References

- Z. J. Jabłoński, I. B. Jung, and J. Stochel, *Weighted Shifts on Directed Trees*, Mem. Amer.
  Math. Soc. **216** (2012), no. 1017, doi:10.1090/s0065-9266-2011-00644-1.
- S. Shimorin, *Wold-type decompositions and wandering subspaces for operators close to isometries*,
  J. Reine Angew. Math. **531** (2001), 147–189, doi:10.1515/crll.2001.013.
- S. Chavan and S. Trivedi, *An analytic model for left-invertible weighted shifts on directed
  trees*, J. London Math. Soc. **94** (2016), 253–279, doi:10.1112/jlms/jdw029.
-/

public section
open Function Filter Cardinal
open scoped NNReal ENNReal ComplexConjugate Topology InnerProductSpace lp Cardinal
universe u v w

private lemma memℓp_two_iff_summable_sq {ι 𝕜 : Type*} [NormedAddCommGroup 𝕜] {g : ι → 𝕜} :
    Memℓp g 2 ↔ Summable fun i ↦ ‖g i‖ ^ 2 := by
  simpa using memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) (f := g)

private lemma norm_sq_lp_eq_tsum_sq {ι 𝕜 : Type*} [NormedAddCommGroup 𝕜]
    (f : lp (fun _ : ι ↦ 𝕜) 2) : ‖f‖ ^ 2 = ∑' i : ι, ‖f i‖ ^ 2 := by
  simpa using lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) f

private noncomputable def lpCongrLeft (𝕜 : Type*) [RCLike 𝕜] {ι₁ ι₂ : Type*}
    (e : ι₁ ≃ ι₂) : ℓ²(ι₁, 𝕜) ≃ₗᵢ[𝕜] ℓ²(ι₂, 𝕜) where
  toFun f := ⟨f ∘ e.symm, memℓp_two_iff_summable_sq.mpr
    (e.symm.summable_iff.mpr (memℓp_two_iff_summable_sq.mp (lp.memℓp f)))⟩
  invFun g := ⟨g ∘ e, memℓp_two_iff_summable_sq.mpr
    (e.summable_iff.mpr (memℓp_two_iff_summable_sq.mp (lp.memℓp g)))⟩
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
  left_inv f := by ext; simp
  right_inv g := by ext; simp
  norm_map' f := sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp <| by
    rw [norm_sq_lp_eq_tsum_sq, norm_sq_lp_eq_tsum_sq]; exact e.symm.tsum_eq fun i ↦ ‖f i‖ ^ 2

section HilbertBasisCardinality
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
private lemma hilbertBasis_mk_le {ι₁ ι₂ : Type v} (b₁ : HilbertBasis ι₁ 𝕜 E)
    (b₂ : HilbertBasis ι₂ 𝕜 E) : #ι₂ ≤ #ι₁ := by
  rcases finite_or_infinite ι₁ with hfin | hinf
  · let _ : Fintype ι₁ := Fintype.ofFinite ι₁
    let B₁ := b₁.toOrthonormalBasis.toBasis
    have _ : FiniteDimensional 𝕜 E := Module.Finite.of_basis B₁
    have _ : Finite ι₂ := Cardinal.lt_aleph0_iff_finite.mp
      b₂.orthonormal.linearIndependent.lt_aleph0_of_finiteDimensional
    let _ : Fintype ι₂ := Fintype.ofFinite ι₂
    have hcard : Fintype.card ι₂ = Fintype.card ι₁ := by
      rw [← Module.finrank_eq_card_basis b₂.toOrthonormalBasis.toBasis,
        Module.finrank_eq_card_basis B₁]
    simp [Cardinal.mk_fintype, hcard]
  · let S : ι₁ → Set ι₂ := fun i ↦ Function.support (b₂.repr (b₁ i))
    have hcnt : ∀ i : ι₁, #(S i) ≤ ℵ₀ := fun i ↦ by
      have hsum := memℓp_two_iff_summable_sq.mp (lp.memℓp (b₂.repr (b₁ i)))
      have hsub : S i ⊆ Function.support fun j : ι₂ ↦ ‖b₂.repr (b₁ i) j‖ ^ 2 := fun j hj h0 ↦
        hj (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
      have _ : Countable (S i) := (hsum.countable_support.mono hsub).to_subtype
      exact Cardinal.mk_le_aleph0
    have hcov : (Set.univ : Set ι₂) ⊆ ⋃ i : ι₁, S i := fun j _ ↦ by
      by_contra hnot
      simp only [Set.mem_iUnion, S, Function.mem_support, not_exists, not_not] at hnot
      have hrepr0 : b₁.repr (b₂ j) = 0 := by
        ext i; rw [b₁.repr_apply_apply, lp.coeFn_zero, Pi.zero_apply, inner_eq_zero_symm,
          ← b₂.repr_apply_apply]; exact hnot i
      exact b₂.orthonormal.ne_zero j (b₁.repr.injective (hrepr0.trans (map_zero _).symm))
    calc #ι₂ = #(Set.univ : Set ι₂) := Cardinal.mk_univ.symm
      _ ≤ #(⋃ i : ι₁, S i) := Cardinal.mk_le_mk_of_subset hcov
      _ ≤ Cardinal.sum (fun i : ι₁ ↦ #(S i)) := Cardinal.mk_iUnion_le_sum_mk
      _ ≤ Cardinal.sum (fun _ : ι₁ ↦ (ℵ₀ : Cardinal.{v})) := Cardinal.sum_le_sum _ _ hcnt
      _ = #ι₁ * ℵ₀ := by simp
      _ = #ι₁ := Cardinal.mul_aleph0_eq (Cardinal.aleph0_le_mk ι₁)

private lemma hilbertBasis_mk_eq {ι₁ ι₂ : Type v} (b₁ : HilbertBasis ι₁ 𝕜 E)
    (b₂ : HilbertBasis ι₂ 𝕜 E) : #ι₁ = #ι₂ :=
  le_antisymm (hilbertBasis_mk_le b₂ b₁) (hilbertBasis_mk_le b₁ b₂)

private lemma hilbertBasis_lift_mk_eq {ι₁ : Type v} {ι₂ : Type w} (b₁ : HilbertBasis ι₁ 𝕜 E)
    (b₂ : HilbertBasis ι₂ 𝕜 E) : Cardinal.lift.{w} #ι₁ = Cardinal.lift.{v} #ι₂ := by
  simpa using hilbertBasis_mk_eq
    (HilbertBasis.ofRepr (b₁.repr.trans (lpCongrLeft 𝕜 Equiv.ulift.{w}.symm)))
    (HilbertBasis.ofRepr (b₂.repr.trans (lpCongrLeft 𝕜 Equiv.ulift.{v}.symm)))
end HilbertBasisCardinality

private lemma hasSum_starProjection_of_pairwise_isOrtho {𝕜 ι E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    (M : ι → Submodule 𝕜 E) [∀ i, IsClosed (SetLike.coe (M i))]
    (horth : Pairwise fun i j ↦ M i ⟂ M j) (x : E) :
    HasSum (fun i ↦ (M i).starProjection x) ((⨆ i, M i).topologicalClosure.starProjection x) := by
  classical
  have hF : OrthogonalFamily 𝕜 (fun i ↦ ↥(M i)) (fun i ↦ (M i).subtypeₗᵢ) :=
    OrthogonalFamily.of_pairwise horth
  let g : ∀ i, ↥(M i) := fun i ↦ (M i).orthogonalProjectionOnto x
  have hg_mem : Memℓp g 2 := by
    refine memℓp_gen' (C := ‖x‖ ^ 2) fun s ↦ ?_
    have h1 : (∑ i ∈ s, ‖g i‖ ^ (2 : ℝ≥0∞).toReal) = ∑ i ∈ s, ‖g i‖ ^ (2 : ℕ) :=
      Finset.sum_congr rfl fun _ _ ↦ by norm_cast
    rw [h1, ← hF.norm_sum g s]; set y := ∑ i ∈ s, (M i).starProjection x; change ‖y‖ ^ 2 ≤ ‖x‖ ^ 2
    have hinner : ⟪y, x⟫_𝕜 = ⟪y, y⟫_𝕜 := by
      dsimp only [y]; rw [sum_inner, sum_inner]; refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [inner_sum, Finset.sum_eq_single i
        (fun j _ hji ↦ (horth hji.symm).inner_eq ((M i).starProjection_apply_mem x)
          ((M j).starProjection_apply_mem x)) (fun hni ↦ (hni hi).elim)]
      have hproj := Submodule.inner_starProjection_left_eq_right (M i) ((M i).starProjection x) x
      rwa [Submodule.starProjection_eq_self_iff.mpr ((M i).starProjection_apply_mem x)] at hproj
    have hre : ‖y‖ ^ 2 ≤ ‖y‖ * ‖x‖ := calc
      ‖y‖ ^ 2 = RCLike.re ⟪y, y⟫_𝕜 := (inner_self_eq_norm_sq (𝕜 := 𝕜) y).symm
      _ = RCLike.re ⟪y, x⟫_𝕜 := by rw [hinner]
      _ ≤ ‖y‖ * ‖x‖ := re_inner_le_norm y x
    rcases eq_or_lt_of_le (norm_nonneg y) with hy0 | hypos
    · rw [← hy0, zero_pow two_ne_zero]; positivity
    · exact pow_le_pow_left₀ (norm_nonneg y)
        (le_of_mul_le_mul_left (by simpa [sq] using hre) hypos) 2
  let f_lp : lp (fun i ↦ ↥(M i)) 2 := ⟨g, hg_mem⟩
  have hsum := hF.hasSum_linearIsometry f_lp
  set K := (⨆ i, M i).topologicalClosure
  have hy_mem : hF.linearIsometry f_lp ∈ K := by
    have hrange := hF.range_linearIsometry
    simp only [Submodule.subtypeₗᵢ_toLinearMap, Submodule.range_subtype] at hrange
    rw [show K = (⨆ i, M i).topologicalClosure from rfl, ← hrange]; exact ⟨f_lp, rfl⟩
  have hsub_orth : x - hF.linearIsometry f_lp ∈ Kᗮ := by
    rw [Submodule.orthogonal_closure, ← Submodule.iInf_orthogonal, Submodule.mem_iInf]
    intro j u hu; have hinner_sum := (innerSL 𝕜 u).hasSum hsum
    have hterm : (fun i ↦ ⟪u, (M i).starProjection x⟫_𝕜) =
        fun i ↦ if i = j then ⟪u, x⟫_𝕜 else 0 := by
      ext i; by_cases hij : i = j
      · subst hij; rw [ite_eq_left rfl, ← Submodule.inner_starProjection_left_eq_right,
          Submodule.starProjection_eq_self_iff.mpr hu]
      · rw [ite_eq_right hij]
        exact (horth (Ne.symm hij)).inner_eq hu ((M i).starProjection_apply_mem x)
    rw [innerSL_apply_apply] at hinner_sum
    have hinner_sum' : HasSum (fun i ↦ if i = j then ⟪u, x⟫_𝕜 else 0)
        ⟪u, hF.linearIsometry f_lp⟫_𝕜 := hterm ▸ hinner_sum
    rw [inner_sub_right, hinner_sum'.unique (hasSum_ite_eq j ⟪u, x⟫_𝕜), sub_self]
  rwa [Submodule.eq_starProjection_of_mem_orthogonal hy_mem hsub_orth]

private lemma isClosed_sup_of_isOrtho {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] {M N : Submodule 𝕜 H}
    (hM : IsClosed (M : Set H)) (hN : IsClosed (N : Set H)) (hMN : M ⟂ N) :
    IsClosed ((M ⊔ N : Submodule 𝕜 H) : Set H) := by
  have _ : CompleteSpace M := hM.completeSpace_coe
  have _ : CompleteSpace N := hN.completeSpace_coe
  have heq : ((M ⊔ N : Submodule 𝕜 H) : Set H) =
      {x : H | (M.starProjection + N.starProjection) x = x} := by
    ext x; constructor
    · intro hx; obtain ⟨m, hm, n, hn, rfl⟩ := Submodule.mem_sup.mp hx
      simp [Submodule.starProjection_eq_self_iff.mpr hm,
        Submodule.starProjection_eq_self_iff.mpr hn,
        M.starProjection_apply_eq_zero_iff.mpr (hMN.symm hn),
        N.starProjection_apply_eq_zero_iff.mpr (hMN hm)]
    · intro hx; change M.starProjection x + N.starProjection x = x at hx
      rw [← hx]; exact Submodule.add_mem_sup (M.starProjection_apply_mem x)
        (N.starProjection_apply_mem x)
  rw [heq]; exact isClosed_eq (M.starProjection + N.starProjection).continuous continuous_id

namespace PaperLib.ContinuousLinearMap
open _root_.ContinuousLinearMap
/-- `T` has the **wandering subspace property** if `⨆ n, T ^ n (ker T†)` is dense in `H`. -/
def HasWanderingSubspaceProperty {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] (T : H →L[𝕜] H) : Prop :=
  (⨆ n : ℕ, Submodule.map ((T ^ n).toLinearMap)
    (LinearMap.ker T.adjoint.toLinearMap)).topologicalClosure = ⊤

lemma hasWanderingSubspaceProperty_def {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] (T : H →L[𝕜] H) :
    HasWanderingSubspaceProperty T = ((⨆ n : ℕ, Submodule.map ((T ^ n).toLinearMap)
      (LinearMap.ker T.adjoint.toLinearMap)).topologicalClosure = ⊤) := by rfl

@[grind =] theorem hasWanderingSubspaceProperty_iff {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] {T : H →L[𝕜] H} :
    HasWanderingSubspaceProperty T ↔ (⨆ n : ℕ, Submodule.map ((T ^ n).toLinearMap)
      (LinearMap.ker T.adjoint.toLinearMap)).topologicalClosure = ⊤ := by exact .rfl
end PaperLib.ContinuousLinearMap

private lemma ker_le_biSup_map_pow_ker {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (S : E →L[ℂ] E) (m : ℕ) :
    LinearMap.ker S.adjoint.toLinearMap ≤
      ⨆ k ≤ m, Submodule.map ((S ^ k).toLinearMap) (LinearMap.ker S.adjoint.toLinearMap) :=
  fun g hg ↦ Submodule.mem_iSup_of_mem 0
    (Submodule.mem_iSup_of_mem (Nat.zero_le m) ⟨g, hg, by rw [pow_zero]; rfl⟩)

private lemma mem_biSup_map_pow_ker_succ {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (S : E →L[ℂ] E) (m : ℕ) :
    Submodule.map S.toLinearMap
      (⨆ k ≤ m, Submodule.map ((S ^ k).toLinearMap) (LinearMap.ker S.adjoint.toLinearMap)) ≤
    ⨆ k ≤ m + 1, Submodule.map ((S ^ k).toLinearMap) (LinearMap.ker S.adjoint.toLinearMap) := by
  rw [Submodule.map_le_iff_le_comap]; refine iSup₂_le fun k hkm ↦ ?_
  rintro _ ⟨u, hu, rfl⟩
  have hpow : S ((S ^ k) u) = (S ^ (k + 1)) u := by
    rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
  exact Submodule.mem_comap.mpr (Submodule.mem_iSup_of_mem (k + 1)
    (Submodule.mem_iSup_of_mem (Nat.succ_le_succ hkm) ⟨u, hu, hpow.symm⟩))

namespace PaperLib.Digraph
open _root_.Digraph
section CoordSubspace
variable {V : Type u}
/-- The closed coordinate subspace `{f ∈ ℓ²(V, ℂ) | ∀ u ∉ A, f u = 0}` supported on `A ⊆ V`. -/
def coordSubspace (A : Set V) : Submodule ℂ (lp (fun _ : V ↦ ℂ) 2) where
  carrier := {f | ∀ u ∉ A, f u = 0}
  zero_mem' _ _ := rfl
  add_mem' hf hg u hu := by simp [hf u hu, hg u hu]
  smul_mem' _ _ hf u hu := by simp [hf u hu]

lemma coordSubspace_def (A : Set V) :
    (coordSubspace A : Set (lp (fun _ : V ↦ ℂ) 2)) = {f | ∀ u ∉ A, f u = 0} := by rfl

@[grind =] theorem mem_coordSubspace_iff {A : Set V} {f : lp (fun _ : V ↦ ℂ) 2} :
    f ∈ coordSubspace A ↔ ∀ u ∉ A, f u = 0 := by exact .rfl

private lemma continuous_lp_eval (u : V) : Continuous fun f : lp (fun _ : V ↦ ℂ) 2 ↦ f u :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun f₁ f₂ ↦ by
    simpa [one_mul, dist_eq_norm] using
      lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) (f₁ - f₂) u).continuous

/-- Coordinate subspaces of `lp (fun _ : V ↦ ℂ) 2` are norm-closed. -/
instance instIsClosedCoordSubspace (A : Set V) :
    IsClosed (coordSubspace A : Set (lp (fun _ : V ↦ ℂ) 2)) := by
  have heq : (coordSubspace A : Set (lp (fun _ : V ↦ ℂ) 2)) =
      ⋂ u : {u : V // u ∉ A}, {f | f u.1 = 0} := by ext f; simp [mem_coordSubspace_iff]
  rw [heq]; exact isClosed_iInter fun u ↦ isClosed_eq (continuous_lp_eval u.1) continuous_const

/-- `coordSubspace` is monotone with respect to subset inclusion. -/
theorem coordSubspace_mono {A B : Set V} (hAB : A ⊆ B) : coordSubspace A ≤ coordSubspace B :=
  fun _ hf u huB ↦ hf u fun huA ↦ huB (hAB huA)

/-- Disjoint subsets of `V` induce orthogonal coordinate subspaces of `lp (fun _ : V ↦ ℂ) 2`. -/
theorem coordSubspace_orthogonal_of_disjoint {A B : Set V} (hAB : Disjoint A B) :
    coordSubspace A ⟂ coordSubspace B := by
  rw [Submodule.isOrtho_iff_inner_eq]; intro f hf g hg; rw [lp.inner_eq_tsum]
  refine (tsum_congr fun u ↦ ?_).trans tsum_zero; by_cases huA : u ∈ A
  · rw [hg u (Set.disjoint_left.mp hAB huA), inner_zero_right]
  · rw [hf u huA, inner_zero_left]

private noncomputable def coordIndicatorLp (A : Set V) (f : lp (fun _ : V ↦ ℂ) 2) :
    lp (fun _ : V ↦ ℂ) 2 := by
  classical
  refine ⟨A.indicator f, memℓp_two_iff_summable_sq.mpr <|
    (memℓp_two_iff_summable_sq.mp (lp.memℓp f)).of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun u ↦ ?_⟩
  by_cases hu : u ∈ A <;> simp [hu]

private lemma starProjection_coordSubspace_apply (A : Set V) (f : lp (fun _ : V ↦ ℂ) 2) (u : V) :
    ((coordSubspace A).starProjection f) u = A.indicator f u := by
  have hmem : coordIndicatorLp A f ∈ coordSubspace A := fun z hz ↦ Set.indicator_of_notMem hz f
  have hsub : f - coordIndicatorLp A f ∈ (coordSubspace A)ᗮ :=
    (coordSubspace_orthogonal_of_disjoint disjoint_compl_right).symm fun z hz ↦ by
      have hzA : z ∈ A := not_not.mp hz; change f z - A.indicator f z = 0; simp [hzA]
  exact congrArg (fun g : lp (fun _ : V ↦ ℂ) 2 ↦ g u)
    (Submodule.eq_starProjection_of_mem_orthogonal hmem hsub)

private lemma single_eq_of_decidableEq (inst₁ inst₂ : DecidableEq V) (v : V) (c : ℂ) :
    @lp.single V (fun _ ↦ ℂ) _ inst₁ 2 v c = @lp.single V (fun _ ↦ ℂ) _ inst₂ 2 v c := by
  apply lp.ext; funext u
  rw [@lp.single_apply V (fun _ ↦ ℂ) _ inst₁, @lp.single_apply V (fun _ ↦ ℂ) _ inst₂]
  simp only [Pi.single_apply]; split_ifs <;> rfl

/-- Canonical orthonormal `HilbertBasis` `(e_a)_{a ∈ A}` of `coordSubspace A`. -/
noncomputable def coordSubspaceHilbertBasis (A : Set V) : HilbertBasis A ℂ ↥(coordSubspace A) :=
  let _ : DecidableEq V := Classical.decEq V
  HilbertBasis.mkOfOrthogonalEqBot
    (v := fun a : A ↦ ⟨lp.single 2 a.1 1, fun u hu ↦ by
      simp [lp.single_apply, Pi.single_eq_of_ne (fun h : u = a.1 ↦ hu (h ▸ a.2))]⟩)
    (by
      rw [orthonormal_iff_ite]; intro a b
      change ⟪lp.single (E := fun _ : V ↦ ℂ) 2 a.1 1, lp.single 2 b.1 1⟫_ℂ = _
      rw [lp.inner_single_left, lp.single_apply]; by_cases hab : a = b
      · subst hab; simp
      · simp [hab, Pi.single_eq_of_ne (fun h : a.1 = b.1 ↦ hab (Subtype.ext h))])
    (by
      rw [Submodule.eq_bot_iff]; intro x hx; ext u; by_cases hu : u ∈ A
      · have h0 := hx ⟨lp.single 2 u 1, fun z hz ↦ by
            simp [lp.single_apply, Pi.single_eq_of_ne (fun h : z = u ↦ hz (h ▸ hu))]⟩
          (Submodule.subset_span ⟨⟨u, hu⟩, rfl⟩)
        change ⟪lp.single (E := fun _ : V ↦ ℂ) 2 u 1, (x : lp (fun _ : V ↦ ℂ) 2)⟫_ℂ = 0 at h0
        simpa [lp.inner_single_left] using h0
      · exact x.2 u hu)

@[simp] theorem coordSubspaceHilbertBasis_apply [DecidableEq V] (A : Set V) (a : A) :
    (coordSubspaceHilbertBasis A a : lp (fun _ : V ↦ ℂ) 2) = lp.single 2 a.1 1 := by
  rw [coordSubspaceHilbertBasis, HilbertBasis.coe_mkOfOrthogonalEqBot]
  exact single_eq_of_decidableEq (Classical.decEq V) ‹DecidableEq V› a.1 1

/-- Any `HilbertBasis` of `coordSubspace A` has the same lifted cardinality as `A`. -/
theorem lift_mk_eq_of_hilbertBasis_coordSubspace {ι : Type v} (A : Set V)
    (b : HilbertBasis ι ℂ ↥(coordSubspace A)) :
    Cardinal.lift.{u} #ι = Cardinal.lift.{v} #A :=
  hilbertBasis_lift_mk_eq b (coordSubspaceHilbertBasis A)

/-- Every `HilbertBasis ι ℂ ↥(coordSubspace A)` with `ι : Type u` has cardinality `#A`. -/
theorem mk_eq_of_hilbertBasis_coordSubspace {ι : Type u} (A : Set V)
    (b : HilbertBasis ι ℂ ↥(coordSubspace A)) : #ι = #A :=
  hilbertBasis_mk_eq b (coordSubspaceHilbertBasis A)
end CoordSubspace

section DefectSubspaces
variable {V : Type u}
section DefectExplicit
variable (D : Digraph V) {r : V} (hD : IsRootedDirectedTree D r)
  (w : V → ℂ) (hw : IsBoundedShiftWeight D w)
/-- The local child defect subspace `D_v = ℓ²(Chi(v)) ∩ (ℂ · S e_v)ᗮ` at vertex `v`. -/
noncomputable def childDefectSubspace (v : V) : Submodule ℂ (lp (fun _ : V ↦ ℂ) 2) := by
  classical
  exact coordSubspace (D.outNeighborSet v) ⊓
    (Submodule.span ℂ {weightedShift D hD w hw (lp.single 2 v 1)})ᗮ

lemma childDefectSubspace_def [DecidableEq V] (v : V) :
    childDefectSubspace D hD w hw v = coordSubspace (D.outNeighborSet v) ⊓
      (Submodule.span ℂ {weightedShift D hD w hw (lp.single 2 v 1)})ᗮ := by
  rw [childDefectSubspace, single_eq_of_decidableEq (Classical.decEq V) ‹DecidableEq V› v 1]

/-- Every local child defect subspace is norm-closed. -/
instance instIsClosedChildDefectSubspace (v : V) :
    IsClosed (childDefectSubspace D hD w hw v : Set (lp (fun _ : V ↦ ℂ) 2)) := by
  classical
  rw [childDefectSubspace_def]
  exact (instIsClosedCoordSubspace _).inter (Submodule.isClosed_orthogonal _)

/-- `childDefectSubspace` is supported on `D.outNeighborSet v`. -/
theorem childDefectSubspace_le_coordSubspace (v : V) :
    childDefectSubspace D hD w hw v ≤ coordSubspace (D.outNeighborSet v) := by
  classical
  rw [childDefectSubspace_def]; exact inf_le_left

/-- Generation defect subspaces: `W_0 = ℂ · e_r` and
`W_{n + 1} = \overline{\mathrm{span}} ⋃_{v ∈ V_≺ ∩ G_n} D_v`. -/
noncomputable def genDefectSubspace : ℕ → Submodule ℂ (lp (fun _ : V ↦ ℂ) 2)
  | 0 => by classical exact Submodule.span ℂ {lp.single 2 r 1}
  | n + 1 => (⨆ v ∈ branchingVertices D ∩ treeGeneration D r n,
      childDefectSubspace D hD w hw v).topologicalClosure

lemma genDefectSubspace_def [DecidableEq V] (n : ℕ) : genDefectSubspace D hD w hw n =
    match n with
    | 0 => Submodule.span ℂ {lp.single 2 r 1}
    | m + 1 => (⨆ v ∈ branchingVertices D ∩ treeGeneration D r m,
        childDefectSubspace D hD w hw v).topologicalClosure := by
  cases n with
  | zero =>
    change Submodule.span ℂ {@lp.single V (fun _ ↦ ℂ) _ (Classical.decEq V) 2 r 1} = _
    rw [single_eq_of_decidableEq (Classical.decEq V) ‹DecidableEq V› r 1]
  | succ _ => rfl

@[simp] theorem genDefectSubspace_zero [DecidableEq V] :
    genDefectSubspace D hD w hw 0 = Submodule.span ℂ {lp.single 2 r 1} :=
  genDefectSubspace_def D hD w hw 0

@[simp, grind =] theorem genDefectSubspace_succ (n : ℕ) :
    genDefectSubspace D hD w hw (n + 1) = (⨆ v ∈ branchingVertices D ∩ treeGeneration D r n,
      childDefectSubspace D hD w hw v).topologicalClosure := by rfl

/-- Every generation defect subspace `genDefectSubspace D hD w hw n` is norm-closed. -/
instance instIsClosedGenDefectSubspace (n : ℕ) :
    IsClosed (genDefectSubspace D hD w hw n : Set (lp (fun _ : V ↦ ℂ) 2)) := by
  cases n with
  | zero =>
    classical
    rw [genDefectSubspace_zero]
    exact (Submodule.span ℂ {lp.single (E := fun _ : V ↦ ℂ) 2 r 1}).isClosed_of_finiteDimensional
  | succ _ => rw [genDefectSubspace_succ]; exact Submodule.isClosed_topologicalClosure _

/-- Uniform generation localization: for every `n : ℕ`, `genDefectSubspace D hD w hw n` is
supported on `treeGeneration D r n`. -/
theorem genDefectSubspace_le_coordSubspace_treeGeneration (n : ℕ) :
    genDefectSubspace D hD w hw n ≤ coordSubspace (treeGeneration D r n) := by
  cases n with
  | zero =>
    classical
    rw [genDefectSubspace_zero, hD.treeGeneration_zero, Submodule.span_singleton_le_iff_mem,
      mem_coordSubspace_iff]
    intro u hu; simp [lp.single_apply, Pi.single_eq_of_ne (Set.mem_singleton_iff.not.mp hu)]
  | succ _ =>
    rw [genDefectSubspace_succ]; refine Submodule.topologicalClosure_minimal _
      (iSup₂_le fun v hv ↦ (childDefectSubspace_le_coordSubspace D hD w hw v).trans
        (coordSubspace_mono fun u huv ↦ ?_)) (instIsClosedCoordSubspace _)
    rw [mem_treeGeneration_iff, hD.treeDepth_of_adj huv, mem_treeGeneration_iff.mp hv.2]
end DefectExplicit
@[grind =] theorem mem_childDefectSubspace_iff [DecidableEq V] {D : Digraph V} {r : V}
    {hD : IsRootedDirectedTree D r} {w : V → ℂ} {hw : IsBoundedShiftWeight D w} {v : V}
    {f : lp (fun _ : V ↦ ℂ) 2} : f ∈ childDefectSubspace D hD w hw v ↔
      f ∈ coordSubspace (D.outNeighborSet v) ∧
        ⟪weightedShift D hD w hw (lp.single 2 v 1), f⟫_ℂ = 0 := by
  rw [childDefectSubspace_def, Submodule.mem_inf,
    Submodule.mem_orthogonal_singleton_iff_inner_right]

/-- Decidability-free membership criterion for `childDefectSubspace` via `(S_w† f) v = 0`. -/
theorem mem_childDefectSubspace_iff_adjoint {D : Digraph V} {r : V}
    {hD : IsRootedDirectedTree D r} {w : V → ℂ} {hw : IsBoundedShiftWeight D w} {v : V}
    {f : lp (fun _ : V ↦ ℂ) 2} : f ∈ childDefectSubspace D hD w hw v ↔
      f ∈ coordSubspace (D.outNeighborSet v) ∧
        ((weightedShift D hD w hw).adjoint f) v = 0 := by
  classical
  rw [mem_childDefectSubspace_iff, ← _root_.ContinuousLinearMap.adjoint_inner_right,
    lp.inner_single_left]
  simp

/-- Every local child defect subspace lies in `ker S_w†`. -/
theorem childDefectSubspace_le_ker_adjoint (D : Digraph V) {r : V}
    (hD : IsRootedDirectedTree D r) (w : V → ℂ) (hw : IsBoundedShiftWeight D w) (v : V) :
    childDefectSubspace D hD w hw v ≤
      LinearMap.ker (weightedShift D hD w hw).adjoint.toLinearMap := by
  intro f hf; obtain ⟨hsupp, hv0⟩ := mem_childDefectSubspace_iff_adjoint.mp hf
  rw [LinearMap.mem_ker, _root_.ContinuousLinearMap.coe_coe]; ext z
  simp only [lp.coeFn_zero, Pi.zero_apply]; by_cases hzv : z = v
  · exact hzv ▸ hv0
  · rw [adjoint_weightedShift_apply]; refine (tsum_congr fun ⟨u, hzu⟩ ↦ ?_).trans tsum_zero
    have hnot : u ∉ D.outNeighborSet v := fun hvu ↦
      hzv ((hD.treeParent_eq_of_adj hzu).symm.trans (hD.treeParent_eq_of_adj hvu))
    rw [hsupp u hnot, mul_zero]

/-- Every generation defect subspace lies in `ker S_w†`. -/
theorem genDefectSubspace_le_ker_adjoint (D : Digraph V) {r : V}
    (hD : IsRootedDirectedTree D r) (w : V → ℂ) (hw : IsBoundedShiftWeight D w) (n : ℕ) :
    genDefectSubspace D hD w hw n ≤
      LinearMap.ker (weightedShift D hD w hw).adjoint.toLinearMap := by
  cases n with
  | zero =>
    classical
    rw [genDefectSubspace_zero, Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker,
      _root_.ContinuousLinearMap.coe_coe]; exact adjoint_weightedShift_single_root D hD w hw
  | succ _ =>
    rw [genDefectSubspace_succ]; exact Submodule.topologicalClosure_minimal _
      (iSup₂_le fun v _ ↦ childDefectSubspace_le_ker_adjoint D hD w hw v)
      (_root_.ContinuousLinearMap.isClosed_ker _)
end DefectSubspaces

section AdjointKernelDecomposition
variable {V : Type u} (D : Digraph V) {r : V} (hD : IsRootedDirectedTree D r)
  (w : V → ℂ) (hw : IsBoundedShiftWeight D w)
/-- The root line `W_0 = ℂ · e_r` is orthogonal to every local child defect subspace `D_v`. -/
theorem isOrtho_genDefectSubspace_zero_childDefectSubspace (v : V) :
    genDefectSubspace D hD w hw 0 ⟂ childDefectSubspace D hD w hw v := by
  have hdisj : Disjoint (treeGeneration D r 0) (D.outNeighborSet v) := by
    rw [hD.treeGeneration_zero, Set.disjoint_singleton_left]; exact fun h ↦ hD.ne_root_of_adj h rfl
  exact (coordSubspace_orthogonal_of_disjoint hdisj).mono
    (genDefectSubspace_le_coordSubspace_treeGeneration D hD w hw 0)
    (childDefectSubspace_le_coordSubspace D hD w hw v)

/-- Local child defect subspaces at distinct vertices are mutually orthogonal. -/
theorem pairwise_orthogonal_childDefectSubspace : Pairwise fun u v : V ↦
    childDefectSubspace D hD w hw u ⟂ childDefectSubspace D hD w hw v := fun u v huv ↦ by
  have hdisj : Disjoint (D.outNeighborSet u) (D.outNeighborSet v) := by
    simpa [iteratedChildren_one] using hD.disjoint_iteratedChildren_of_ne huv 1
  exact (coordSubspace_orthogonal_of_disjoint hdisj).mono
    (childDefectSubspace_le_coordSubspace D hD w hw u)
    (childDefectSubspace_le_coordSubspace D hD w hw v)

/-- Generation defect subspaces at distinct generations are mutually orthogonal. -/
theorem pairwise_orthogonal_genDefectSubspace : Pairwise fun m n : ℕ ↦
    genDefectSubspace D hD w hw m ⟂ genDefectSubspace D hD w hw n := fun m n hmn ↦
  (coordSubspace_orthogonal_of_disjoint (pairwise_disjoint_treeGeneration D r hmn)).mono
    (genDefectSubspace_le_coordSubspace_treeGeneration D hD w hw m)
    (genDefectSubspace_le_coordSubspace_treeGeneration D hD w hw n)

private lemma starProjection_childDefect_eq_coord_of_mem_ker {f : lp (fun _ : V ↦ ℂ) 2}
    (hf : f ∈ LinearMap.ker (weightedShift D hD w hw).adjoint.toLinearMap) (v : V) :
    (childDefectSubspace D hD w hw v).starProjection f =
      (coordSubspace (D.outNeighborSet v)).starProjection f := by
  classical
  set S := weightedShift D hD w hw
  have hSev_mem : S (lp.single 2 v 1) ∈ coordSubspace (D.outNeighborSet v) := fun u hu ↦ by
    have hadj : ¬ D.Adj v u := hu; rw [weightedShift_single_apply D hD w hw v u, ite_eq_right hadj]
  have hfv_mem : (coordSubspace (D.outNeighborSet v)).starProjection f ∈
      childDefectSubspace D hD w hw v := by
    rw [mem_childDefectSubspace_iff]
    refine ⟨(coordSubspace (D.outNeighborSet v)).starProjection_apply_mem f, ?_⟩
    rw [← Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.mpr hSev_mem,
        ← _root_.ContinuousLinearMap.adjoint_inner_right]
    have hker : S.adjoint f = 0 := hf; rw [hker, inner_zero_right]
  have hcomp := DFunLike.congr_fun (Submodule.starProjection_comp_starProjection_of_le
    (childDefectSubspace_le_coordSubspace D hD w hw v)) f
  exact hcomp.symm.trans (Submodule.starProjection_eq_self_iff.mpr hfv_mem)

/-- **Adjoint-kernel decomposition**: `ker S_w†` is the closed span of `W_0` and `(D_v)_{v : V}`. -/
theorem topologicalClosure_sup_childDefectSubspace_eq_ker_adjoint :
    (genDefectSubspace D hD w hw 0 ⊔
      ⨆ v : V, childDefectSubspace D hD w hw v).topologicalClosure =
      LinearMap.ker (weightedShift D hD w hw).adjoint.toLinearMap := by
  set K := LinearMap.ker (weightedShift D hD w hw).adjoint.toLinearMap
  set M := (genDefectSubspace D hD w hw 0 ⊔
    ⨆ v : V, childDefectSubspace D hD w hw v).topologicalClosure
  have hMK : M ≤ K := Submodule.topologicalClosure_minimal _
    (sup_le (genDefectSubspace_le_ker_adjoint D hD w hw 0)
      (iSup_le (childDefectSubspace_le_ker_adjoint D hD w hw)))
        (_root_.ContinuousLinearMap.isClosed_ker _)
  refine le_antisymm hMK fun f hf ↦ ?_
  suffices hzero : Mᗮ.starProjection f = 0 by
    rw [← M.starProjection_add_starProjection_orthogonal f, hzero, add_zero]
    exact M.starProjection_apply_mem f
  set g := Mᗮ.starProjection f
  have hg_ker : g ∈ K := K.sub_mem hf (hMK (M.starProjection_apply_mem f)) |> fun h ↦ by
    simpa [g, Submodule.starProjection_orthogonal_val] using h
  have hg_orth : g ∈ (genDefectSubspace D hD w hw 0 ⊔
      ⨆ v : V, childDefectSubspace D hD w hw v)ᗮ := by
    rw [← Submodule.orthogonal_closure]; exact Mᗮ.starProjection_apply_mem f
  rw [← Submodule.inf_orthogonal, Submodule.mem_inf] at hg_orth; rcases hg_orth with ⟨hg0, hgv⟩
  rw [← Submodule.iInf_orthogonal, Submodule.mem_iInf] at hgv
  ext u; simp only [lp.coeFn_zero, Pi.zero_apply]; by_cases hur : u = r
  · classical
    subst hur; rw [genDefectSubspace_zero, Submodule.mem_orthogonal_singleton_iff_inner_right,
      lp.inner_single_left] at hg0; simpa using hg0
  · set v := treeParent D hD u
    have hproj0 := (childDefectSubspace D hD w hw v).starProjection_apply_eq_zero_iff.mpr (hgv v)
    rw [starProjection_childDefect_eq_coord_of_mem_ker D hD w hw hg_ker v] at hproj0
    have hu0 := congrArg (fun x : lp (fun _ : V ↦ ℂ) 2 ↦ x u) hproj0
    rwa [starProjection_coordSubspace_apply, Set.indicator_of_mem (hD.adj_treeParent_of_ne hur)]
      at hu0

/-- **Adjoint-kernel unconditional expansion**: for `f ∈ ker S_w†`,
`∑' v, P_{D_v} f = f - P_{W_0} f`. -/
theorem hasSum_starProjection_childDefectSubspace {f : lp (fun _ : V ↦ ℂ) 2}
    (hf : f ∈ LinearMap.ker (weightedShift D hD w hw).adjoint.toLinearMap) :
    HasSum (fun v : V ↦ (childDefectSubspace D hD w hw v).starProjection f)
      (f - (genDefectSubspace D hD w hw 0).starProjection f) := by
  let M₀ := genDefectSubspace D hD w hw 0
  let M₁ := (⨆ v : V, childDefectSubspace D hD w hw v).topologicalClosure
  have hM₀ : IsClosed (SetLike.coe M₀) := instIsClosedGenDefectSubspace D hD w hw 0
  have hM₁ : IsClosed (SetLike.coe M₁) := Submodule.isClosed_topologicalClosure _
  have horth : M₀ ⟂ M₁ := by
    rw [Submodule.isOrtho_iff_le, Submodule.orthogonal_closure, ← Submodule.iInf_orthogonal,
      le_iInf_iff]
    exact fun v ↦ isOrtho_genDefectSubspace_zero_childDefectSubspace D hD w hw v
  have hsum := hasSum_starProjection_of_pairwise_isOrtho
    (fun v : V ↦ childDefectSubspace D hD w hw v)
    (pairwise_orthogonal_childDefectSubspace D hD w hw) f
  have hsup_eq : M₀ ⊔ M₁ = LinearMap.ker (weightedShift D hD w hw).adjoint.toLinearMap := by
    rw [← topologicalClosure_sup_childDefectSubspace_eq_ker_adjoint D hD w hw]
    refine le_antisymm (sup_le (le_sup_left.trans (Submodule.le_topologicalClosure _))
      (Submodule.topologicalClosure_mono le_sup_right)) (Submodule.topologicalClosure_minimal _
      (sup_le le_sup_left (le_sup_of_le_right (Submodule.le_topologicalClosure _)))
      (isClosed_sup_of_isOrtho hM₀ hM₁ horth))
  obtain ⟨y₀, hy₀, y₁, hy₁, hy_eq⟩ := Submodule.mem_sup.mp (hsup_eq.symm ▸ hf)
  have hP0 : M₀.starProjection f = y₀ := by
    rw [← hy_eq, map_add, Submodule.starProjection_eq_self_iff.mpr hy₀,
      M₀.starProjection_apply_eq_zero_iff.mpr (horth.symm hy₁), add_zero]
  have hP1 : M₁.starProjection f = y₁ := by
    rw [← hy_eq, map_add, Submodule.starProjection_eq_self_iff.mpr hy₁,
      M₁.starProjection_apply_eq_zero_iff.mpr (horth hy₀), zero_add]
  rwa [show M₁.starProjection f = f - M₀.starProjection f by
    rw [hP0, hP1, ← hy_eq, add_sub_cancel_left]] at hsum

section NonzeroWeights
/-- Under nonzero shift weights, `D_v` is nontrivial whenever `v ∈ branchingVertices D`. -/
theorem nontrivial_childDefectSubspace_of_mem_branchingVertices
    (hnz : HasNonzeroShiftWeights D r w) {v : V} (hv : v ∈ branchingVertices D) :
    Nontrivial ↥(childDefectSubspace D hD w hw v) := by
  classical
  obtain ⟨u₁, hu₁, u₂, hu₂, hu12⟩ := mem_branchingVertices_iff.mp hv
  let g : lp (fun _ : V ↦ ℂ) 2 := star (w u₂) • lp.single 2 u₁ 1 - star (w u₁) • lp.single 2 u₂ 1
  have hg_mem : g ∈ childDefectSubspace D hD w hw v := by
    rw [mem_childDefectSubspace_iff_adjoint]; refine ⟨fun z hz ↦ ?_, ?_⟩
    · simp only [g, lp.coeFn_sub, lp.coeFn_smul, lp.single_apply, Pi.sub_apply, Pi.smul_apply,
        Pi.single_eq_of_ne (fun h : z = u₁ ↦ hz (h ▸ hu₁)),
        Pi.single_eq_of_ne (fun h : z = u₂ ↦ hz (h ▸ hu₂)), smul_zero, sub_self]
    · have h1 := adjoint_weightedShift_single_of_ne D hD (hD.ne_root_of_adj hu₁) w hw
      have h2 := adjoint_weightedShift_single_of_ne D hD (hD.ne_root_of_adj hu₂) w hw
      rw [hD.treeParent_eq_of_adj hu₁] at h1; rw [hD.treeParent_eq_of_adj hu₂] at h2
      have hadj : (weightedShift D hD w hw).adjoint g = 0 := by
        dsimp only [g]; rw [map_sub, map_smul, map_smul, h1, h2, smul_smul, smul_smul,
          mul_comm (star (w u₂)), sub_self]
      simp [hadj]
  have hg_ne : g ≠ 0 := fun h0 ↦ by
    have val1 := congrArg (fun x : lp (fun _ : V ↦ ℂ) 2 ↦ x u₁) h0
    simp only [g, lp.coeFn_sub, lp.coeFn_smul, lp.single_apply, Pi.sub_apply, Pi.smul_apply,
      Pi.single_eq_same, Pi.single_eq_of_ne hu12, smul_eq_mul, mul_one, mul_zero, sub_zero,
      lp.coeFn_zero, Pi.zero_apply, star_eq_zero] at val1
    exact (hasNonzeroShiftWeights_iff.mp hnz).2 u₂ (hD.ne_root_of_adj hu₂) val1
  exact ⟨⟨g, hg_mem⟩, 0, Subtype.coe_ne_coe.mp hg_ne⟩

/-- Under nonzero shift weights, `D_v = ⊥` if and only if `v ∉ branchingVertices D`. -/
theorem childDefectSubspace_eq_bot_iff (hnz : HasNonzeroShiftWeights D r w) {v : V} :
    childDefectSubspace D hD w hw v = ⊥ ↔ v ∉ branchingVertices D := by
  refine ⟨fun hbot hv ↦ ?_, fun hnot ↦ ?_⟩
  · have hnt := nontrivial_childDefectSubspace_of_mem_branchingVertices D hD w hw hnz hv
    rw [hbot] at hnt; exact @not_subsingleton _ hnt inferInstance
  · have hsub : (D.outNeighborSet v).Subsingleton :=
      Set.not_nontrivial_iff.mp (mem_branchingVertices_iff.not.mp hnot)
    rw [Submodule.eq_bot_iff]; intro f hf
    obtain ⟨hsupp, hv0⟩ := mem_childDefectSubspace_iff_adjoint.mp hf
    ext z; simp only [lp.coeFn_zero, Pi.zero_apply]; by_cases hz : z ∈ D.outNeighborSet v
    · rw [adjoint_weightedShift_apply, tsum_eq_single ⟨z, hz⟩] at hv0
      · exact (mul_eq_zero.mp hv0).resolve_left
          (star_ne_zero.mpr ((hasNonzeroShiftWeights_iff.mp hnz).2 z (hD.ne_root_of_adj hz)))
      · rintro ⟨u, hu⟩ hne; exact (hne (Subtype.ext (hsub hu hz))).elim
    · exact hsupp z hz

theorem childDefectSubspace_eq_bot_of_notMem_branchingVertices
    (hnz : HasNonzeroShiftWeights D r w) {v : V} (hv : v ∉ branchingVertices D) :
    childDefectSubspace D hD w hw v = ⊥ := (childDefectSubspace_eq_bot_iff D hD w hw hnz).mpr hv

/-- Under nonzero shift weights, `∑' v : branchingVertices D, P_{D_v} f = f - P_{W_0} f` on
`ker S_w†`. -/
theorem hasSum_starProjection_branching_childDefectSubspace (hnz : HasNonzeroShiftWeights D r w)
    {f : lp (fun _ : V ↦ ℂ) 2}
    (hf : f ∈ LinearMap.ker (weightedShift D hD w hw).adjoint.toLinearMap) :
    HasSum (fun v : branchingVertices D ↦ (childDefectSubspace D hD w hw v.1).starProjection f)
      (f - (genDefectSubspace D hD w hw 0).starProjection f) := by
  refine (Subtype.val_injective.hasSum_iff ?_).mpr
    (hasSum_starProjection_childDefectSubspace D hD w hw hf)
  intro v hv; have hv' : v ∉ branchingVertices D := fun hmem ↦ hv ⟨⟨v, hmem⟩, rfl⟩
  rw [Submodule.starProjection_apply_eq_zero_iff,
    childDefectSubspace_eq_bot_of_notMem_branchingVertices D hD w hw hnz hv',
    Submodule.bot_orthogonal_eq_top]; trivial

/-- Under nonzero shift weights, `(W_n)_{n ∈ ℕ}` spans a dense subspace of `ker S_w†`. -/
theorem topologicalClosure_iSup_genDefectSubspace_eq_ker_adjoint
    (hnz : HasNonzeroShiftWeights D r w) :
    (⨆ n : ℕ, genDefectSubspace D hD w hw n).topologicalClosure =
      LinearMap.ker (weightedShift D hD w hw).adjoint.toLinearMap := by
  refine le_antisymm
    (Submodule.topologicalClosure_minimal _ (iSup_le (genDefectSubspace_le_ker_adjoint D hD w hw))
      (_root_.ContinuousLinearMap.isClosed_ker _)) ?_
  rw [← topologicalClosure_sup_childDefectSubspace_eq_ker_adjoint D hD w hw]
  refine Submodule.topologicalClosure_mono (sup_le (le_iSup (genDefectSubspace D hD w hw) 0)
    (iSup_le fun v ↦ ?_))
  by_cases hv : v ∈ branchingVertices D
  · have hmem : v ∈ branchingVertices D ∩ treeGeneration D r (treeDepth D r v) :=
      ⟨hv, mem_treeGeneration_iff.mpr rfl⟩
    exact ((le_biSup (childDefectSubspace D hD w hw) hmem).trans
      (Submodule.le_topologicalClosure _)).trans
      (le_iSup (genDefectSubspace D hD w hw) (treeDepth D r v + 1))
  · rw [childDefectSubspace_eq_bot_of_notMem_branchingVertices D hD w hw hnz hv]; exact bot_le

/-- Under nonzero shift weights, every `f ∈ ker S_w†` expands unconditionally as
`∑' n, P_{W_n} f`. -/
theorem hasSum_starProjection_genDefectSubspace (hnz : HasNonzeroShiftWeights D r w)
    {f : lp (fun _ : V ↦ ℂ) 2}
    (hf : f ∈ LinearMap.ker (weightedShift D hD w hw).adjoint.toLinearMap) :
    HasSum (fun n : ℕ ↦ (genDefectSubspace D hD w hw n).starProjection f) f := by
  have hsum := hasSum_starProjection_of_pairwise_isOrtho (genDefectSubspace D hD w hw)
    (pairwise_orthogonal_genDefectSubspace D hD w hw) f
  have hf' : f ∈ (⨆ n : ℕ, genDefectSubspace D hD w hw n).topologicalClosure := by
    rwa [topologicalClosure_iSup_genDefectSubspace_eq_ker_adjoint D hD w hw hnz]
  rwa [Submodule.starProjection_eq_self_iff.mpr hf'] at hsum
end NonzeroWeights

section KernelSubspaces
/-- Local child defect subspace viewed inside `↥(ker S_w†)`. -/
noncomputable def kerChildDefectSubspace (v : V) :
    Submodule ℂ ↥(LinearMap.ker (weightedShift D hD w hw).adjoint.toLinearMap) :=
  (childDefectSubspace D hD w hw v).comap
    (LinearMap.ker (weightedShift D hD w hw).adjoint.toLinearMap).subtype

lemma kerChildDefectSubspace_def (v : V) : kerChildDefectSubspace D hD w hw v =
    (childDefectSubspace D hD w hw v).comap
      (LinearMap.ker (weightedShift D hD w hw).adjoint.toLinearMap).subtype := by rfl

@[simp, grind =] theorem mem_kerChildDefectSubspace_iff {v : V}
    {x : ↥(LinearMap.ker (weightedShift D hD w hw).adjoint.toLinearMap)} :
    x ∈ kerChildDefectSubspace D hD w hw v ↔
      (x : lp (fun _ : V ↦ ℂ) 2) ∈ childDefectSubspace D hD w hw v := by exact .rfl

/-- `kerChildDefectSubspace D hD w hw v` is a closed subspace of `↥(ker S_w†)`. -/
instance instIsClosedKerChildDefectSubspace (v : V) :
    IsClosed (kerChildDefectSubspace D hD w hw v :
      Set ↥(LinearMap.ker (weightedShift D hD w hw).adjoint.toLinearMap)) :=
  (instIsClosedChildDefectSubspace D hD w hw v).preimage continuous_subtype_val

/-- Generation defect subspace viewed inside `↥(ker S_w†)`. -/
noncomputable def kerGenDefectSubspace (n : ℕ) :
    Submodule ℂ ↥(LinearMap.ker (weightedShift D hD w hw).adjoint.toLinearMap) :=
  (genDefectSubspace D hD w hw n).comap
    (LinearMap.ker (weightedShift D hD w hw).adjoint.toLinearMap).subtype

lemma kerGenDefectSubspace_def (n : ℕ) : kerGenDefectSubspace D hD w hw n =
    (genDefectSubspace D hD w hw n).comap
      (LinearMap.ker (weightedShift D hD w hw).adjoint.toLinearMap).subtype := by rfl

@[simp, grind =] theorem mem_kerGenDefectSubspace_iff {n : ℕ}
    {x : ↥(LinearMap.ker (weightedShift D hD w hw).adjoint.toLinearMap)} :
    x ∈ kerGenDefectSubspace D hD w hw n ↔
      (x : lp (fun _ : V ↦ ℂ) 2) ∈ genDefectSubspace D hD w hw n := by exact .rfl

/-- `kerGenDefectSubspace D hD w hw n` is a closed subspace of `↥(ker S_w†)`. -/
instance instIsClosedKerGenDefectSubspace (n : ℕ) :
    IsClosed (kerGenDefectSubspace D hD w hw n :
      Set ↥(LinearMap.ker (weightedShift D hD w hw).adjoint.toLinearMap)) :=
  (instIsClosedGenDefectSubspace D hD w hw n).preimage continuous_subtype_val

/-- `kerGenDefectSubspace D hD w hw 0` is orthogonal to every `kerChildDefectSubspace`. -/
theorem isOrtho_kerGenDefectSubspace_zero_kerChildDefectSubspace (v : V) :
    kerGenDefectSubspace D hD w hw 0 ⟂ kerChildDefectSubspace D hD w hw v :=
  (isOrtho_genDefectSubspace_zero_childDefectSubspace D hD w hw v).comap
    (LinearMap.ker (weightedShift D hD w hw).adjoint.toLinearMap).subtypeₗᵢ

/-- Distinct `kerChildDefectSubspace` summands are mutually orthogonal in `↥(ker S_w†)`. -/
theorem pairwise_orthogonal_kerChildDefectSubspace : Pairwise fun u v : V ↦
    kerChildDefectSubspace D hD w hw u ⟂ kerChildDefectSubspace D hD w hw v :=
  fun _ _ huv ↦ (pairwise_orthogonal_childDefectSubspace D hD w hw huv).comap
    (LinearMap.ker (weightedShift D hD w hw).adjoint.toLinearMap).subtypeₗᵢ

/-- Distinct `kerGenDefectSubspace` summands are mutually orthogonal in `↥(ker S_w†)`. -/
theorem pairwise_orthogonal_kerGenDefectSubspace : Pairwise fun m n : ℕ ↦
    kerGenDefectSubspace D hD w hw m ⟂ kerGenDefectSubspace D hD w hw n :=
  fun _ _ hmn ↦ (pairwise_orthogonal_genDefectSubspace D hD w hw hmn).comap
    (LinearMap.ker (weightedShift D hD w hw).adjoint.toLinearMap).subtypeₗᵢ

/-- Canonical linear isometric equivalence `↥(kerChildDefectSubspace v) ≃ₗᵢ[ℂ] ↥(D_v)`. -/
noncomputable def kerChildDefectSubspaceEquiv (v : V) :
    ↥(kerChildDefectSubspace D hD w hw v) ≃ₗᵢ[ℂ] ↥(childDefectSubspace D hD w hw v) :=
  { Submodule.comapSubtypeEquivOfLe (childDefectSubspace_le_ker_adjoint D hD w hw v) with
    norm_map' := fun _ ↦ rfl }

@[simp] theorem kerChildDefectSubspaceEquiv_apply_coe (v : V)
    (x : ↥(kerChildDefectSubspace D hD w hw v)) :
    (kerChildDefectSubspaceEquiv D hD w hw v x : lp (fun _ : V ↦ ℂ) 2) = x.1.1 := by rfl

@[simp] theorem kerChildDefectSubspaceEquiv_symm_apply_coe (v : V)
    (y : ↥(childDefectSubspace D hD w hw v)) : (((kerChildDefectSubspaceEquiv D hD w hw v).symm y :
      ↥(LinearMap.ker (weightedShift D hD w hw).adjoint.toLinearMap)) :
      lp (fun _ : V ↦ ℂ) 2) = y.1 := by rfl

/-- Canonical linear isometric equivalence `↥(kerGenDefectSubspace n) ≃ₗᵢ[ℂ] ↥(W_n)`. -/
noncomputable def kerGenDefectSubspaceEquiv (n : ℕ) :
    ↥(kerGenDefectSubspace D hD w hw n) ≃ₗᵢ[ℂ] ↥(genDefectSubspace D hD w hw n) :=
  { Submodule.comapSubtypeEquivOfLe (genDefectSubspace_le_ker_adjoint D hD w hw n) with
    norm_map' := fun _ ↦ rfl }

@[simp] theorem kerGenDefectSubspaceEquiv_apply_coe (n : ℕ)
    (x : ↥(kerGenDefectSubspace D hD w hw n)) :
    (kerGenDefectSubspaceEquiv D hD w hw n x : lp (fun _ : V ↦ ℂ) 2) = x.1.1 := by rfl

@[simp] theorem kerGenDefectSubspaceEquiv_symm_apply_coe (n : ℕ)
    (y : ↥(genDefectSubspace D hD w hw n)) : (((kerGenDefectSubspaceEquiv D hD w hw n).symm y :
      ↥(LinearMap.ker (weightedShift D hD w hw).adjoint.toLinearMap)) :
      lp (fun _ : V ↦ ℂ) 2) = y.1 := by rfl

private lemma coe_starProjection_comap_subtype {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {K M : Submodule ℂ E} [CompleteSpace ↥K]
    [IsClosed (SetLike.coe M)] (S : Submodule ℂ ↥K) [IsClosed (SetLike.coe S)]
    (hS : S = M.comap K.subtype) (hMK : M ≤ K) (x : ↥K) :
    ((S.starProjection x : ↥K) : E) = M.starProjection x.1 := by
  let y : ↥K := ⟨M.starProjection x.1, hMK (M.starProjection_apply_mem x.1)⟩
  have hy_mem : y ∈ S := by rw [hS]; exact M.starProjection_apply_mem x.1
  have hy_orth : x - y ∈ Sᗮ := fun u hu ↦ by
    rw [hS] at hu; exact M.sub_starProjection_mem_orthogonal x.1 u.1 hu
  exact congrArg Subtype.val (Submodule.eq_starProjection_of_mem_orthogonal hy_mem hy_orth)

private lemma hasSum_submodule_iff {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {K : Submodule ℂ E} {g : ι → ↥K} {z : ↥K} :
    HasSum g z ↔ HasSum (fun i ↦ (g i : E)) (z : E) := by
  rw [HasSum, HasSum, tendsto_subtype_rng]; simp only [Submodule.coe_sum]

/-- Unconditional expansion over all vertices inside `↥(ker S_w†)`. -/
theorem hasSum_starProjection_kerChildDefectSubspace
    (x : ↥(LinearMap.ker (weightedShift D hD w hw).adjoint.toLinearMap)) :
    HasSum (fun v : V ↦ (kerChildDefectSubspace D hD w hw v).starProjection x)
      (x - (kerGenDefectSubspace D hD w hw 0).starProjection x) := by
  rw [hasSum_submodule_iff]
  simp_rw [fun v ↦ coe_starProjection_comap_subtype (kerChildDefectSubspace D hD w hw v) rfl
      (childDefectSubspace_le_ker_adjoint D hD w hw v) x, Submodule.coe_sub,
    coe_starProjection_comap_subtype (kerGenDefectSubspace D hD w hw 0) rfl
      (genDefectSubspace_le_ker_adjoint D hD w hw 0) x]
  exact hasSum_starProjection_childDefectSubspace D hD w hw x.2

/-- Under nonzero shift weights, unconditional branching-vertex expansion inside `↥(ker S_w†)`. -/
theorem hasSum_starProjection_branching_kerChildDefectSubspace (hnz : HasNonzeroShiftWeights D r w)
    (x : ↥(LinearMap.ker (weightedShift D hD w hw).adjoint.toLinearMap)) :
    HasSum (fun v : branchingVertices D ↦ (kerChildDefectSubspace D hD w hw v.1).starProjection x)
      (x - (kerGenDefectSubspace D hD w hw 0).starProjection x) := by
  rw [hasSum_submodule_iff]
  simp_rw [fun v : branchingVertices D ↦ coe_starProjection_comap_subtype
      (kerChildDefectSubspace D hD w hw v.1) rfl
      (childDefectSubspace_le_ker_adjoint D hD w hw v.1) x, Submodule.coe_sub,
    coe_starProjection_comap_subtype (kerGenDefectSubspace D hD w hw 0) rfl
      (genDefectSubspace_le_ker_adjoint D hD w hw 0) x]
  exact hasSum_starProjection_branching_childDefectSubspace D hD w hw hnz x.2

/-- Under nonzero shift weights, unconditional generation expansion inside `↥(ker S_w†)`. -/
theorem hasSum_starProjection_kerGenDefectSubspace (hnz : HasNonzeroShiftWeights D r w)
    (x : ↥(LinearMap.ker (weightedShift D hD w hw).adjoint.toLinearMap)) :
    HasSum (fun n : ℕ ↦ (kerGenDefectSubspace D hD w hw n).starProjection x) x := by
  rw [hasSum_submodule_iff]
  simp_rw [fun n ↦ coe_starProjection_comap_subtype (kerGenDefectSubspace D hD w hw n) rfl
    (genDefectSubspace_le_ker_adjoint D hD w hw n) x]
  exact hasSum_starProjection_genDefectSubspace D hD w hw hnz x.2

/-- Under nonzero shift weights, `(⨆ n, kerGenDefectSubspace D hD w hw n)` is dense in
`↥(ker S_w†)`. -/
theorem topologicalClosure_iSup_kerGenDefectSubspace_eq_top (hnz : HasNonzeroShiftWeights D r w) :
    (⨆ n : ℕ, kerGenDefectSubspace D hD w hw n).topologicalClosure = ⊤ :=
  eq_top_iff.mpr fun x _ ↦ mem_closure_of_tendsto
    (hasSum_starProjection_kerGenDefectSubspace D hD w hw hnz x)
    (Eventually.of_forall fun _ ↦ Submodule.sum_mem _ fun n _ ↦
      Submodule.mem_iSup_of_mem n ((kerGenDefectSubspace D hD w hw n).starProjection_apply_mem x))

/-- Finite branching index vanishing: if `(branchingIndex D r : ℕ∞) < (n : ℕ∞)`, then `W_n = ⊥`. -/
theorem genDefectSubspace_eq_bot_of_branchingIndex_lt {n : ℕ}
    (hlt : branchingIndex D r < (n : ℕ∞)) : genDefectSubspace D hD w hw n = ⊥ := by
  cases n with
  | zero => exact absurd hlt (not_lt_of_ge zero_le)
  | succ m =>
    have hempty : branchingVertices D ∩ treeGeneration D r m = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun v ⟨hv_br, hv_gen⟩ ↦ not_lt_of_ge
        (mem_treeGeneration_iff.mp hv_gen ▸ le_branchingIndex_of_mem_branchingVertices hv_br) hlt
    rw [genDefectSubspace_succ, hempty]; simp

/-- Finite branching index vanishing inside `↥(ker S_w†)`: for `branchingIndex D r < n`,
`kerGenDefectSubspace D hD w hw n = ⊥`. -/
theorem kerGenDefectSubspace_eq_bot_of_branchingIndex_lt {n : ℕ}
    (hlt : branchingIndex D r < (n : ℕ∞)) : kerGenDefectSubspace D hD w hw n = ⊥ := by
  rw [kerGenDefectSubspace_def, genDefectSubspace_eq_bot_of_branchingIndex_lt D hD w hw hlt]
  ext x; simp
end KernelSubspaces
end AdjointKernelDecomposition

section GenerationCardinalRecursion
variable {V : Type u} (D : Digraph V) {r : V} (hD : IsRootedDirectedTree D r)
  (w : V → ℂ) (hw : IsBoundedShiftWeight D w)
include hD in
/-- The zeroth tree generation `{r}` has cardinality `1`. -/
theorem mk_treeGeneration_zero : #(treeGeneration D r 0) = 1 := by
  rw [hD.treeGeneration_zero]; exact Cardinal.mk_singleton r

/-- The zeroth generation defect subspace `W_0 = ℂ · e_r` has dimension `1`. -/
@[simp] theorem finrank_genDefectSubspace_zero :
    Module.finrank ℂ ↥(genDefectSubspace D hD w hw 0) = 1 := by
  classical
  have hne : lp.single (E := fun _ : V ↦ ℂ) 2 r (1 : ℂ) ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun f : lp (fun _ : V ↦ ℂ) 2 ↦ f r) h0; simp [lp.single_apply] at h1
  rw [genDefectSubspace_zero, finrank_span_singleton hne]

/-- Every `HilbertBasis` of `W_0 = ℂ · e_r` has index cardinality `1`. -/
theorem mk_eq_one_of_hilbertBasis_genDefectSubspace_zero {ι : Type v}
    (b : HilbertBasis ι ℂ ↥(genDefectSubspace D hD w hw 0)) : #ι = 1 := by
  have _ : FiniteDimensional ℂ ↥(genDefectSubspace D hD w hw 0) := by
    classical rw [genDefectSubspace_zero]; infer_instance
  have h := hilbertBasis_lift_mk_eq b
    (stdOrthonormalBasis ℂ ↥(genDefectSubspace D hD w hw 0)).toHilbertBasis
  rwa [Cardinal.lift_uzero, Cardinal.mk_fin, finrank_genDefectSubspace_zero, Nat.cast_one,
    Cardinal.lift_one] at h

/-- Universe-lifted local child cardinal identity: for any `HilbertBasis ι ℂ ↥(D_v)` on a
leafless rooted directed tree with nonzero shift weights,
`Cardinal.lift.{w} #(D.outNeighborSet v) = 1 + Cardinal.lift.{u} #ι`. -/
theorem lift_mk_outNeighborSet_eq_one_add_of_hilbertBasis_childDefectSubspace
    (hleaf : IsLeafless D) (hnz : HasNonzeroShiftWeights D r w) (v : V)
    {ι : Type w} (b : HilbertBasis ι ℂ ↥(childDefectSubspace D hD w hw v)) :
    Cardinal.lift.{w} #(D.outNeighborSet v) = 1 + Cardinal.lift.{u} #ι := by
  classical
  set sv := weightedShift D hD w hw (lp.single 2 v 1); let L := Submodule.span ℂ {sv}
  have hL_closed : IsClosed (SetLike.coe L) := L.isClosed_of_finiteDimensional
  have hsv_ne : sv ≠ 0 := by
    obtain ⟨u₀, hu₀⟩ := isLeafless_iff_outNeighborSet_nonempty.mp hleaf v
    have hadj : D.Adj v u₀ := hu₀; intro h0
    have hu0_eq := congrArg (fun f : lp (fun _ : V ↦ ℂ) 2 ↦ f u₀) h0
    rw [show sv u₀ = w u₀ by
      dsimp only [sv]; rw [weightedShift_single_apply D hD w hw v u₀, ite_eq_left hadj]] at hu0_eq
    exact (hasNonzeroShiftWeights_iff.mp hnz).2 u₀ (hD.ne_root_of_adj hadj) hu0_eq
  have hL_le : L ≤ coordSubspace (D.outNeighborSet v) := by
    rw [Submodule.span_singleton_le_iff_mem, mem_coordSubspace_iff]; intro u hu
    have hadj : ¬ D.Adj v u := hu
    dsimp only [sv]; rw [weightedShift_single_apply D hD w hw v u, ite_eq_right hadj]
  have hsup : L ⊔ childDefectSubspace D hD w hw v = coordSubspace (D.outNeighborSet v) := by
    rw [childDefectSubspace_def, inf_comm]
    exact Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection hL_le
  have horth : L ⟂ childDefectSubspace D hD w hw v := by
    rw [childDefectSubspace_def]
    exact (Submodule.isOrtho_orthogonal_right L).mono_right inf_le_right
  have _ : IsClosed (SetLike.coe (L ⊔ childDefectSubspace D hD w hw v)) :=
    isClosed_sup_of_isOrtho hL_closed (instIsClosedChildDefectSubspace D hD w hw v) horth
  let e₀ : ↥L := ‖sv‖⁻¹ • ⟨sv, Submodule.subset_span (Set.mem_singleton sv)⟩
  have he₀_norm : ‖e₀‖ = 1 := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg _)]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hsv_ne)
  let v_sup : Unit ⊕ ι → ↥(L ⊔ childDefectSubspace D hD w hw v) :=
    Sum.elim (fun _ ↦ ⟨e₀.1, Submodule.mem_sup_left e₀.2⟩)
      (fun j ↦ ⟨(b j : _), Submodule.mem_sup_right (b j).2⟩)
  have hv_orth : Orthonormal ℂ v_sup := by
    refine ⟨fun x ↦ ?_, fun x y hxy ↦ ?_⟩
    · cases x with | inl _ => exact he₀_norm | inr j => exact b.orthonormal.1 j
    · cases x <;> cases y
      · exact (hxy rfl).elim
      · exact horth.inner_eq e₀.2 (b _).2
      · exact horth.symm.inner_eq (b _).2 e₀.2
      · exact b.orthonormal.2 fun h ↦ hxy (congrArg Sum.inr h)
  have hv_bot : (Submodule.span ℂ (Set.range v_sup))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro x hx
    obtain ⟨y₁, hy₁, y₂, hy₂, hsum⟩ := Submodule.mem_sup.mp x.2
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hy₁
    have hxe₀ : ⟪(x : lp (fun _ : V ↦ ℂ) 2), e₀.1⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal' _ x).mp hx _ (Submodule.subset_span ⟨Sum.inl (), rfl⟩)
    have hxsv : ⟪(x : lp (fun _ : V ↦ ℂ) 2), sv⟫_ℂ = 0 := by
      have hscaled : ⟪(x : lp (fun _ : V ↦ ℂ) 2), ((‖sv‖⁻¹ : ℝ) : ℂ) • sv⟫_ℂ = 0 := hxe₀
      rw [inner_smul_right, mul_eq_zero] at hscaled
      exact hscaled.resolve_left (by exact_mod_cast (inv_pos.mpr (norm_pos_iff.mpr hsv_ne)).ne')
    have hx1 : ⟪(x : lp (fun _ : V ↦ ℂ) 2), y₁⟫_ℂ = 0 := by
      rw [← hc, inner_smul_right, hxsv, mul_zero]
    have hx2 : ⟪(x : lp (fun _ : V ↦ ℂ) 2), y₂⟫_ℂ = 0 :=
      b.inner_eq_zero_of_forall_inner_eq_zero
        (fun j ↦ (Submodule.mem_orthogonal' _ x).mp hx _ (Submodule.subset_span ⟨Sum.inr j, rfl⟩))
        hy₂
    have hself : ⟪(x : lp (fun _ : V ↦ ℂ) 2), (x : lp (fun _ : V ↦ ℂ) 2)⟫_ℂ = 0 := by
      nth_rw 2 [← hsum]; rw [inner_add_right, hx1, hx2, add_zero]
    exact Subtype.ext (inner_self_eq_zero.mp hself)
  let b_sup := (HilbertBasis.mkOfOrthogonalEqBot hv_orth hv_bot).mapₗᵢ
    (LinearIsometryEquiv.ofEq _ _ hsup)
  have hcard := hilbertBasis_lift_mk_eq (coordSubspaceHilbertBasis (D.outNeighborSet v)) b_sup
  simpa [Cardinal.mk_sum, Cardinal.lift_add, Cardinal.lift_one] using hcard

/-- Local child cardinal identity: on a leafless rooted directed tree with nonzero shift weights,
`#(D.outNeighborSet v) = 1 + #ι` for any `HilbertBasis ι ℂ ↥(D_v)` with `ι : Type u`. -/
theorem mk_outNeighborSet_eq_one_add_of_hilbertBasis_childDefectSubspace
    (hleaf : IsLeafless D) (hnz : HasNonzeroShiftWeights D r w) (v : V)
    {ι : Type u} (b : HilbertBasis ι ℂ ↥(childDefectSubspace D hD w hw v)) :
    #(D.outNeighborSet v) = 1 + #ι := by
  simpa using lift_mk_outNeighborSet_eq_one_add_of_hilbertBasis_childDefectSubspace D hD w hw
    hleaf hnz v b

private lemma sigma_subtype_ext {A : Set V} {B : V → Set V}
    {p₁ p₂ : Σ a : A, B a.1} (ha : p₁.1.1 = p₂.1.1) (hb : p₁.2.1 = p₂.2.1) : p₁ = p₂ := by
  rcases p₁ with ⟨⟨_, _⟩, ⟨_, _⟩⟩; rcases p₂ with ⟨⟨_, _⟩, ⟨_, _⟩⟩
  dsimp only at ha hb; subst ha; subst hb; rfl

private noncomputable def sigmaTreeGenerationOutNeighborEquiv (n : ℕ) :
    (Σ v : treeGeneration D r n, D.outNeighborSet v.1) ≃ treeGeneration D r (n + 1) where
  toFun p := ⟨p.2.1, by
    rw [mem_treeGeneration_iff, hD.treeDepth_of_adj p.2.2, mem_treeGeneration_iff.mp p.1.2]⟩
  invFun u :=
    have hur : u.1 ≠ r := by
      rintro h; have := u.2; rw [mem_treeGeneration_iff, h, treeDepth_root] at this; omega
    ⟨⟨treeParent D hD u.1, by
      rw [mem_treeGeneration_iff]; have := hD.treeDepth_treeParent_add_one hur
      have := mem_treeGeneration_iff.mp u.2; omega⟩, ⟨u.1, hD.adj_treeParent_of_ne hur⟩⟩
  left_inv := fun ⟨⟨_, _⟩, ⟨_, huv⟩⟩ ↦ sigma_subtype_ext (hD.treeParent_eq_of_adj huv) rfl
  right_inv := fun ⟨_, _⟩ ↦ rfl

/-- **Universe-lifted generation cardinal recursion**: on a leafless rooted directed tree with
nonzero shift weights, `Cardinal.lift.{w} #(G_{n + 1}) = Cardinal.lift.{w} #(G_n) +
Cardinal.lift.{u} #ι` for every `HilbertBasis ι ℂ ↥(W_{n + 1})`. -/
theorem lift_mk_treeGeneration_succ_eq_add_of_hilbertBasis_genDefectSubspace
    (hleaf : IsLeafless D) (hnz : HasNonzeroShiftWeights D r w) (n : ℕ)
    {ι : Type w} (b : HilbertBasis ι ℂ ↥(genDefectSubspace D hD w hw (n + 1))) :
    Cardinal.lift.{w} #(treeGeneration D r (n + 1)) =
      Cardinal.lift.{w} #(treeGeneration D r n) + Cardinal.lift.{u} #ι := by
  let M : treeGeneration D r n → Submodule ℂ (lp (fun _ : V ↦ ℂ) 2) :=
    fun v ↦ childDefectSubspace D hD w hw v.1
  let s : ∀ v : treeGeneration D r n, Set ↥(M v) :=
    fun v ↦ (exists_hilbertBasis ℂ ↥(M v)).choose
  let bv : ∀ v : treeGeneration D r n, HilbertBasis (s v) ℂ ↥(M v) :=
    fun v ↦ (exists_hilbertBasis ℂ ↥(M v)).choose_spec.choose
  have hgen : #(treeGeneration D r (n + 1)) =
      #(treeGeneration D r n) + #(Σ v : treeGeneration D r n, s v) := by
    have hsum : #(treeGeneration D r (n + 1)) =
        Cardinal.sum fun v : treeGeneration D r n ↦ #(D.outNeighborSet v.1) := by
      rw [← Cardinal.mk_congr (sigmaTreeGenerationOutNeighborEquiv D hD n), Cardinal.mk_sigma]
    have hchild : ∀ v : treeGeneration D r n, #(D.outNeighborSet v.1) = 1 + #(s v) := fun v ↦
      mk_outNeighborSet_eq_one_add_of_hilbertBasis_childDefectSubspace D hD w hw hleaf hnz v.1
        (bv v)
    simp_rw [hchild] at hsum
    rw [Cardinal.sum_add_distrib', Cardinal.sum_const, Cardinal.lift_one, mul_one,
      Cardinal.lift_id, ← Cardinal.mk_sigma] at hsum
    exact hsum
  have hiSup_eq : (⨆ v ∈ branchingVertices D ∩ treeGeneration D r n,
      childDefectSubspace D hD w hw v) = ⨆ v : treeGeneration D r n, M v := by
    refine le_antisymm (iSup₂_le fun v ⟨_, hv_gen⟩ ↦
      le_iSup (fun u : treeGeneration D r n ↦ M u) ⟨v, hv_gen⟩) (iSup_le fun ⟨v, hv_gen⟩ ↦ ?_)
    by_cases hv_br : v ∈ branchingVertices D
    · exact le_biSup (childDefectSubspace D hD w hw) ⟨hv_br, hv_gen⟩
    · dsimp only [M]
      rw [childDefectSubspace_eq_bot_of_notMem_branchingVertices D hD w hw hnz hv_br]; exact bot_le
  have hW_eq : genDefectSubspace D hD w hw (n + 1) = (⨆ v, M v).topologicalClosure := by
    rw [genDefectSubspace_succ, hiSup_eq]
  have horth : Pairwise fun u v : treeGeneration D r n ↦ M u ⟂ M v :=
    fun _ _ huv ↦ pairwise_orthogonal_childDefectSubspace D hD w hw (Subtype.coe_ne_coe.mpr huv)
  set K := (⨆ v, M v).topologicalClosure
  let vec : (Σ v : treeGeneration D r n, s v) → ↥K := fun p ↦ ⟨(bv p.1 p.2 : _),
    Submodule.le_topologicalClosure _ (Submodule.mem_iSup_of_mem p.1 (bv p.1 p.2).2)⟩
  have hv_orth : Orthonormal ℂ vec := by
    refine ⟨fun p ↦ (bv p.1).orthonormal.1 p.2, fun ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hp ↦ ?_⟩
    by_cases hi : i₁ = i₂
    · subst hi; exact (bv i₁).orthonormal.2 fun h ↦ hp (by subst h; rfl)
    · exact (horth hi).inner_eq (bv i₁ j₁).2 (bv i₂ j₂).2
  have hv_bot : (Submodule.span ℂ (Set.range vec))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro x hx
    have hx_orth : (x : lp (fun _ : V ↦ ℂ) 2) ∈ Kᗮ := by
      rw [Submodule.orthogonal_closure, ← Submodule.iInf_orthogonal, Submodule.mem_iInf]
      intro i y hy
      have hbasis : ∀ j : s i, ⟪(x : lp (fun _ : V ↦ ℂ) 2), (bv i j : _)⟫_ℂ = 0 := fun j ↦
        (Submodule.mem_orthogonal' _ x).mp hx (vec ⟨i, j⟩) (Submodule.subset_span ⟨⟨i, j⟩, rfl⟩)
      exact inner_eq_zero_symm.mp
        (HilbertBasis.inner_eq_zero_of_forall_inner_eq_zero (bv i) hbasis hy)
    exact Subtype.ext (inner_self_eq_zero.mp (hx_orth x.1 x.2))
  let b_W := (HilbertBasis.mkOfOrthogonalEqBot hv_orth hv_bot).mapₗᵢ
    (LinearIsometryEquiv.ofEq _ _ hW_eq.symm)
  have hcard := hilbertBasis_lift_mk_eq b_W b
  have hgen_lift := congrArg Cardinal.lift.{w, u} hgen
  rw [Cardinal.lift_add, hcard] at hgen_lift
  exact hgen_lift

/-- **Generation cardinal recursion**: on a leafless rooted directed tree with nonzero shift
weights, `#(G_{n + 1}) = #(G_n) + #ι` for any `HilbertBasis ι ℂ ↥(W_{n + 1})` with
`ι : Type u`. -/
theorem mk_treeGeneration_succ_eq_add_of_hilbertBasis_genDefectSubspace
    (hleaf : IsLeafless D) (hnz : HasNonzeroShiftWeights D r w) (n : ℕ)
    {ι : Type u} (b : HilbertBasis ι ℂ ↥(genDefectSubspace D hD w hw (n + 1))) :
    #(treeGeneration D r (n + 1)) = #(treeGeneration D r n) + #ι := by
  simpa using lift_mk_treeGeneration_succ_eq_add_of_hilbertBasis_genDefectSubspace D hD w hw
    hleaf hnz n b

/-- On an out-locally finite rooted directed tree, every `W_n` is finite-dimensional over `ℂ`. -/
theorem finiteDimensional_genDefectSubspace (hlf : D.IsOutLocallyFinite) (n : ℕ) :
    FiniteDimensional ℂ ↥(genDefectSubspace D hD w hw n) := by
  have _ : Finite ↥(treeGeneration D r n) := (hD.finite_treeGeneration hlf n).to_subtype
  let _ : Fintype ↥(treeGeneration D r n) := Fintype.ofFinite _
  have _ : FiniteDimensional ℂ ↥(coordSubspace (treeGeneration D r n)) := Module.Finite.of_basis
    (coordSubspaceHilbertBasis (treeGeneration D r n)).toOrthonormalBasis.toBasis
  exact Module.Finite.of_injective
    (Submodule.inclusion (genDefectSubspace_le_coordSubspace_treeGeneration D hD w hw n))
    (Submodule.inclusion_injective _)

/-- Finite-dimensional generation recursion: on an out-locally finite, leafless rooted directed
tree with nonzero shift weights, `Nat.card G_{n + 1} = Nat.card G_n + finrank ℂ ↥(W_{n + 1})`. -/
theorem natCard_treeGeneration_succ_eq_add_finrank_genDefectSubspace (hleaf : IsLeafless D)
    (hnz : HasNonzeroShiftWeights D r w) (hlf : D.IsOutLocallyFinite) (n : ℕ) :
    Nat.card (treeGeneration D r (n + 1)) = Nat.card (treeGeneration D r n) +
      Module.finrank ℂ ↥(genDefectSubspace D hD w hw (n + 1)) := by
  have _ : Finite ↥(treeGeneration D r (n + 1)) := (hD.finite_treeGeneration hlf (n + 1)).to_subtype
  have _ : Finite ↥(treeGeneration D r n) := (hD.finite_treeGeneration hlf n).to_subtype
  have _ : FiniteDimensional ℂ ↥(genDefectSubspace D hD w hw (n + 1)) :=
    finiteDimensional_genDefectSubspace D hD w hw hlf (n + 1)
  have hcard := lift_mk_treeGeneration_succ_eq_add_of_hilbertBasis_genDefectSubspace D hD w hw
    hleaf hnz n (stdOrthonormalBasis ℂ ↥(genDefectSubspace D hD w hw (n + 1))).toHilbertBasis
  rw [Cardinal.lift_uzero, Cardinal.lift_uzero, Cardinal.mk_fin, Cardinal.lift_natCast] at hcard
  refine Nat.cast_injective (R := Cardinal.{u}) ?_
  rw [Nat.cast_add, Nat.cast_card, Nat.cast_card]
  exact hcard
end GenerationCardinalRecursion

section WanderingSubspace
variable {V : Type u} (D : Digraph V) {r : V} (hD : IsRootedDirectedTree D r)
  (w : V → ℂ) (hw : IsBoundedShiftWeight D w)
/-- Every canonical basis vector `e_v` lies in `⨆ k ≤ treeDepth D r v, S_w ^ k (ker S_w†)`. -/
theorem single_mem_iSup_map_weightedShift_pow_ker_adjoint [DecidableEq V] (v : V) :
    lp.single (E := fun _ : V ↦ ℂ) 2 v 1 ∈ ⨆ k ≤ treeDepth D r v,
      Submodule.map (((weightedShift D hD w hw) ^ k).toLinearMap)
        (LinearMap.ker (weightedShift D hD w hw).adjoint.toLinearMap) := by
  let S := weightedShift D hD w hw
  let M : ℕ → Submodule ℂ (lp (fun _ : V ↦ ℂ) 2) := fun m ↦
    ⨆ k ≤ m, Submodule.map ((S ^ k).toLinearMap) (LinearMap.ker S.adjoint.toLinearMap)
  suffices hall : ∀ m : ℕ, ∀ z : V, treeDepth D r z = m → lp.single 2 z 1 ∈ M m from
    hall (treeDepth D r v) v rfl
  intro m; induction m with
  | zero =>
    intro z hz; obtain rfl := hD.treeDepth_eq_zero_iff.mp hz
    exact ker_le_biSup_map_pow_ker S 0 (adjoint_weightedShift_single_root D hD w hw)
  | succ m ih =>
    intro z hz; have hzr : z ≠ r := by rintro rfl; simp at hz
    let p := treeParent D hD z
    have hp_depth : treeDepth D r p = m := by
      have h1 := hD.treeDepth_treeParent_add_one hzr
      change treeDepth D r p + 1 = treeDepth D r z at h1; omega
    have hSp_mem : S (lp.single 2 p 1) ∈ M (m + 1) :=
      mem_biSup_map_pow_ker_succ S m ⟨lp.single 2 p 1, ih p hp_depth, rfl⟩
    by_cases hnorm : ‖S (lp.single 2 p 1)‖ = 0
    · have hwz0 : w z = 0 := by
        have hval := congrArg (fun f : lp (fun _ : V ↦ ℂ) 2 ↦ f z) (norm_eq_zero.mp hnorm)
        rw [weightedShift_single_apply D hD w hw p z, ite_eq_left (hD.adj_treeParent_of_ne hzr)]
          at hval; simpa using hval
      exact ker_le_biSup_map_pow_ker S (m + 1) <| by
        rw [LinearMap.mem_ker, _root_.ContinuousLinearMap.coe_coe,
          adjoint_weightedShift_single_of_ne D hD hzr w hw, hwz0, star_zero, zero_smul]
    · let α : ℂ := ((‖S (lp.single 2 p 1)‖ ^ 2 : ℝ) : ℂ)
      have hα : α ≠ 0 := by dsimp only [α]; exact_mod_cast (sq_pos_of_ne_zero hnorm).ne'
      let c : ℂ := star (w z) / α
      have hg_ker : lp.single 2 z 1 - c • S (lp.single 2 p 1) ∈
          LinearMap.ker S.adjoint.toLinearMap := by
        rw [LinearMap.mem_ker, _root_.ContinuousLinearMap.coe_coe]
        have hSS : S.adjoint (S (lp.single 2 p 1)) = α • lp.single 2 p 1 := by
          simpa [S, α, pow_one] using adjoint_pow_weightedShift_pow_single D hD w hw 1 p
        rw [map_sub, map_smul, adjoint_weightedShift_single_of_ne D hD hzr w hw, hSS,
          smul_smul, div_mul_cancel₀ _ hα, sub_self]
      rw [← sub_add_cancel (lp.single 2 z 1) (c • S (lp.single 2 p 1))]
      exact (M (m + 1)).add_mem (ker_le_biSup_map_pow_ker S (m + 1) hg_ker)
        ((M (m + 1)).smul_mem c hSp_mem)

/-- **Shimorin wandering subspace theorem for rooted directed trees**: every bounded weighted shift
`weightedShift D hD w hw` satisfies the wandering subspace property without leaflessness,
out-local finiteness, or nonzero-weight hypotheses. -/
theorem hasWanderingSubspaceProperty_weightedShift :
    ContinuousLinearMap.HasWanderingSubspaceProperty (weightedShift D hD w hw) := by
  classical
  set S := weightedShift D hD w hw; set K := LinearMap.ker S.adjoint.toLinearMap
  set W := ⨆ n : ℕ, Submodule.map ((S ^ n).toLinearMap) K
  rw [ContinuousLinearMap.hasWanderingSubspaceProperty_iff, eq_top_iff]; rintro f -
  have hsingle_mem : ∀ v : V, lp.single (E := fun _ : V ↦ ℂ) 2 v (f v) ∈ W := fun v ↦ by
    have h1 := (iSup₂_le fun k _ ↦ le_iSup (fun n : ℕ ↦ Submodule.map ((S ^ n).toLinearMap) K) k)
      (single_mem_iSup_map_weightedShift_pow_ker_adjoint D hD w hw v)
    rw [show lp.single (E := fun _ : V ↦ ℂ) 2 v (f v) = f v • lp.single 2 v 1 by
      simpa using lp.single_smul (E := fun _ : V ↦ ℂ) 2 v (f v) (1 : ℂ)]
    exact W.smul_mem (f v) h1
  exact mem_closure_of_tendsto (lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) f)
    (Eventually.of_forall fun _ ↦ W.sum_mem fun v _ ↦ hsingle_mem v)
end WanderingSubspace
end PaperLib.Digraph
