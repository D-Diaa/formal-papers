/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Topology.ShrinkingLemma
import TauCeti.Geometry.Manifold.ContMDiff.RestrictScalars
import TauCeti.Geometry.Manifold.IsManifold.RestrictScalars
import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars
import TauCeti.Geometry.Manifold.VectorBundle.Hom

/-!
# Smooth Partitions of Unity on Paracompact Manifolds and Existence of Hermitian Metrics

Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), this module establishes:

1. **Smooth subordinate partitions of unity on paracompact manifolds**
   (`PaperLib.HermitianManifold.exists_smoothPartitionOfUnity_isSubordinate_of_paracompact`):
   every paracompact Hausdorff finite-dimensional smooth manifold admits a smooth partition of
   unity subordinate to any open cover, without assuming second-countability or
   `σ`-compactness.
2. **Existence of smooth Hermitian bundle metrics**
   (`PaperLib.HermitianManifold.exists_hermitianMetric_of_paracompact`):
   every finite-rank holomorphic vector bundle over a paracompact Hausdorff complex manifold
   without boundary modelled on a finite-dimensional complex normed space admits a smooth
   `i`-invariant Riemannian bundle metric `h` on its underlying real vector bundle (equivalently,
   a smooth Hermitian metric via `⟨u, w⟩_h = h_x(u, w) + i · h_x(i u, w)`).

## Main results

- `PaperLib.HermitianManifold.exists_smoothPartitionOfUnity_isSubordinate_of_paracompact`
- `PaperLib.HermitianManifold.exists_hermitianMetric_of_paracompact`

## References

- S. Kobayashi, *Differential Geometry of Complex Vector Bundles*, Princeton University Press,
  1987, Chapter I, §1–§4.
- P. Griffiths and J. Harris, *Principles of Algebraic Geometry*, Wiley, 1978, Chapter 1.
-/

public section

noncomputable section

open Bundle FiberBundle Filter Function Module Set
open scoped ContDiff InnerProductSpace Manifold Topology

namespace PaperLib.HermitianManifold

/-! ### 1. Smooth Subordinate Partitions of Unity on Paracompact Manifolds -/

section ParacompactPartitionOfUnity

private theorem isCompact_closure_of_mem_nhds {X : Type*} [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] {x : X} {U : Set X} (hU : IsOpen U) (hx : x ∈ U) :
    ∃ N : Set X, IsOpen N ∧ x ∈ N ∧ IsCompact (closure N) ∧ closure N ⊆ U := by
  obtain ⟨K, hKc, hxK, hKU⟩ := exists_compact_subset hU hx
  refine ⟨interior K, isOpen_interior, hxK, ?_, ?_⟩
  · exact hKc.of_isClosed_subset isClosed_closure
      (closure_minimal interior_subset hKc.isClosed)
  · exact (closure_minimal interior_subset hKc.isClosed).trans hKU

/-- **Smooth subordinate partitions of unity on paracompact manifolds**: any paracompact Hausdorff
smooth manifold modelled on a finite-dimensional real normed space `E` (with locally compact
model `H`) admits a smooth partition of unity subordinate to any open cover `U`, without
assuming second-countability or `σ`-compactness. -/
theorem exists_smoothPartitionOfUnity_isSubordinate_of_paracompact
    {ι : Type*} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [LocallyCompactSpace H]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [ParacompactSpace M]
    {U : ι → Set M} (hU : ∀ α, IsOpen (U α)) (hcov : Set.univ ⊆ ⋃ α, U α) :
    ∃ ρ : SmoothPartitionOfUnity ι I M Set.univ, ρ.IsSubordinate U := by
  classical
  by_cases hM : IsEmpty M
  · refine ⟨{
      toFun := fun _ ↦ ⟨0, contMDiff_const⟩
      locallyFinite' := fun x ↦ False.elim (hM.false x)
      nonneg' := fun _ x ↦ False.elim (hM.false x)
      sum_eq_one' := fun x _ ↦ False.elim (hM.false x)
      sum_le_one' := fun x ↦ False.elim (hM.false x) }, fun _ x ↦ False.elim (hM.false x)⟩
  have hLC : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  have hNorm : NormalSpace M := NormalSpace.of_paracompactSpace_r1Space
  have hα : ∀ x : M, ∃ α : ι, x ∈ U α := fun x ↦ mem_iUnion.mp (hcov (mem_univ x))
  let α₀ : M → ι := fun x ↦ (hα x).choose
  have hα₀ : ∀ x : M, x ∈ U (α₀ x) := fun x ↦ (hα x).choose_spec
  have hN : ∀ x : M, ∃ N : Set M, IsOpen N ∧ x ∈ N ∧ IsCompact (closure N) ∧ closure N ⊆ U (α₀ x) :=
    fun x ↦ isCompact_closure_of_mem_nhds (hU (α₀ x)) (hα₀ x)
  let N : M → Set M := fun x ↦ (hN x).choose
  have hN_open : ∀ x, IsOpen (N x) := fun x ↦ (hN x).choose_spec.1
  have hN_mem : ∀ x, x ∈ N x := fun x ↦ (hN x).choose_spec.2.1
  have hN_comp : ∀ x, IsCompact (closure (N x)) := fun x ↦ (hN x).choose_spec.2.2.1
  have hN_sub : ∀ x, closure (N x) ⊆ U (α₀ x) := fun x ↦ (hN x).choose_spec.2.2.2
  have hN_cov : ⋃ x : M, N x = Set.univ :=
    eq_univ_iff_forall.mpr fun x ↦ mem_iUnion.mpr ⟨x, hN_mem x⟩
  obtain ⟨β, W, hW_open, hW_cov, hW_lf, hW_ref⟩ :=
    ParacompactSpace.locallyFinite_refinement M N hN_open hN_cov
  let pick : β → M := fun b ↦ (hW_ref b).choose
  have hW_sub_N : ∀ b : β, W b ⊆ N (pick b) := fun b ↦ (hW_ref b).choose_spec
  let α₁ : β → ι := fun b ↦ α₀ (pick b)
  have hW_comp : ∀ b : β, IsCompact (closure (W b)) := fun b ↦
    (hN_comp (pick b)).of_isClosed_subset isClosed_closure (closure_mono (hW_sub_N b))
  have hW_sub_U : ∀ b : β, closure (W b) ⊆ U (α₁ b) := fun b ↦
    (closure_mono (hW_sub_N b)).trans (hN_sub (pick b))
  have hW_pf : ∀ x ∈ Set.univ, {b : β | x ∈ W b}.Finite := fun x _ ↦ hW_lf.point_finite x
  obtain ⟨V, hV_cov, hV_open, hV_cl⟩ :=
    exists_subset_iUnion_closure_subset isClosed_univ hW_open hW_pf hW_cov.symm.subset
  have hV_comp : ∀ b : β, IsCompact (closure (V b)) := fun b ↦
    (hW_comp b).of_isClosed_subset isClosed_closure ((hV_cl b).trans subset_closure)
  -- For each `b : β`, cover compact `closure (V b)` by finitely many bumps supported in `W b`
  have hbump_pt : ∀ (b : β) (y : closure (V b)),
      ∃ f : SmoothBumpFunction I y.1, tsupport (f : M → ℝ) ⊆ W b := fun b y ↦ by
    obtain ⟨f, _, hf⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) y.1).mem_iff.mp
      ((hW_open b).mem_nhds (hV_cl b y.2))
    exact ⟨f, hf⟩
  let bumpAt (b : β) (y : closure (V b)) : SmoothBumpFunction I y.1 := (hbump_pt b y).choose
  have hbumpAt_tsupp (b : β) (y : closure (V b)) :
      tsupport (bumpAt b y : M → ℝ) ⊆ W b := (hbump_pt b y).choose_spec
  let openOne (b : β) (y : closure (V b)) : Set M := interior {z : M | (bumpAt b y : M → ℝ) z = 1}
  have hopenOne_open (b : β) (y : closure (V b)) : IsOpen (openOne b y) := isOpen_interior
  have hopenOne_mem (b : β) (y : closure (V b)) : y.1 ∈ openOne b y :=
    mem_interior_iff_mem_nhds.mpr (bumpAt b y).eventuallyEq_one
  have hV_sub_cover (b : β) : closure (V b) ⊆ ⋃ y : closure (V b), openOne b y := fun z hz ↦
    mem_iUnion.mpr ⟨⟨z, hz⟩, hopenOne_mem b ⟨z, hz⟩⟩
  have hfin_b : ∀ b : β, ∃ t : Finset (closure (V b)),
      closure (V b) ⊆ ⋃ y ∈ t, openOne b y := fun b ↦
    (hV_comp b).elim_finite_subcover (openOne b) (hopenOne_open b) (hV_sub_cover b)
  let finPts (b : β) : Finset (closure (V b)) := (hfin_b b).choose
  have hfinPts_cov (b : β) : closure (V b) ⊆ ⋃ y ∈ finPts b, openOne b y :=
    (hfin_b b).choose_spec
  let ψ_fun (b : β) (z : M) : ℝ := ∑ y ∈ finPts b, (bumpAt b y : M → ℝ) z
  have hψ_smooth (b : β) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (ψ_fun b) := by
    dsimp only [ψ_fun]
    induction finPts b using Finset.induction_on with
    | empty => simpa using contMDiff_const
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (bumpAt b a).contMDiff.add ih
  let ψMap (b : β) : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯ := ⟨ψ_fun b, hψ_smooth b⟩
  have hψ_nonneg (b : β) (z : M) : 0 ≤ ψMap b z :=
    Finset.sum_nonneg fun y _ ↦ (bumpAt b y).nonneg
  have hψ_ge_one (b : β) {z : M} (hz : z ∈ V b) : 1 ≤ ψMap b z := by
    have hzcl : z ∈ closure (V b) := subset_closure hz
    obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.mp (hfinPts_cov b hzcl)
    have h1 : (bumpAt b y : M → ℝ) z = 1 := interior_subset hzy
    change (1 : ℝ) ≤ ∑ w ∈ finPts b, (bumpAt b w : M → ℝ) z
    calc (1 : ℝ) = (bumpAt b y : M → ℝ) z := h1.symm
      _ ≤ ∑ w ∈ finPts b, (bumpAt b w : M → ℝ) z :=
        Finset.single_le_sum (fun w _ ↦ (bumpAt b w).nonneg) hy
  have hψ_tsupp (b : β) : tsupport (ψMap b : M → ℝ) ⊆ W b := by
    have hsub : Function.support (ψMap b : M → ℝ) ⊆
        ⋃ y ∈ finPts b, tsupport (bumpAt b y : M → ℝ) := by
      intro z hz
      change (∑ y ∈ finPts b, (bumpAt b y : M → ℝ) z) ≠ 0 at hz
      obtain ⟨y, hy, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
      exact mem_iUnion₂.mpr ⟨y, hy, subset_closure (Function.mem_support.mpr hne)⟩
    have hclosed : IsClosed (⋃ y ∈ finPts b, tsupport (bumpAt b y : M → ℝ)) :=
      isClosed_biUnion_finset fun y _ ↦ isClosed_tsupport _
    exact (closure_minimal hsub hclosed).trans
      (iUnion₂_subset fun y _ ↦ hbumpAt_tsupp b y)
  have hψ_supp (b : β) : Function.support (ψMap b : M → ℝ) ⊆ W b :=
    subset_closure.trans (hψ_tsupp b)
  -- Local finiteness helper around any `z₀ : M`
  have hnhds_fin : ∀ z₀ : M, ∃ O : Set M, IsOpen O ∧ z₀ ∈ O ∧
      ∃ F : Finset β, ∀ b : β, (O ∩ W b).Nonempty → b ∈ F := by
    intro z₀
    obtain ⟨O, hOz₀, hO_fin⟩ := hW_lf z₀
    obtain ⟨O', hO'O, hO'open, hz₀O'⟩ := mem_nhds_iff.mp hOz₀
    refine ⟨O', hO'open, hz₀O', hO_fin.toFinset, fun b hb ↦ hO_fin.mem_toFinset.mpr ?_⟩
    obtain ⟨z, hzO', hzW⟩ := hb
    exact ⟨z, hzW, hO'O hzO'⟩
  let S_fun (z : M) : ℝ := ∑ᶠ b : β, ψMap b z
  have hS_smooth : ContMDiff I 𝓘(ℝ, ℝ) ∞ S_fun := by
    intro z₀
    obtain ⟨O, hO_open, hz₀O, F, hF⟩ := hnhds_fin z₀
    have heq : EqOn S_fun (fun z ↦ ∑ b ∈ F, ψMap b z) O := by
      intro z hz
      refine finsum_eq_sum_of_support_subset _ fun b hb ↦ ?_
      have hzb : z ∈ W b := hψ_supp b (Function.mem_support.mpr hb)
      exact hF b ⟨z, hz, hzb⟩
    have hsum_sm : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun z ↦ ∑ b ∈ F, ψMap b z) O := by
      clear heq hF
      induction F using Finset.induction_on with
      | empty => simpa using contMDiffOn_const
      | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (ψMap a).contMDiff.contMDiffOn.add ih
    exact (hsum_sm.congr heq).contMDiffAt (hO_open.mem_nhds hz₀O)
  let SMap : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯ := ⟨S_fun, hS_smooth⟩
  have hS_pos (z : M) : 1 ≤ SMap z := by
    obtain ⟨b₀, hb₀⟩ := mem_iUnion.mp (hV_cov (mem_univ z))
    have hfin_z : (Function.support fun b : β ↦ ψMap b z).Finite := by
      refine (hW_lf.point_finite z).subset fun b hb ↦ ?_
      exact hψ_supp b (Function.mem_support.mpr hb)
    exact (hψ_ge_one b₀ hb₀).trans
      (single_le_finsum b₀ hfin_z fun b ↦ hψ_nonneg b z)
  let φMap (b : β) : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯ :=
    ⟨fun z ↦ ψMap b z / SMap z,
      (contDiffOn_fst.div contDiffOn_snd fun _ h ↦ h).contMDiffOn.comp_contMDiff
        ((ψMap b).contMDiff.prodMk_space SMap.contMDiff) fun z ↦
          show (ψMap b z, SMap z) ∈ {p : ℝ × ℝ | p.2 ≠ 0} from
            (zero_lt_one.trans_le (hS_pos z)).ne'⟩
  have hφ_nonneg (b : β) (z : M) : 0 ≤ φMap b z :=
    div_nonneg (hψ_nonneg b z) (zero_le_one.trans (hS_pos z))
  have hφ_supp_eq (b : β) :
      Function.support (φMap b : M → ℝ) = Function.support (ψMap b : M → ℝ) := by
    ext z
    simp only [Function.mem_support, φMap, ne_eq]
    have hS0 : SMap z ≠ 0 := (zero_lt_one.trans_le (hS_pos z)).ne'
    change (ψMap b z / SMap z ≠ 0) ↔ (ψMap b z ≠ 0)
    exact ⟨fun h h0 ↦ h (by simp [h0]), fun h h0 ↦ h (by simpa [hS0] using h0)⟩
  have hφ_tsupp (b : β) : tsupport (φMap b : M → ℝ) ⊆ W b := by
    rw [tsupport, hφ_supp_eq b]
    exact hψ_tsupp b
  have hφ_sum (z : M) : ∑ᶠ b : β, φMap b z = 1 := by
    obtain ⟨O, _, hzO, F, hF⟩ := hnhds_fin z
    have hsupp_sub : (Function.support fun b : β ↦ φMap b z) ⊆ F := fun b hb ↦ by
      have hne : φMap b z ≠ 0 := Function.mem_support.mp hb
      have hzW : z ∈ W b := hψ_supp b (hφ_supp_eq b ▸ Function.mem_support.mpr hne)
      exact hF b ⟨z, hzO, hzW⟩
    have hsupp_sub' : (Function.support fun b : β ↦ ψMap b z) ⊆ F := fun b hb ↦ by
      have hne : ψMap b z ≠ 0 := Function.mem_support.mp hb
      have hzW : z ∈ W b := hψ_supp b (Function.mem_support.mpr hne)
      exact hF b ⟨z, hzO, hzW⟩
    rw [finsum_eq_sum_of_support_subset _ hsupp_sub]
    change (∑ b ∈ F, ψMap b z / SMap z) = 1
    rw [← Finset.sum_div, ← finsum_eq_sum_of_support_subset _ hsupp_sub']
    exact div_self (zero_lt_one.trans_le (hS_pos z)).ne'
  -- Aggregate by index `α : ι`
  let ρ_fun (α : ι) (z : M) : ℝ := ∑ᶠ b : β, if α₁ b = α then φMap b z else 0
  have hρ_smooth (α : ι) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (ρ_fun α) := by
    intro z₀
    obtain ⟨O, hO_open, hz₀O, F, hF⟩ := hnhds_fin z₀
    have heq : EqOn (ρ_fun α) (fun z ↦ ∑ b ∈ F, if α₁ b = α then φMap b z else 0) O := by
      intro z hz
      refine finsum_eq_sum_of_support_subset _ fun b hb ↦ ?_
      rw [Function.mem_support] at hb
      split_ifs at hb with hαb
      · have hzW : z ∈ W b := hψ_supp b (hφ_supp_eq b ▸ Function.mem_support.mpr hb)
        exact hF b ⟨z, hz, hzW⟩
      · exact False.elim (hb rfl)
    have hsum_sm : ContMDiffOn I 𝓘(ℝ, ℝ) ∞
        (fun z ↦ ∑ b ∈ F, if α₁ b = α then φMap b z else 0) O := by
      clear heq hF
      induction F using Finset.induction_on with
      | empty => simpa using contMDiffOn_const
      | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        by_cases hαa : α₁ a = α
        · simp only [hαa, ↓reduceIte]; exact (φMap a).contMDiff.contMDiffOn.add ih
        · simp only [hαa, ↓reduceIte]; exact contMDiffOn_const.add ih
    exact (hsum_sm.congr heq).contMDiffAt (hO_open.mem_nhds hz₀O)
  let ρMap (α : ι) : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯ := ⟨ρ_fun α, hρ_smooth α⟩
  have hρ_nonneg (α : ι) (z : M) : 0 ≤ ρMap α z := by
    refine finsum_nonneg fun b ↦ ?_
    split_ifs
    · exact hφ_nonneg b z
    · exact le_rfl
  have hρ_sum_eq (z : M) : ∑ᶠ α : ι, ρMap α z = 1 := by
    obtain ⟨O, _, hzO, F, hF⟩ := hnhds_fin z
    let G : Finset ι := F.image α₁
    have hsupp_α : (Function.support fun α : ι ↦ ρMap α z) ⊆ G := by
      intro α hαz
      rw [Function.mem_support] at hαz
      change (∑ᶠ b : β, if α₁ b = α then φMap b z else 0) ≠ 0 at hαz
      obtain ⟨b, hb⟩ := not_forall.mp fun hall ↦ hαz (finsum_eq_zero_of_forall_eq_zero hall)
      split_ifs at hb with hαb
      · have hzW : z ∈ W b := hψ_supp b (hφ_supp_eq b ▸ Function.mem_support.mpr hb)
        exact Finset.mem_image.mpr ⟨b, hF b ⟨z, hzO, hzW⟩, hαb⟩
      · exact False.elim (hb rfl)
    rw [finsum_eq_sum_of_support_subset _ hsupp_α]
    have hterm (α : ι) : ρMap α z = ∑ b ∈ F, if α₁ b = α then φMap b z else 0 := by
      refine finsum_eq_sum_of_support_subset _ fun b hb ↦ ?_
      rw [Function.mem_support] at hb
      split_ifs at hb with hαb
      · have hzW : z ∈ W b := hψ_supp b (hφ_supp_eq b ▸ Function.mem_support.mpr hb)
        exact hF b ⟨z, hzO, hzW⟩
      · exact False.elim (hb rfl)
    simp_rw [hterm]
    rw [Finset.sum_comm]
    have hsum_F : (∑ b ∈ F, ∑ α ∈ G, if α₁ b = α then φMap b z else 0) = ∑ b ∈ F, φMap b z := by
      refine Finset.sum_congr rfl fun b hb ↦ ?_
      simp_rw [eq_comm (a := α₁ b)]
      rw [Finset.sum_ite_eq']
      simp only [Finset.mem_image.mpr ⟨b, hb, rfl⟩, ↓reduceIte, G]
    rw [hsum_F, ← hφ_sum z]
    refine (finsum_eq_sum_of_support_subset _ fun b hb ↦ ?_).symm
    have hne : φMap b z ≠ 0 := Function.mem_support.mp hb
    have hzW : z ∈ W b := hψ_supp b (hφ_supp_eq b ▸ Function.mem_support.mpr hne)
    exact hF b ⟨z, hzO, hzW⟩
  have hρ_lf : LocallyFinite fun α : ι ↦ Function.support (ρMap α : M → ℝ) := by
    intro z₀
    obtain ⟨O, hO_open, hz₀O, F, hF⟩ := hnhds_fin z₀
    refine ⟨O, hO_open.mem_nhds hz₀O, (F.image α₁).finite_toSet.subset fun α hα ↦ ?_⟩
    obtain ⟨z, hzsupp, hzO⟩ := hα
    have hzne : (∑ᶠ b : β, if α₁ b = α then φMap b z else 0) ≠ 0 := Function.mem_support.mp hzsupp
    obtain ⟨b, hb⟩ := not_forall.mp fun hall ↦ hzne (finsum_eq_zero_of_forall_eq_zero hall)
    split_ifs at hb with hαb
    · have hzW : z ∈ W b := hψ_supp b (hφ_supp_eq b ▸ Function.mem_support.mpr hb)
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨b, hF b ⟨z, hzO, hzW⟩, hαb⟩)
    · exact False.elim (hb rfl)
  have hρ_sub : ∀ α : ι, tsupport (ρMap α : M → ℝ) ⊆ U α := by
    intro α
    have hsupp_sub : Function.support (ρMap α : M → ℝ) ⊆
        ⋃ b : {b : β // α₁ b = α}, closure (W b.1) := by
      intro z hz
      have hzne : (∑ᶠ b : β, if α₁ b = α then φMap b z else 0) ≠ 0 := Function.mem_support.mp hz
      obtain ⟨b, hb⟩ := not_forall.mp fun hall ↦ hzne (finsum_eq_zero_of_forall_eq_zero hall)
      split_ifs at hb with hαb
      · exact mem_iUnion.mpr
          ⟨⟨b, hαb⟩, subset_closure (hφ_tsupp b (subset_closure (Function.mem_support.mpr hb)))⟩
      · exact False.elim (hb rfl)
    have hWcl_lf : LocallyFinite fun b : {b : β // α₁ b = α} ↦ closure (W b.1) :=
      (hW_lf.closure).comp_injective Subtype.val_injective
    have hclosed : IsClosed (⋃ b : {b : β // α₁ b = α}, closure (W b.1)) :=
      hWcl_lf.isClosed_iUnion fun _ ↦ isClosed_closure
    refine (closure_minimal hsupp_sub hclosed).trans ?_
    exact iUnion_subset fun b ↦ by simpa only [b.2] using hW_sub_U b.1
  refine ⟨{
    toFun := ρMap
    locallyFinite' := hρ_lf
    nonneg' := hρ_nonneg
    sum_eq_one' := fun x _ ↦ hρ_sum_eq x
    sum_le_one' := fun x ↦ (hρ_sum_eq x).le }, hρ_sub⟩

end ParacompactPartitionOfUnity

/-! ### 2. Existence of Smooth Hermitian Bundle Metrics -/

section HermitianMetricExistence

private theorem isVonNBounded_of_posDef_bilin {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (B : F →L[ℝ] F →L[ℝ] ℝ) (hB : ∀ v : F, v ≠ 0 → 0 < B v v) :
    Bornology.IsVonNBounded ℝ {v : F | B v v < 1} := by
  by_cases hF : Subsingleton F
  · have hsub : {v : F | B v v < 1} ⊆ ({0} : Set F) := fun v _ ↦ Subsingleton.elim v 0
    exact (NormedSpace.isVonNBounded_iff ℝ).mpr
      ((Bornology.isBounded_singleton (x := (0 : F))).subset hsub)
  have hnt : Nontrivial F := not_subsingleton_iff_nontrivial.mp hF
  have hS_ne : (Metric.sphere (0 : F) 1).Nonempty :=
    NormedSpace.sphere_nonempty.mpr zero_le_one
  have hS_comp : IsCompact (Metric.sphere (0 : F) 1) := isCompact_sphere (0 : F) 1
  have hB_cont : Continuous fun v : F ↦ B v v :=
    ContinuousLinearMap.continuous₂ B |>.comp (continuous_id.prodMk continuous_id)
  obtain ⟨w, hwS, hw_min⟩ := hS_comp.exists_isMinOn hS_ne hB_cont.continuousOn
  have hw_ne : w ≠ 0 := by
    intro h0; simp only [Metric.mem_sphere, dist_zero_right, h0, norm_zero] at hwS; norm_num at hwS
  have hc_pos : 0 < B w w := hB w hw_ne
  have hquad (v : F) : B w w * ‖v‖ ^ 2 ≤ B v v := by
    by_cases hv : v = 0
    · simp [hv]
    · have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hu : (‖v‖⁻¹ • v) ∈ Metric.sphere (0 : F) 1 := by
        simp [norm_smul, inv_mul_cancel₀ hnv.ne']
      have hle : B w w ≤ B (‖v‖⁻¹ • v) (‖v‖⁻¹ • v) := hw_min hu
      have hle' : B w w ≤ ‖v‖⁻¹ * (‖v‖⁻¹ * B v v) := by
        simpa only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] using hle
      have hmul := mul_le_mul_of_nonneg_right hle' (sq_nonneg ‖v‖)
      calc B w w * ‖v‖ ^ 2 ≤ (‖v‖⁻¹ * (‖v‖⁻¹ * B v v)) * ‖v‖ ^ 2 := hmul
        _ = B v v := by field_simp [hnv.ne']
  obtain ⟨R, hR⟩ : ∃ R : ℝ, 0 < R ∧ (B w w)⁻¹ < R ^ 2 := by
    refine ⟨max 1 ((B w w)⁻¹ + 1), by positivity, ?_⟩
    have h1 : (B w w)⁻¹ < max 1 ((B w w)⁻¹ + 1) := lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
    have h2 : 1 ≤ max 1 ((B w w)⁻¹ + 1) := le_max_left _ _
    nlinarith
  have hball : {v : F | B v v < 1} ⊆ Metric.ball (0 : F) R := by
    intro v hv
    rw [Metric.mem_ball, dist_zero_right]
    have hsq : ‖v‖ ^ 2 < R ^ 2 := by
      have h1 : B w w * ‖v‖ ^ 2 < 1 := (hquad v).trans_lt hv
      have h2 : ‖v‖ ^ 2 < (B w w)⁻¹ := by
        rw [← mul_one (B w w)⁻¹, lt_inv_mul_iff₀ hc_pos]
        exact h1
      exact h2.trans hR.2
    nlinarith [norm_nonneg v, hR.1]
  exact (NormedSpace.isVonNBounded_ball ℝ F R).subset hball

/-- **Existence of a smooth Hermitian metric on a holomorphic vector bundle**: let `M` be a
paracompact Hausdorff complex manifold without boundary modelled on a finite-dimensional complex
normed space `E`, and let `V → M` be a finite-rank holomorphic vector bundle with complex model
fiber `F`. Then `V` admits a smooth `i`-invariant Riemannian bundle metric `h` on its underlying
real vector bundle (equivalently, a smooth Hermitian metric via
`⟨u, w⟩_h = h_x(u, w) + i · h_x(i u, w)`). -/
theorem exists_hermitianMetric_of_paracompact
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    [T2Space M] [ParacompactSpace M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)] [∀ x, Module ℝ (V x)]
    [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, TopologicalSpace (V x)]
    [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
    [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V] [VectorBundle ℂ F V]
    [ContMDiffVectorBundle ∞ F V 𝓘(ℂ, E)] :
    ∃ h : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V,
      ∀ (x : M) (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w := by
  classical
  let _ : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  let _ : FiniteDimensional ℝ F := FiniteDimensional.trans ℝ ℂ F
  let _ : IsManifold 𝓘(ℝ, E) ∞ M := IsManifold.restrictScalars ℝ ‹_›
  let _ : ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E) := by
    refine ⟨fun e e' he he' ↦ ?_⟩
    have hℂ : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, F →L[ℂ] F) ∞
        (fun b ↦ (e.coordChangeL ℂ e' b : F →L[ℂ] F)) (e.baseSet ∩ e'.baseSet) :=
      ContMDiffVectorBundle.contMDiffOn_coordChangeL (IB := 𝓘(ℂ, E)) (n := ∞) e e'
    have hℝ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, F →L[ℂ] F) ∞
        (fun b ↦ (e.coordChangeL ℂ e' b : F →L[ℂ] F)) (e.baseSet ∩ e'.baseSet) := by
      simpa using hℂ.restrictScalars ℝ
    let R : (F →L[ℂ] F) →L[ℝ] (F →L[ℝ] F) := LinearMap.mkContinuous
      { toFun := fun L : F →L[ℂ] F ↦ L.restrictScalars ℝ
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl } 1
      fun L ↦ by
        rw [one_mul]; exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg L) L.le_opNorm
    refine (R.contMDiff.comp_contMDiffOn hℝ).congr fun b hb ↦ ?_
    ext v
    change (e.coordChangeL ℝ e' b) v = (e.coordChangeL ℂ e' b) v
    rw [Trivialization.coordChangeL_apply e e' hb, Trivialization.coordChangeL_apply e e' hb]
  -- Standard Hermitian inner product on the finite-dimensional complex fiber `F`
  let r := Module.finrank ℂ F
  let bF := Module.finBasis ℂ F
  let bEuc := EuclideanSpace.basisFun (Fin r) ℂ
  let eF_lin : F ≃ₗ[ℂ] EuclideanSpace ℂ (Fin r) := bF.equiv bEuc.toBasis (Equiv.refl (Fin r))
  let eF : F ≃L[ℂ] EuclideanSpace ℂ (Fin r) :=
    { eF_lin with
      continuous_toFun := eF_lin.toLinearMap.continuous_of_finiteDimensional
      continuous_invFun := eF_lin.symm.toLinearMap.continuous_of_finiteDimensional }
  have heF_smul (c : ℝ) (u : F) : eF (c • u) = (c : ℂ) • eF u := by
    rw [← algebraMap_smul ℂ c u, eF.map_smul, Complex.coe_algebraMap]
  let gF : F →L[ℝ] F →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      (LinearMap.toContinuousLinearMap.toLinearMap.comp
        (LinearMap.mk₂ ℝ (fun u w ↦ (inner ℂ (eF u) (eF w)).re)
          (fun _ _ _ ↦ by simp [inner_add_left])
          (fun c u w ↦ by
            rw [heF_smul, inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul]
            rfl)
          (fun _ _ _ ↦ by simp [inner_add_right])
          (fun c u w ↦ by
            rw [heF_smul, inner_smul_right, Complex.re_ofReal_mul]
            rfl)))
  have hgF_apply (u w : F) : gF u w = (inner ℂ (eF u) (eF w)).re := rfl
  have hgF_symm (u w : F) : gF u w = gF w u := by
    rw [hgF_apply, hgF_apply, ← inner_conj_symm (eF u) (eF w), Complex.conj_re]
  have hgF_pos (u : F) (hu : u ≠ 0) : 0 < gF u u := by
    rw [hgF_apply, ← RCLike.re_to_complex, ← InnerProductSpace.norm_sq_eq_re_inner]
    exact sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦ hu (eF.injective (h0.trans (map_zero _).symm)))
  have hgF_I (u w : F) : gF (Complex.I • u) (Complex.I • w) = gF u w := by
    simp [hgF_apply, inner_smul_left, inner_smul_right]
  -- Open cover by local holomorphic bundle trivializations and paracompact partition of unity
  let U : M → Set M := fun α ↦ (trivializationAt F V α).baseSet
  have hU_open : ∀ α : M, IsOpen (U α) := fun α ↦ (trivializationAt F V α).open_baseSet
  have hU_cov : Set.univ ⊆ ⋃ α : M, U α := fun x _ ↦
    mem_iUnion.mpr ⟨x, mem_baseSet_trivializationAt F V x⟩
  obtain ⟨ρ, hρ_sub⟩ :=
    exists_smoothPartitionOfUnity_isSubordinate_of_paracompact (I := 𝓘(ℝ, E)) hU_open hU_cov
  -- Pull back `gF` on each trivialization domain
  let gLoc (α x : M) : V x →L[ℝ] V x →L[ℝ] ℝ :=
    if hx : x ∈ U α then
      let f : V x →L[ℝ] F := ((trivializationAt F V α).continuousLinearMapAt ℂ x).restrictScalars ℝ
      let e : V x ≃L[ℝ] F := (trivializationAt F V α).continuousLinearEquivAt ℝ x hx
      let _ : T2Space (V x) := e.toHomeomorph.isEmbedding.t2Space
      let _ : FiniteDimensional ℝ (V x) := e.toLinearEquiv.symm.finiteDimensional
      let L : V x →ₗ[ℝ] V x →L[ℝ] ℝ :=
        { toFun := fun u ↦ (gF (f u)).comp f
          map_add' := fun u₁ u₂ ↦ by ext w; simp
          map_smul' := fun c u ↦ by ext w; simp }
      ⟨L, L.continuous_of_finiteDimensional⟩
    else 0
  have hgLoc_apply (α x : M) (hx : x ∈ U α) (u w : V x) :
      gLoc α x u w = gF ((trivializationAt F V α).continuousLinearMapAt ℂ x u)
        ((trivializationAt F V α).continuousLinearMapAt ℂ x w) := by
    dsimp only [gLoc]
    split_ifs
    rfl
  have hgLoc_symm (α x : M) (u w : V x) : gLoc α x u w = gLoc α x w u := by
    by_cases hx : x ∈ U α
    · simp only [hgLoc_apply α x hx, hgF_symm]
    · simp [gLoc, hx]
  have hgLoc_I (α x : M) (u w : V x) :
      gLoc α x (Complex.I • u) (Complex.I • w) = gLoc α x u w := by
    by_cases hx : x ∈ U α
    · simp only [hgLoc_apply α x hx, map_smul, hgF_I]
    · simp [gLoc, hx]
  have hgLoc_nonneg (α x : M) (u : V x) : 0 ≤ gLoc α x u u := by
    by_cases hx : x ∈ U α
    · rw [hgLoc_apply α x hx]
      by_cases h0 : (trivializationAt F V α).continuousLinearMapAt ℂ x u = 0
      · simp [h0]
      · exact (hgF_pos _ h0).le
    · simp [gLoc, hx]
  let hInner (x : M) : V x →L[ℝ] V x →L[ℝ] ℝ := ∑ᶠ α : M, ρ α x • gLoc α x
  have hInner_apply (x : M) (u w : V x) :
      hInner x u w = ∑ᶠ α : M, ρ α x * gLoc α x u w := by
    have hfin : (Function.support fun α : M ↦ ρ α x • gLoc α x).Finite :=
      (ρ.locallyFinite.point_finite x).subset fun α hα ↦ by
        simp only [Set.mem_ofPred_eq, Function.mem_support, ne_eq]
        intro h0
        exact Function.mem_support.mp hα (by rw [h0, zero_smul])
    have hsub' : (Function.support fun α : M ↦ ρ α x * gLoc α x u w) ⊆ hfin.toFinset := by
      intro α hα
      rw [Finset.mem_coe, hfin.mem_toFinset, Function.mem_support]
      intro h0
      apply Function.mem_support.mp hα
      have := congrArg (fun L : V x →L[ℝ] V x →L[ℝ] ℝ ↦ L u w) h0
      simpa only [smul_apply, smul_eq_mul, zero_apply] using this
    dsimp only [hInner]
    rw [finsum_eq_sum_of_support_subset _ hfin.coe_toFinset.ge,
      finsum_eq_sum_of_support_subset _ hsub']
    simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]
  have h_fin_nhds (x₀ : M) : ∃ O : Set M, IsOpen O ∧ x₀ ∈ O ∧
      ∃ S : Finset M, ∀ α ∉ S, ∀ y ∈ O, ρ α y = 0 := by
    obtain ⟨O, hOx₀, hO_fin⟩ := ρ.locallyFinite.closure x₀
    obtain ⟨O', hO'O, hO'open, hx₀O'⟩ := mem_nhds_iff.mp hOx₀
    refine ⟨O', hO'open, hx₀O', hO_fin.toFinset, fun α hα y hy ↦ ?_⟩
    by_contra hne
    have hmem : α ∈ {i | (closure (Function.support (ρ i : M → ℝ)) ∩ O).Nonempty} :=
      ⟨y, subset_closure (Function.mem_support.mpr hne), hO'O hy⟩
    exact hα (hO_fin.mem_toFinset.mpr hmem)
  have hInner_eq_sum (x₀ : M) : ∃ O' : Set M, IsOpen O' ∧ x₀ ∈ O' ∧
      ∃ S₀ : Finset M, (∀ α ∈ S₀, O' ⊆ U α) ∧
        ∀ y ∈ O', hInner y = ∑ α ∈ S₀, ρ α y • gLoc α y := by
    obtain ⟨O, hO_open, hx₀O, S, hS⟩ := h_fin_nhds x₀
    let S₀ : Finset M := S.filter fun α ↦ x₀ ∈ tsupport (ρ α : M → ℝ)
    let S₁ : Finset M := S.filter fun α ↦ x₀ ∉ tsupport (ρ α : M → ℝ)
    let O' : Set M := (O ∩ ⋂ α ∈ S₀, U α) \ ⋃ α ∈ S₁, tsupport (ρ α : M → ℝ)
    have hO'_open : IsOpen O' :=
      (hO_open.inter (isOpen_biInter_finset fun α _ ↦ hU_open α)).sdiff
        (isClosed_biUnion_finset fun α _ ↦ isClosed_tsupport _)
    have hx₀O' : x₀ ∈ O' := by
      refine ⟨⟨hx₀O, mem_iInter₂.mpr fun α hα ↦ ?_⟩, ?_⟩
      · exact hρ_sub α (Finset.mem_filter.mp hα).2
      · simp only [mem_iUnion, exists_prop, not_exists, not_and]
        intro α hα
        exact (Finset.mem_filter.mp hα).2
    refine ⟨O', hO'_open, hx₀O', S₀, fun α hα y hy ↦ mem_iInter₂.mp hy.1.2 α hα, fun y hy ↦ ?_⟩
    have hsupp : (Function.support fun α : M ↦ ρ α y • gLoc α y) ⊆ S₀ := by
      intro α hα
      rw [Function.mem_support] at hα
      have hρ_ne : ρ α y ≠ 0 := by
        intro h0; apply hα; simp [h0]
      have hαS : α ∈ S := by
        by_contra hnot
        exact hρ_ne (hS α hnot y hy.1.1)
      refine Finset.mem_filter.mpr ⟨hαS, ?_⟩
      by_contra hnot_supp
      have hαS₁ : α ∈ S₁ := Finset.mem_filter.mpr ⟨hαS, hnot_supp⟩
      have hy_not : y ∉ tsupport (ρ α : M → ℝ) := fun hmem ↦
        hy.2 (mem_iUnion₂.mpr ⟨α, hαS₁, hmem⟩)
      exact hρ_ne (image_eq_zero_of_notMem_tsupport hy_not)
    exact finsum_eq_sum_of_support_subset _ hsupp
  have hInner_symm (x : M) (u w : V x) : hInner x u w = hInner x w u := by
    rw [hInner_apply, hInner_apply]
    refine finsum_congr fun α ↦ ?_
    rw [hgLoc_symm]
  have hInner_pos (x : M) (u : V x) (hu : u ≠ 0) : 0 < hInner x u u := by
    rw [hInner_apply]
    obtain ⟨α₀, hα₀⟩ := ρ.exists_pos_of_mem (mem_univ x)
    have hxU : x ∈ U α₀ := hρ_sub α₀ (subset_closure (Function.mem_support.mpr hα₀.ne'))
    have hinj : (trivializationAt F V α₀).continuousLinearMapAt ℂ x u ≠ 0 := by
      intro h0
      have heq : (trivializationAt F V α₀).linearEquivAt ℂ x hxU u = 0 := by
        simpa only [Trivialization.linearEquivAt_apply,
          ← Trivialization.continuousLinearMapAt_apply_of_mem ℂ _ hxU] using h0
      exact hu (((trivializationAt F V α₀).linearEquivAt ℂ x hxU).injective
        (heq.trans (map_zero _).symm))
    have hterm_pos : 0 < ρ α₀ x * gLoc α₀ x u u := by
      rw [hgLoc_apply α₀ x hxU]
      exact mul_pos hα₀ (hgF_pos _ hinj)
    have hfin : (Function.support fun α : M ↦ ρ α x * gLoc α x u u).Finite :=
      (ρ.locallyFinite.point_finite x).subset fun α hα ↦ by
        intro h0; apply hα; simp [h0]
    exact hterm_pos.trans_le (single_le_finsum α₀ hfin fun α ↦
      mul_nonneg (ρ.nonneg α x) (hgLoc_nonneg α x u))
  have hInner_I (x : M) (u w : V x) :
      hInner x (Complex.I • u) (Complex.I • w) = hInner x u w := by
    rw [hInner_apply, hInner_apply]
    refine finsum_congr fun α ↦ ?_
    rw [hgLoc_I]
  have hgLoc_smooth (α : M) :
      ContMDiffOn 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) ∞
        (fun y ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ) y (gLoc α y)) (U α) := by
    refine TauCeti.Manifold.contMDiffOn_hom_of_forall_contMDiff
      (V := V) (W := fun y ↦ V y →L[ℝ] ℝ) (G := F →L[ℝ] ℝ) le_rfl fun s hs ↦ ?_
    refine TauCeti.Manifold.contMDiffOn_hom_of_forall_contMDiff
      (V := V) (W := Trivial M ℝ) (G := ℝ) le_rfl fun t ht ↦ ?_
    have hs_on : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, F) ∞
        (fun y ↦ (trivializationAt F V α ⟨y, s y⟩).2) (U α) :=
      ((trivializationAt F V α).contMDiffOn_section_baseSet_iff (IB := 𝓘(ℝ, E))).mp
        ((show ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) ∞ (T% s) from hs).contMDiffOn)
    have ht_on : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, F) ∞
        (fun y ↦ (trivializationAt F V α ⟨y, t y⟩).2) (U α) :=
      ((trivializationAt F V α).contMDiffOn_section_baseSet_iff (IB := 𝓘(ℝ, E))).mp
        ((show ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) ∞ (T% t) from ht).contMDiffOn)
    have hgF_on : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞
        (fun y ↦ gF (trivializationAt F V α ⟨y, s y⟩).2 (trivializationAt F V α ⟨y, t y⟩).2)
        (U α) :=
      (gF.contDiff.contMDiff.comp_contMDiffOn hs_on).clm_apply ht_on
    have hgF_eq : EqOn (fun y ↦ gLoc α y (s y) (t y))
        (fun y ↦ gF (trivializationAt F V α ⟨y, s y⟩).2 (trivializationAt F V α ⟨y, t y⟩).2)
        (U α) := by
      intro y hy
      dsimp only
      rw [hgLoc_apply α y hy, Trivialization.continuousLinearMapAt_apply_of_mem ℂ _ hy,
        Trivialization.continuousLinearMapAt_apply_of_mem ℂ _ hy]
    have hgF_on' := hgF_on.congr hgF_eq
    intro y hy
    rw [contMDiffWithinAt_section_iff]
    exact (hgF_on' y hy).congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ by simp [Trivial.trivialization_apply])
      (by simp [Trivial.trivialization_apply])
  have hInner_smooth :
      ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) ∞
        (fun y ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ) y (hInner y)) := by
    intro x₀
    obtain ⟨O', hO'_open, hx₀O', S₀, hS₀_sub, hsum⟩ := hInner_eq_sum x₀
    have hsum_sm : ContMDiffOn 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) ∞
        (fun y ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ) y (∑ α ∈ S₀, ρ α y • gLoc α y)) O' := by
      have hterm (α : M) (hα : α ∈ S₀) :
          ContMDiffOn 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) ∞
            (fun y ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ) y (ρ α y • gLoc α y)) O' :=
        (ρ α).contMDiff.contMDiffOn.smul_section ((hgLoc_smooth α).mono (hS₀_sub α hα))
      clear hsum
      induction S₀ using Finset.induction_on with
      | empty =>
        intro x _
        rw [contMDiffWithinAt_section_iff]
        convert contMDiffWithinAt_const (c := (0 : F →L[ℝ] F →L[ℝ] ℝ))
        simp [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates]
      | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (hterm a (Finset.mem_insert_self a s)).add_section
          (ih (fun α hα ↦ hS₀_sub α (Finset.mem_insert_of_mem hα))
            (fun α hα ↦ hterm α (Finset.mem_insert_of_mem hα)))
    have hcongr : EqOn (fun y ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ) y (hInner y))
        (fun y ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ) y (∑ α ∈ S₀, ρ α y • gLoc α y)) O' :=
      fun y hy ↦ congrArg (TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ) y) (hsum y hy)
    exact (hsum_sm.congr hcongr).contMDiffAt (hO'_open.mem_nhds hx₀O')
  have hInner_vonN (b : M) :
      Bornology.IsVonNBounded ℝ {v : V b | hInner b v v < 1} := by
    let e : V b ≃L[ℝ] F :=
      (trivializationAt F V b).continuousLinearEquivAt ℝ b (mem_baseSet_trivializationAt F V b)
    let L_F : F →ₗ[ℝ] F →L[ℝ] ℝ :=
      { toFun := fun w ↦ (hInner b (e.symm w)).comp (e.symm : F →L[ℝ] V b)
        map_add' := fun w₁ w₂ ↦ by ext v; simp
        map_smul' := fun c w ↦ by ext v; simp }
    let B_F : F →L[ℝ] F →L[ℝ] ℝ := ⟨L_F, L_F.continuous_of_finiteDimensional⟩
    have hB_F_apply (w₁ w₂ : F) : B_F w₁ w₂ = hInner b (e.symm w₁) (e.symm w₂) := rfl
    have hB_F_pos : ∀ w : F, w ≠ 0 → 0 < B_F w w := fun w hw ↦ by
      rw [hB_F_apply]
      exact hInner_pos b (e.symm w) fun h0 ↦ hw (e.symm.injective (h0.trans (map_zero _).symm))
    have hbd : Bornology.IsVonNBounded ℝ {w : F | B_F w w < 1} :=
      isVonNBounded_of_posDef_bilin B_F hB_F_pos
    have himg : (e.symm : F →L[ℝ] V b) '' {w : F | B_F w w < 1} =
        {v : V b | hInner b v v < 1} := by
      ext v
      simp only [Set.mem_image, Set.mem_ofPred_eq, ContinuousLinearEquiv.coe_coe]
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact hw
      · intro hv
        refine ⟨e v, ?_, e.symm_apply_apply v⟩
        rw [hB_F_apply, ContinuousLinearEquiv.symm_apply_apply]
        exact hv
    rw [← himg]
    exact hbd.image (e.symm : F →L[ℝ] V b)
  refine ⟨⟨hInner, hInner_symm, hInner_pos, hInner_vonN, hInner_smooth⟩, hInner_I⟩

end HermitianMetricExistence

end PaperLib.HermitianManifold
