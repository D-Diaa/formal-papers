/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.Riemannian.FoliationLeaf
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import TauCeti.Geometry.Manifold.Foliation.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.Order.SupIndep
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.Distribution.FlatChart
import TauCeti.Geometry.Manifold.Foliation.Horizontal
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Injective
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.MFDeriv.Opens
import TauCeti.LinearAlgebra.Dimension.DirectSum
import TauCeti.Order.SupIndep

/-!
# Simultaneous Frobenius Product Charts and Leafwise Optimization Witnesses

Simultaneous local Frobenius product charts for a finite family of foliations whose distributions
split the tangent bundle with involutive complements, together with the coordinate-slice to
Frobenius-leaf local maximum equivalence and concrete `EuclideanSpace ℝ (Fin 2)` witnesses.

## Main declarations

- `Riemannian.exists_productChart_of_compl_involutive`: simultaneous Frobenius local product
  diffeomorphism flattening every player distribution onto its coordinate factor.
- `Riemannian.exists_nhds_slice_lt_iff_foliationLeaf`: equivalence between strict local maxima
  along the `i`-th coordinate slice of a simultaneous product chart and strict local maxima on
  the intrinsic leaf `Riemannian.FoliationLeaf (F i) x₀`.
- `Riemannian.strict_leaf_local_max_saddle_witness`,
  `Riemannian.not_strict_leaf_local_max_convex_witness`: concrete positive and sharpness witnesses
  on `EuclideanSpace ℝ (Fin 2)`.
-/

public noncomputable section

open Bundle Function Filter Manifold Metric Module Set TopologicalSpace Topology VectorField
open scoped ContDiff InnerProductSpace Manifold Topology

namespace Riemannian

section ProductCharts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- **Simultaneous Frobenius local product chart**: a finite family of smooth foliations `F i`
whose distributions split `T M = ⨁ i, (F i).distribution` with every complementary sum
`⨆ j ≠ i, (F j).distribution` involutive admits a smooth local product diffeomorphism `φ` onto
a product of connected open balls `V i` flattening every `(F i).distribution` onto the `i`-th
coordinate factor. -/
theorem exists_productChart_of_compl_involutive
    [FiniteDimensional ℝ E] [I.Boundaryless]
    {ι : Type*} [Fintype ι] {d : ι → ℕ}
    (F : ∀ i : ι, TauCeti.Foliation I ∞ M (d i))
    (hind : ∀ y : M, iSupIndep (fun i ↦ (F i).distribution y))
    (hspan : ∀ y : M, (⨆ i, (F i).distribution y) = ⊤)
    (hcompl : ∀ i : ι,
      TauCeti.IsInvolutiveDistribution I (fun y ↦ ⨆ j ≠ i, (F j).distribution y))
    (x₀ : M) :
    ∃ (U : Set M) (V : ∀ i : ι, Set (EuclideanSpace ℝ (Fin (d i))))
      (φ : PartialDiffeomorph I 𝓘(ℝ, ∀ i : ι, EuclideanSpace ℝ (Fin (d i))) M
        (∀ i : ι, EuclideanSpace ℝ (Fin (d i))) (⊤ : ℕ∞)),
      IsOpen U ∧ x₀ ∈ U ∧ (∀ i, IsOpen (V i) ∧ IsPreconnected (V i)) ∧
      φ.source = U ∧ φ.target = {z | ∀ i, z i ∈ V i} ∧
      ∀ y ∈ U, ∀ i : ι,
        ((F i).distribution y).map
          (mfderiv I 𝓘(ℝ, ∀ k, EuclideanSpace ℝ (Fin (d k))) φ y).toLinearMap =
          ({ carrier := {w : ∀ k, EuclideanSpace ℝ (Fin (d k)) | ∀ k ≠ i, w k = 0}
             zero_mem' := fun _ _ ↦ rfl
             add_mem' := fun ha hb k hk ↦ by simp [ha k hk, hb k hk]
             smul_mem' := fun c _ ha k hk ↦ by simp [ha k hk] } :
            Submodule ℝ (∀ k, EuclideanSpace ℝ (Fin (d k)))) := by
  classical
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  let K : ι → Π y : M, Submodule ℝ (TangentSpace I y) := fun i y ↦ ⨆ j ≠ i, (F j).distribution y
  let k_dim : ι → ℕ := fun i ↦ ∑ j ∈ Finset.univ.erase i, d j
  have hF_dim (j : ι) (y : M) : finrank ℝ ((F j).distribution y) = d j :=
    (F j).isContMDiffDistribution.finrank_eq y
  have hsum_dim : ∑ j : ι, d j = finrank ℝ E := by
    have := TauCeti.finrank_iSup_eq_sum_finrank_of_iSupIndep (hind x₀)
    rw [hspan x₀, finrank_top] at this
    simpa [hF_dim] using this.symm
  have hK_cmd (i : ι) : TauCeti.IsContMDiffDistribution I ∞ (k_dim i) (K i) := by
    rw [TauCeti.isContMDiffDistribution_iff]
    intro y₀
    choose U_f hU_open hy₀U X_f hX_f using fun j : ι ↦
      TauCeti.isContMDiffDistribution_iff.mp (F j).isContMDiffDistribution y₀
    let Idx := Σ j : {j : ι // j ≠ i}, Fin (d j.1)
    have hcard : Fintype.card Idx = k_dim i := by
      simp only [Idx, Fintype.card_sigma, Fintype.card_fin, k_dim]
      rw [← Finset.sum_coe_sort (Finset.univ.erase i)]
      exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun j ↦ by simp) _ _ fun _ ↦ rfl
    let e_i := (Fintype.equivFinOfCardEq hcard).symm
    let Y : Fin (k_dim i) → Π y : M, TangentSpace I y := fun a y ↦ X_f (e_i a).1.1 (e_i a).2 y
    refine ⟨⋂ j : ι, U_f j, isOpen_iInter_of_finite hU_open, mem_iInter.mpr hy₀U, Y,
      ⟨fun a ↦ ((hX_f (e_i a).1.1).contMDiffOn (e_i a).2).mono (iInter_subset _ _),
        fun {y} hy ↦ ?_, fun {y} hy ↦ ?_⟩⟩
    · refine (linearIndependent_equiv (R := ℝ) (M := TangentSpace I y)
          (f := fun p : Idx ↦ X_f p.1.1 p.2 y) e_i).mpr
        (Fintype.linearIndependent_iff.mpr fun (c : Idx → ℝ) hc a ↦ ?_)
      let w : ι → TangentSpace I y := fun j ↦
        if hj : j ≠ i then ∑ l : Fin (d j), c ⟨⟨j, hj⟩, l⟩ • X_f j l y else 0
      have hw_mem (j : ι) : w j ∈ (F j).distribution y := by
        dsimp only [w]; split_ifs with hj
        · refine Submodule.sum_mem _ fun l _ ↦ (F j).distribution y |>.smul_mem _ ?_
          rw [← (hX_f j).span_eq (mem_iInter.mp hy j)]
          exact Submodule.subset_span (mem_range_self l)
        · exact Submodule.zero_mem _
      have hw_sum : ∑ j : ι, w j = 0 := by
        have hs1 : ∑ j : ι, w j = ∑ j : {j : ι // j ≠ i},
            ∑ l : Fin (d j.1), c ⟨j, l⟩ • X_f j.1 l y := by
          rw [← (Equiv.sumCompl (fun j : ι ↦ j ≠ i)).sum_comp, Fintype.sum_sum_type]
          simp only [Equiv.sumCompl_apply_inl, Equiv.sumCompl_apply_inr]
          have hother : ∑ j : {j : ι // ¬j ≠ i}, w j.1 = 0 :=
            Finset.sum_eq_zero fun j _ ↦ by dsimp only [w]; simp [j.2]
          rw [hother, add_zero]
          exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [w]; simp [j.2]
        exact hs1.trans ((Fintype.sum_sigma _).symm.trans hc)
      let f₀ : Π₀ j, (F j).distribution y :=
        DFinsupp.equivFunOnFintype.symm fun j ↦ ⟨w j, hw_mem j⟩
      have hf_zero : f₀ = 0 := by
        apply (hind y).dfinsupp_lsum_injective
        rw [map_zero, DFinsupp.lsum_apply_apply, DFinsupp.sumAddHom_apply,
          DFinsupp.sum_eq_sum_fintype _ (fun _ ↦ rfl)]
        exact hw_sum
      have hsum_zero : ∑ l : Fin (d a.1.1), c ⟨a.1, l⟩ • X_f a.1.1 l y = 0 := by
        let g₀ : ∀ j, (F j).distribution y := fun j ↦ ⟨w j, hw_mem j⟩
        have h1 := congrArg (fun g : Π₀ j, (F j).distribution y ↦ (g a.1.1 : TangentSpace I y))
          hf_zero
        have hwa : f₀ a.1.1 = g₀ a.1.1 :=
          congrFun (DFinsupp.equivFunOnFintype.apply_symm_apply g₀) a.1.1
        rw [congrArg Subtype.val hwa, DFinsupp.zero_apply, ZeroMemClass.coe_zero] at h1
        dsimp only [g₀, w] at h1
        simpa [a.1.2] using h1
      exact Fintype.linearIndependent_iff.mp ((hX_f a.1.1).linearIndependent (mem_iInter.mp hy _))
        _ hsum_zero a.2
    · have hrg : range (Y · y) = ⋃ j : {j : ι // j ≠ i}, range (X_f j.1 · y) := by
        ext v; simp only [Y, mem_range, mem_iUnion]
        refine ⟨fun ⟨a, ha⟩ ↦ ⟨(e_i a).1, (e_i a).2, ha⟩, fun ⟨j, l, hl⟩ ↦ ?_⟩
        have he : ∀ p : Idx, p = ⟨j, l⟩ → X_f p.1.1 p.2 y = v := fun p hp ↦ hp ▸ hl
        exact ⟨e_i.symm ⟨j, l⟩, he _ (e_i.apply_symm_apply _)⟩
      rw [hrg, Submodule.span_iUnion]
      simp_rw [fun j : {j : ι // j ≠ i} ↦ (hX_f j.1).span_eq (mem_iInter.mp hy j.1)]
      exact (iSup_subtype' (p := fun j ↦ j ≠ i) (f := fun j _ ↦ (F j).distribution y)).symm
  choose Φ W hΦ_open hx₀Φ hW_dim hΦ_cmd hΦ_flat hΦ_inj using fun i : ι ↦
    TauCeti.IsInvolutiveDistribution.exists_flatChart_extend (m := (⊤ : ℕ∞)) (hm := le_top)
      (n := ∞) (hmn := by simp) (hcompl i) (hK_cmd i)
      (BoundarylessManifold.isInteriorPoint (I := I) (x := x₀))
  have hquot_dim (i : ι) : finrank ℝ (E ⧸ W i) = d i := by
    have hq := Submodule.finrank_quotient_add_finrank (W i)
    have hki : k_dim i + d i = finrank ℝ E := by
      rw [← hsum_dim, ← Finset.add_sum_erase Finset.univ d (Finset.mem_univ i)]
      exact Nat.add_comm _ _
    have hWi : finrank ℝ (W i) = k_dim i := hW_dim i
    omega
  let q : ∀ i : ι, E →L[ℝ] EuclideanSpace ℝ (Fin (d i)) := fun i ↦
    let _ : IsClosed (W i : Set E) := (W i).isClosed_of_finiteDimensional
    (LinearEquiv.ofFinrankEq (E ⧸ W i) (EuclideanSpace ℝ (Fin (d i)))
      (by simp [hquot_dim i])).toContinuousLinearEquiv.toContinuousLinearMap.comp (W i).mkQL
  have hq_ker (i : ι) (v : E) : q i v = 0 ↔ v ∈ W i := by
    dsimp only [q, ContinuousLinearMap.comp_apply]
    rw [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.map_eq_zero_iff,
      Submodule.mkQL_apply]
    exact Submodule.Quotient.mk_eq_zero (W i)
  let U₀ : Set M := ⋂ i : ι, (Φ i).source
  have hU₀_open : IsOpen U₀ := isOpen_iInter_of_finite hΦ_open
  have hx₀_U₀ : x₀ ∈ U₀ := mem_iInter.mpr hx₀Φ
  let Ψ : M → (∀ i : ι, EuclideanSpace ℝ (Fin (d i))) := fun y i ↦ q i (Φ i y)
  have hΨ_cmd : ContMDiffOn I 𝓘(ℝ, ∀ i : ι, EuclideanSpace ℝ (Fin (d i))) ∞ Ψ U₀ :=
    contMDiffOn_pi_module_iff.mpr fun i ↦
      (q i).contDiff.contMDiff.comp_contMDiffOn ((hΦ_cmd i).mono (iInter_subset _ i))
  have hΨ_deriv_comp (y : M) (hy : y ∈ U₀) (i : ι) (v : TangentSpace I y) :
      mfderiv I 𝓘(ℝ, ∀ k, EuclideanSpace ℝ (Fin (d k))) Ψ y v i =
        q i (mfderiv I 𝓘(ℝ, E) (Φ i) y v) := by
    have hΨy := (hΨ_cmd.contMDiffAt (hU₀_open.mem_nhds hy)).mdifferentiableAt (by simp)
    have hΦy := ((hΦ_cmd i).contMDiffAt
      ((hΦ_open i).mem_nhds (mem_iInter.mp hy i))).mdifferentiableAt (by simp)
    have hp := ((ContinuousLinearMap.proj (R := ℝ)
      (φ := fun k : ι ↦ EuclideanSpace ℝ (Fin (d k))) i).hasFDerivAt (x := Ψ y)
      |>.hasMFDerivAt.comp y hΨy.hasMFDerivAt).mfderiv
    have hq_comp := (((q i).hasFDerivAt (x := Φ i y)).hasMFDerivAt.comp y hΦy.hasMFDerivAt).mfderiv
    exact DFunLike.congr_fun (hp.symm.trans hq_comp) v
  have hΨ_inj (y : M) (hy : y ∈ U₀) :
      Injective (mfderiv I 𝓘(ℝ, ∀ k, EuclideanSpace ℝ (Fin (d k))) Ψ y) := by
    intro v₁ v₂ hv
    suffices ∀ v : TangentSpace I y,
        mfderiv I 𝓘(ℝ, ∀ k, EuclideanSpace ℝ (Fin (d k))) Ψ y v = 0 → v = 0 by
      exact sub_eq_zero.mp (this (v₁ - v₂) (by rw [map_sub, hv, sub_self]))
    intro v hv0
    have hvK (k : ι) : v ∈ K k y := by
      have hv0_k : (mfderiv I 𝓘(ℝ, ∀ k, EuclideanSpace ℝ (Fin (d k))) Ψ y v) k = 0 :=
        congrArg (fun w : ∀ m, EuclideanSpace ℝ (Fin (d m)) ↦ w k) hv0
      have hWk : mfderiv I 𝓘(ℝ, E) (Φ k) y v ∈ W k :=
        (hq_ker k _).mp (by rw [← hΨ_deriv_comp y hy k v, hv0_k])
      rw [← hΦ_flat k y (mem_iInter.mp hy k)] at hWk
      obtain ⟨u, huK, hu⟩ := hWk
      exact (hΦ_inj k y (mem_iInter.mp hy k) hu).symm ▸ huK
    let dec := ((hind y).linearEquiv (hspan y)).symm v
    have hdec_sum : ∑ j : ι, (dec j : TangentSpace I y) = v := by
      have happ := ((hind y).linearEquiv (hspan y)).apply_symm_apply v
      rw [iSupIndep.linearEquiv_apply, DFinsupp.sumAddHom_apply,
        DFinsupp.sum_eq_sum_fintype _ (fun _ ↦ rfl)] at happ
      exact happ
    have hdec_zero (k : ι) : (dec k : TangentSpace I y) = 0 := by
      have hrest : ∑ j ∈ Finset.univ.erase k, (dec j : TangentSpace I y) ∈ K k y :=
        Submodule.sum_mem _ fun j hj ↦
          Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem (Finset.ne_of_mem_erase hj)
            (dec j).2)
      have hdiff : (dec k : TangentSpace I y) =
          v - ∑ j ∈ Finset.univ.erase k, (dec j : TangentSpace I y) := by
        rw [← hdec_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]; abel
      exact (((hind y).isCompl_biSup_ne (hspan y) k).disjoint.le_bot
        ⟨(dec k).2, hdiff ▸ (K k y).sub_mem (hvK k) hrest⟩)
    exact hdec_sum ▸ Finset.sum_eq_zero fun k _ ↦ hdec_zero k
  have hloc_x₀ :
      IsLocalDiffeomorphAt I 𝓘(ℝ, ∀ i : ι, EuclideanSpace ℝ (Fin (d i))) ∞ Ψ x₀ :=
    TauCeti.isLocalDiffeomorphAt_of_injective_mfderiv hΨ_cmd hU₀_open hx₀_U₀
      BoundarylessManifold.isInteriorPoint (by simp) (hΨ_inj x₀ hx₀_U₀)
      (by rw [finrank_pi_fintype]; simp [hsum_dim])
  obtain ⟨t_inj, ht_inj, hinj_t⟩ := hloc_x₀.exists_mem_nhds_injOn
  obtain ⟨U₁, hU₁_sub, hU₁_open, hx₀_U₁⟩ := mem_nhds_iff.mp
    (Filter.inter_mem (hU₀_open.mem_nhds hx₀_U₀) (Filter.inter_mem ht_inj hloc_x₀.eventually))
  have _ : Nonempty M := ⟨x₀⟩
  have hU₁_loc : IsLocalDiffeomorphOn I 𝓘(ℝ, ∀ i : ι, EuclideanSpace ℝ (Fin (d i))) ∞ Ψ U₁ :=
    (isLocalDiffeomorphOn_iff _).mpr fun y ↦ (hU₁_sub y.2).2.2
  have hU₁_inj : InjOn Ψ U₁ := hinj_t.mono fun _ hy ↦ (hU₁_sub hy).2.1
  let φ₁ := hU₁_loc.partialDiffeomorphOfInjOn hU₁_open hU₁_inj
  have hφ₁_coe : (φ₁ : M → ∀ i : ι, EuclideanSpace ℝ (Fin (d i))) = Ψ :=
    IsLocalDiffeomorphOn.coe_partialDiffeomorphOfInjOn hU₁_loc hU₁_open hU₁_inj
  have hφ₁_src : φ₁.source = U₁ :=
    IsLocalDiffeomorphOn.partialDiffeomorphOfInjOn_source hU₁_loc hU₁_open hU₁_inj
  have hx₀_tgt : Ψ x₀ ∈ φ₁.target := by
    rw [← hφ₁_coe]
    exact φ₁.map_source (hφ₁_src.symm ▸ hx₀_U₁)
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp φ₁.open_target (Ψ x₀) hx₀_tgt
  let V : ∀ i : ι, Set (EuclideanSpace ℝ (Fin (d i))) := fun i ↦ Metric.ball (Ψ x₀ i) r
  let B : Set (∀ i : ι, EuclideanSpace ℝ (Fin (d i))) := {z | ∀ i, z i ∈ V i}
  have hB_open : IsOpen B := by
    rw [show B = ⋂ i : ι, (fun z : ∀ k, EuclideanSpace ℝ (Fin (d k)) ↦ z i) ⁻¹' V i by
      ext z; simp [B]]
    exact isOpen_iInter_of_finite fun i ↦ Metric.isOpen_ball.preimage (continuous_apply i)
  have hB_sub : B ⊆ φ₁.target := fun z hz ↦ by
    dsimp only [B, V] at hz
    exact hr_ball (by rw [Metric.mem_ball, dist_pi_lt_iff hr_pos]; exact hz)
  let U := U₁ ∩ Ψ ⁻¹' B
  have hU_open : IsOpen U :=
    (hΨ_cmd.continuousOn.mono fun _ hy ↦ (hU₁_sub hy).1).isOpen_inter_preimage hU₁_open hB_open
  have hU_coe : U₁ ∩ φ₁ ⁻¹' B = U := by
    ext y; simp [U, φ₁]
  let φ := φ₁.restrOpen U hU_open
  have hφ_src : φ.source = U := by
    rw [PartialDiffeomorph.restrOpen_source, hφ₁_src, inter_eq_right.mpr inter_subset_left]
  have hφ_tgt : φ.target = B := by
    rw [PartialDiffeomorph.restrOpen_target]
    ext z
    refine ⟨fun hz ↦ ?_, fun hz ↦ ⟨hB_sub hz, ?_⟩⟩
    · have hinv := φ₁.right_inv hz.1
      have hsymm_U := hz.2; simp only [mem_preimage] at hsymm_U
      have : φ₁ (φ₁.toPartialEquiv.symm z) ∈ B := by
        simpa [φ₁, hφ₁_coe] using hsymm_U.2
      rwa [hinv] at this
    · refine ⟨by simpa [φ₁, hφ₁_src] using φ₁.map_target (hB_sub hz), ?_⟩
      change Ψ (φ₁.toPartialEquiv.symm z) ∈ B
      rw [← hφ₁_coe]
      exact (φ₁.right_inv (hB_sub hz)).symm ▸ hz
  refine ⟨U, V, φ, hU_open, ⟨hx₀_U₁, fun i ↦ Metric.mem_ball_self hr_pos⟩,
    fun i ↦ ⟨Metric.isOpen_ball, (convex_ball _ _).isPreconnected⟩, hφ_src, hφ_tgt, ?_⟩
  intro y hy i
  have hy_U₀ : y ∈ U₀ := (hU₁_sub hy.1).1
  have hφ_ev : (φ : M → ∀ k, EuclideanSpace ℝ (Fin (d k))) =ᶠ[𝓝 y] Ψ :=
    eventually_of_mem (hU_open.mem_nhds hy) fun z _ ↦ by
      change (φ₁.restrOpen U hU_open).toPartialEquiv z = Ψ z
      rw [PartialDiffeomorph.restrOpen_toPartialEquiv]
      exact congrFun hφ₁_coe z
  rw [hφ_ev.mfderiv_eq]
  let S_i : Submodule ℝ (∀ k, EuclideanSpace ℝ (Fin (d k))) :=
    { carrier := {w | ∀ k ≠ i, w k = 0}
      zero_mem' := fun _ _ ↦ rfl
      add_mem' := fun ha hb k hk ↦ by simp [ha k hk, hb k hk]
      smul_mem' := fun c _ ha k hk ↦ by simp [ha k hk] }
  let eS : S_i ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (d i)) :=
    { toFun := fun w ↦ w.1 i
      invFun := fun u ↦
        ⟨Function.update (0 : ∀ k, EuclideanSpace ℝ (Fin (d k))) i u, fun k hk ↦ by simp [hk]⟩
      left_inv := fun w ↦ Subtype.ext (funext fun k ↦ by
        by_cases hk : k = i
        · subst hk; simp
        · simp [Function.update_of_ne hk, w.2 k hk])
      right_inv := fun u ↦ by simp
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hle_S : ((F i).distribution y).map
      (mfderiv I 𝓘(ℝ, ∀ k, EuclideanSpace ℝ (Fin (d k))) Ψ y).toLinearMap ≤ S_i := by
    rintro _ ⟨v, hv, rfl⟩ k hk
    have h0 : (q k) (mfderiv I 𝓘(ℝ, E) (Φ k) y v) = 0 ↔
        (mfderiv I 𝓘(ℝ, E) (Φ k) y v : E) ∈ W k := hq_ker k _
    change (mfderiv I 𝓘(ℝ, ∀ m, EuclideanSpace ℝ (Fin (d m))) Ψ y v) k = 0
    rw [hΨ_deriv_comp y hy_U₀ k v, h0, ← hΦ_flat k y (mem_iInter.mp hy_U₀ k)]
    exact Submodule.mem_map_of_mem
      (Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hk.symm hv))
  have hS_dim : finrank ℝ S_i = d i := by
    rw [eS.finrank_eq, finrank_euclideanSpace_fin]
  have hfin_eq : finrank ℝ (((F i).distribution y).map
      (mfderiv I 𝓘(ℝ, ∀ k, EuclideanSpace ℝ (Fin (d k))) Ψ y).toLinearMap) = finrank ℝ S_i := by
    rw [hS_dim, (Submodule.equivMapOfInjective _ (hΨ_inj y hy_U₀) _).finrank_eq.symm, hF_dim]
  exact @Submodule.eq_of_le_of_finrank_eq ℝ (∀ k, EuclideanSpace ℝ (Fin (d k))) _ _ _ _ S_i
    eS.symm.finiteDimensional hle_S hfin_eq

/-- **Coordinate-slice vs. Frobenius-leaf local maximum equivalence**: in a simultaneous Frobenius
product chart `φ` around `x₀` with target `∏ i, V i`, a function `J_i` has a strict local maximum
at `φ x₀ i` along the `i`-th coordinate slice if and only if it has a strict local maximum at
`foliationLeafBase (F i) x₀` in the intrinsic leaf `FoliationLeaf (F i) x₀`. -/
theorem exists_nhds_slice_lt_iff_foliationLeaf
    [FiniteDimensional ℝ E] [I.Boundaryless]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ}
    (F : ∀ i : ι, TauCeti.Foliation I ∞ M (d i)) (x₀ : M)
    {U : Set M} {V : ∀ i : ι, Set (EuclideanSpace ℝ (Fin (d i)))}
    {φ : PartialDiffeomorph I 𝓘(ℝ, ∀ i : ι, EuclideanSpace ℝ (Fin (d i))) M
      (∀ i : ι, EuclideanSpace ℝ (Fin (d i))) (⊤ : ℕ∞)}
    (hx₀ : x₀ ∈ U)
    (hV : ∀ i, IsOpen (V i) ∧ IsPreconnected (V i))
    (hsrc : φ.source = U) (htgt : φ.target = {z | ∀ i, z i ∈ V i})
    (hmap : ∀ y ∈ U, ∀ i : ι,
      ((F i).distribution y).map
        (mfderiv I 𝓘(ℝ, ∀ k, EuclideanSpace ℝ (Fin (d k))) φ y).toLinearMap =
        ({ carrier := {w : ∀ k, EuclideanSpace ℝ (Fin (d k)) | ∀ k ≠ i, w k = 0}
           zero_mem' := fun _ _ ↦ rfl
           add_mem' := fun ha hb k hk ↦ by simp [ha k hk, hb k hk]
           smul_mem' := fun c _ ha k hk ↦ by simp [ha k hk] } :
          Submodule ℝ (∀ k, EuclideanSpace ℝ (Fin (d k)))))
    (i : ι) (J_i : M → ℝ) :
    (∃ W_i ∈ 𝓝 (φ x₀ i), W_i ⊆ V i ∧
      ∀ z_i ∈ W_i, z_i ≠ φ x₀ i → J_i (φ.symm (Function.update (φ x₀) i z_i)) < J_i x₀) ↔
    (∃ O_i : Set (FoliationLeaf (F i) x₀), IsOpen O_i ∧ foliationLeafBase (F i) x₀ ∈ O_i ∧
      ∀ p ∈ O_i, p ≠ foliationLeafBase (F i) x₀ → J_i p.val < J_i x₀) := by
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  let Vi : Opens (EuclideanSpace ℝ (Fin (d i))) := ⟨V i, (hV i).1⟩
  have _ : PreconnectedSpace Vi := Subtype.preconnectedSpace (hV i).2
  have hx₀_src : x₀ ∈ φ.source := hsrc ▸ hx₀
  have hφx₀_tgt : ∀ k, φ x₀ k ∈ V k := fun k ↦ (htgt ▸ φ.map_source hx₀_src) k
  let z₀ : Vi := ⟨φ x₀ i, hφx₀_tgt i⟩
  let upd : Vi → ∀ k : ι, EuclideanSpace ℝ (Fin (d k)) :=
    fun z_i ↦ Function.update (φ x₀) i z_i.1
  have hupd_tgt (z_i : Vi) : upd z_i ∈ φ.target := htgt.symm ▸ fun k ↦ by
    by_cases hk : k = i
    · subst hk; simp [upd]
    · simp [upd, hk, hφx₀_tgt k]
  have hupd_cmd : ContMDiff (𝓡 (d i)) 𝓘(ℝ, ∀ k, EuclideanSpace ℝ (Fin (d k))) ∞ upd := by
    have hcd : ContDiff ℝ ∞ (fun z_i : EuclideanSpace ℝ (Fin (d i)) ↦
        Function.update (φ x₀) i z_i) := contDiff_pi.mpr fun k ↦ by
      by_cases hk : k = i
      · subst hk; simp only [Function.update_self]; exact contDiff_id
      · simpa [hk] using contDiff_const
    exact hcd.contMDiff.comp contMDiff_subtype_val
  let σ : Vi → M := fun z_i ↦ φ.symm (upd z_i)
  have hσ_cmd : ContMDiff (𝓡 (d i)) I ∞ σ := fun z_i ↦
    (φ.symm.contMDiffOn.contMDiffAt (φ.open_target.mem_nhds (hupd_tgt z_i))).comp z_i (hupd_cmd z_i)
  have hσ_base : σ z₀ = x₀ := by simp [σ, upd, z₀, φ.left_inv hx₀_src]
  have hφσ (z_i : Vi) : φ (σ z_i) = upd z_i := φ.right_inv (hupd_tgt z_i)
  have hσ_src (z_i : Vi) : σ z_i ∈ φ.source := φ.map_target (hupd_tgt z_i)
  have hupd_inj (z_i : Vi) : Injective (mfderiv (𝓡 (d i))
      𝓘(ℝ, ∀ k, EuclideanSpace ℝ (Fin (d k))) upd z_i) := by
    have hproj : ContinuousLinearMap.proj (R := ℝ) i ∘ upd = Subtype.val := by ext z; simp [upd]
    have hd := ((ContinuousLinearMap.proj (R := ℝ)
      (φ := fun k : ι ↦ EuclideanSpace ℝ (Fin (d k))) i).hasFDerivAt (x := upd z_i)
      |>.hasMFDerivAt.comp z_i ((hupd_cmd z_i).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
    rw [hproj] at hd
    intro u₁ u₂ hu
    apply ((TauCeti.isLocalDiffeomorph_subtype_val (I := 𝓡 (d i)) (n := ∞)
      z_i).isInvertible_mfderiv (by simp)).injective
    exact (DFunLike.congr_fun hd u₁).trans
      ((congrArg (ContinuousLinearMap.proj (R := ℝ) i) hu).trans
        (DFunLike.congr_fun hd u₂).symm)
  have hσ_hor : TauCeti.IsHorizontalMap (𝓡 (d i)) (F i).distribution σ := by
    rw [TauCeti.isHorizontalMap_iff]
    intro z_i v
    have hmem : mfderiv I 𝓘(ℝ, ∀ k, EuclideanSpace ℝ (Fin (d k))) φ (σ z_i)
        (mfderiv (𝓡 (d i)) I σ z_i v) ∈
        ({ carrier := {w : ∀ k, EuclideanSpace ℝ (Fin (d k)) | ∀ k ≠ i, w k = 0}
           zero_mem' := fun _ _ ↦ rfl
           add_mem' := fun ha hb k hk ↦ by simp [ha k hk, hb k hk]
           smul_mem' := fun c _ ha k hk ↦ by simp [ha k hk] } :
          Submodule ℝ (∀ k, EuclideanSpace ℝ (Fin (d k)))) := by
      have hcomp := mfderiv_comp z_i
        ((φ.contMDiffOn.contMDiffAt (φ.open_source.mem_nhds (hσ_src z_i))).mdifferentiableAt
          (by simp)) ((hσ_cmd z_i).mdifferentiableAt (by simp))
      rw [show φ ∘ σ = upd from funext hφσ] at hcomp
      rw [← ContinuousLinearMap.comp_apply, ← hcomp]
      intro k hk
      have hproj : (ContinuousLinearMap.proj (R := ℝ) k ∘ upd) = fun _ ↦ φ x₀ k := by
        ext z; simp [upd, hk]
      have hpd := ((ContinuousLinearMap.proj (R := ℝ)
        (φ := fun k : ι ↦ EuclideanSpace ℝ (Fin (d k))) k).hasFDerivAt (x := upd z_i)
        |>.hasMFDerivAt.comp z_i
        ((hupd_cmd z_i).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
      rw [hproj, mfderiv_const] at hpd
      exact DFunLike.congr_fun hpd.symm v
    rw [← hmap (σ z_i) (hsrc ▸ hσ_src z_i) i] at hmem
    obtain ⟨u, huF, hu⟩ := hmem
    exact (((φ.isLocalDiffeomorphAt I _ ∞ (hσ_src z_i)).isInvertible_mfderiv
      (by simp)).injective hu).symm ▸ huF
  have hσ_range : range σ ⊆ (F i).leaf x₀ := by
    have hr := (F i).range_subset_leaf_of_isHorizontalMap hσ_hor (hσ_cmd.of_le (by simp)) z₀
    rwa [hσ_base] at hr
  obtain ⟨σ_hat, hσ_hat_cmd, hσ_hat_comp⟩ :=
    exists_contMDiff_lift_foliationLeaf_of_horizontal (F i) x₀ le_rfl (by simp)
      (hσ_cmd.of_le (by simp)) hσ_hor hσ_range
  have hσ_hat_base : σ_hat z₀ = foliationLeafBase (F i) x₀ :=
    foliationLeafIncl_injective (F i) x₀ (by simpa using (congrFun hσ_hat_comp z₀).trans hσ_base)
  have hσ_hat_inj : Injective σ_hat := fun z₁ z₂ h ↦ Subtype.ext (Function.update_injective
    (φ x₀) i (by
      change upd z₁ = upd z₂
      rw [← hφσ z₁, ← hφσ z₂, ← congrFun hσ_hat_comp z₁, ← congrFun hσ_hat_comp z₂]
      simp [h]))
  have hσ_hat_loc : IsLocalDiffeomorph (𝓡 (d i)) (𝓡 (d i)) (1 : ℕ∞ω) σ_hat := fun z_i ↦ by
    refine TauCeti.isLocalDiffeomorphAt_of_injective_mfderiv hσ_hat_cmd.contMDiffOn isOpen_univ
      (mem_univ z_i) BoundarylessManifold.isInteriorPoint le_rfl (fun u₁ u₂ hu ↦ ?_) rfl
    have hcomp1 := mfderiv_comp z_i
      ((contMDiff_foliationLeafIncl (F i) x₀ (σ_hat z_i)).mdifferentiableAt (by simp))
      ((hσ_hat_cmd z_i).mdifferentiableAt one_ne_zero)
    rw [hσ_hat_comp] at hcomp1
    have hcomp2 := mfderiv_comp z_i
      ((φ.contMDiffOn.contMDiffAt (φ.open_source.mem_nhds (hσ_src z_i))).mdifferentiableAt
        (by simp)) ((hσ_cmd z_i).mdifferentiableAt (by simp))
    rw [show φ ∘ σ = upd from funext hφσ] at hcomp2
    apply hupd_inj z_i
    have hσ_eq : mfderiv (𝓡 (d i)) I σ z_i u₁ = mfderiv (𝓡 (d i)) I σ z_i u₂ :=
      (DFunLike.congr_fun hcomp1 u₁).trans
        ((congrArg (mfderiv (𝓡 (d i)) I (foliationLeafIncl (F i) x₀) (σ_hat z_i)) hu).trans
          (DFunLike.congr_fun hcomp1 u₂).symm)
    exact (DFunLike.congr_fun hcomp2 u₁).trans
      ((congrArg (mfderiv I 𝓘(ℝ, ∀ k, EuclideanSpace ℝ (Fin (d k))) φ (σ z_i)) hσ_eq).trans
        (DFunLike.congr_fun hcomp2 u₂).symm)
  have hσ_hat_emb : IsOpenEmbedding σ_hat :=
    IsOpenEmbedding.of_continuous_injective_isOpenMap hσ_hat_cmd.continuous hσ_hat_inj
      hσ_hat_loc.isOpenMap
  refine ⟨?_, ?_⟩
  · rintro ⟨W_i, hW_nhds, hW_sub, hW_lt⟩
    obtain ⟨W', hW'_sub, hW'_open, hx₀_W'⟩ := _root_.mem_nhds_iff.mp hW_nhds
    refine ⟨σ_hat '' (Subtype.val ⁻¹' W'),
      hσ_hat_emb.isOpenMap _ (hW'_open.preimage continuous_subtype_val),
      ⟨z₀, hx₀_W', hσ_hat_base⟩, fun p ⟨z_i, hz_i, hp_eq⟩ hp_ne ↦ ?_⟩
    subst hp_eq
    have hne : z_i.1 ≠ φ x₀ i := fun heq ↦ hp_ne ((Subtype.ext heq : z_i = z₀) ▸ hσ_hat_base)
    have hval_z : (σ_hat z_i).val = φ.symm (Function.update (φ x₀) i z_i.1) := by
      simpa [σ, upd] using congrFun hσ_hat_comp z_i
    simpa [hval_z] using hW_lt z_i.1 (hW'_sub hz_i) hne
  · rintro ⟨O_i, hO_open, hO_base, hO_lt⟩
    refine ⟨Subtype.val '' (σ_hat ⁻¹' O_i), ((hV i).1.isOpenEmbedding_subtypeVal.isOpenMap _
      (hO_open.preimage hσ_hat_cmd.continuous)).mem_nhds
      ⟨z₀, by simpa [hσ_hat_base] using hO_base, rfl⟩,
      Subtype.coe_image_subset _ _, fun z_i ⟨u, huO, hval⟩ hne ↦ ?_⟩
    subst hval
    have hu_ne : σ_hat u ≠ foliationLeafBase (F i) x₀ := fun heq ↦
      hne (congrArg Subtype.val (hσ_hat_inj (heq.trans hσ_hat_base.symm)))
    have hval_u : (σ_hat u).val = φ.symm (Function.update (φ x₀) i u.1) := by
      simpa [σ, upd] using congrFun hσ_hat_comp u
    simpa [hval_u] using hO_lt (σ_hat u) huO hu_ne

end ProductCharts

/-! ### Concrete non-degenerate witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section ConcreteWitnesses

private theorem exists_open_nhds_lt_of_leaf_vectorField_hessian_neg_def
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {k : ℕ} (g : ContMDiffRiemannianMetric I ∞ E (fun y : M ↦ TangentSpace I y))
    (F : TauCeti.Foliation I ∞ M k) (x : M) {J : M → ℝ} {p₀ : FoliationLeaf F x}
    (hJ : ContMDiff I 𝓘(ℝ) 2 J)
    (hcrit : ∀ v ∈ F.distribution p₀.val, mvfderiv I J p₀.val v = 0)
    (hneg_vf : ∀ v : TangentSpace (𝓡 k) p₀, v ≠ 0 →
      ∃ (X : Π y : M, TangentSpace I y) (hX_mem : ∀ y ∈ F.leaf x, X y ∈ F.distribution y),
        ContMDiff I I.tangent 1 (T% X) ∧
        liftLeafVectorField F x X hX_mem p₀ = v ∧
        mvfderiv I (fun y ↦ mvfderiv I J y (X y)) p₀.val (X p₀.val) < 0) :
    ∃ O : Set (FoliationLeaf F x),
      IsOpen O ∧ p₀ ∈ O ∧ ∀ p ∈ O, p ≠ p₀ → J p.val < J p₀.val := by
  refine exists_open_nhds_lt_of_hessian_foliationLeaf_neg_def g F x (hJ p₀.val) hcrit ?_
  intro gL _ _ v hv
  obtain ⟨X, hX_mem, hX_cmd, hv_eq, hval_neg⟩ := hneg_vf v hv
  have hhes := hessian_foliationLeaf_at_critical g F x hJ hcrit hX_mem hX_mem hX_cmd (p := p₀)
  rw [hv_eq] at hhes
  rw [hhes]
  exact hval_neg

/-- **Positive leafwise maximum witness**: along the horizontal rank-1 foliation of `ℝ²`
(`span {e₀}`), the saddle function `J(x₀, x₁) = -x₀² + x₁²` has a strict local maximum on the
leaf through `0`, verified via the restricted leaf Hessian criterion, even though `0` is not an
ambient local maximum. -/
theorem strict_leaf_local_max_saddle_witness :
    let E2 := EuclideanSpace ℝ (Fin 2)
    let e₀ : E2 := EuclideanSpace.single 0 1
    let S : Submodule ℝ E2 := Submodule.span ℝ {e₀}
    let F : TauCeti.Foliation 𝓘(ℝ, E2) ∞ E2 (finrank ℝ S) :=
      TauCeti.Foliation.ofSubmodule S (by simp)
    let J : E2 → ℝ := fun x ↦ -(x 0) ^ 2 + (x 1) ^ 2
    (∃ O : Set (FoliationLeaf F 0),
      IsOpen O ∧ foliationLeafBase F 0 ∈ O ∧ ∀ p ∈ O, p ≠ foliationLeafBase F 0 → J p.val < J 0) ∧
    ∀ r > 0, ∃ y : E2, dist y 0 < r ∧ J 0 < J y := by
  intro E2 e₀ S F J
  have hJ_cd : ContDiff ℝ ∞ J :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2).neg.add
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2)
  have hJ_fderiv (x v : E2) : fderiv ℝ J x v = -2 * x 0 * v 0 + 2 * x 1 * v 1 := by
    have h0 := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := x) |>.pow 2).neg
    have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := x) |>.pow 2
    have h01 : HasFDerivAt J
        (-((2 • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) x ^ (2 - 1))) •
            EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) +
          (2 • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) x ^ (2 - 1))) •
            EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x := h0.add h1
    rw [h01.fderiv]
    simp only [add_apply, neg_apply, smul_apply, nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat]
    change -(2 * (x 0 ^ (2 - 1)) * v 0) + 2 * (x 1 ^ (2 - 1)) * v 1 = -2 * x 0 * v 0 + 2 * x 1 * v 1
    ring
  have hcrit : ∀ v ∈ F.distribution 0, mvfderiv 𝓘(ℝ, E2) J 0 v = 0 := fun v _ ↦ by
    let v' : E2 := v
    rw [TauCeti.mvfderiv_eq_fderiv_apply, hJ_fderiv 0 v']; simp
  let g : ContMDiffRiemannianMetric 𝓘(ℝ, E2) ∞ E2 (fun y : E2 ↦ TangentSpace 𝓘(ℝ, E2) y) :=
    ⟨(riemannianMetricVectorSpace E2).inner, (riemannianMetricVectorSpace E2).symm,
      (riemannianMetricVectorSpace E2).pos, (riemannianMetricVectorSpace E2).isVonNBounded,
      (riemannianMetricVectorSpace E2).contMDiff.of_le le_top⟩
  have h₀ : (0 : E2) = (foliationLeafBase F 0).val := (val_foliationLeafBase F 0).symm
  have hF_dist : ∀ y : E2, F.distribution y = S :=
    fun y ↦ TauCeti.Foliation.ofSubmodule_distribution S (by simp) y
  have hmax : ∃ O : Set (FoliationLeaf F 0), IsOpen O ∧ foliationLeafBase F 0 ∈ O ∧
      ∀ p ∈ O, p ≠ foliationLeafBase F 0 → J p.val < J 0 := by
    simpa [val_foliationLeafBase] using
      exists_open_nhds_lt_of_leaf_vectorField_hessian_neg_def g F 0
        (p₀ := foliationLeafBase F 0) (hJ_cd.of_le (by simp)).contMDiff (h₀ ▸ hcrit)
        fun v hv ↦ by
          let k := finrank ℝ S
          let w : E2 :=
            mfderiv (𝓡 k) 𝓘(ℝ, E2) (foliationLeafIncl F 0) (foliationLeafBase F 0) v
          have hw_ne : w ≠ 0 := fun h0 ↦
            hv (mfderiv_foliationLeafIncl_injective F 0 (foliationLeafBase F 0)
              (h0.trans (map_zero _).symm))
          have hw_mem : w ∈ S := by
            have hmem := (range_mfderiv_foliationLeafIncl F 0 (foliationLeafBase F 0)).symm ▸
              LinearMap.mem_range_self _ v
            rwa [hF_dist] at hmem
          obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hw_mem
          have hc_ne : c ≠ 0 := fun h0 ↦ hw_ne (by rw [← hc, h0, zero_smul])
          let X : Π y : E2, TangentSpace 𝓘(ℝ, E2) y := fun _ ↦ c • e₀
          have hX_mem : ∀ y ∈ F.leaf 0, X y ∈ F.distribution y := fun y _ ↦ by
            rw [hF_dist]; exact S.smul_mem c (Submodule.subset_span (mem_singleton e₀))
          have hX_cmd : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2).tangent 1 (T% X) :=
            contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const
          have hv_eq : liftLeafVectorField F 0 X hX_mem (foliationLeafBase F 0) = v :=
            (liftLeafVectorField_eq_iff F 0 X hX_mem (foliationLeafBase F 0) v).mpr hc.symm
          refine ⟨X, hX_mem, hX_cmd, hv_eq, ?_⟩
          have he0 : e₀ 0 = 1 := by simp [e₀]
          have he1 : e₀ 1 = 0 := by simp [e₀]
          have hX0 : (c • e₀) 0 = c := by rw [PiLp.smul_apply, smul_eq_mul, he0, mul_one]
          have hX1 : (c • e₀) 1 = 0 := by rw [PiLp.smul_apply, smul_eq_mul, he1, mul_zero]
          have hfun_der :
              (fun y : E2 ↦ mvfderiv 𝓘(ℝ, E2) J y (X y)) = fun y : E2 ↦ -2 * c * y 0 := by
            ext y; rw [TauCeti.mvfderiv_eq_fderiv_apply, hJ_fderiv y (c • e₀), hX0, hX1]; ring
          rw [hfun_der, val_foliationLeafBase, TauCeti.mvfderiv_eq_fderiv_apply]
          have hd2 : HasFDerivAt (fun y : E2 ↦ -2 * c * y 0)
              ((-2 * c) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))) 0 := by
            simpa using
              (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := (0 : E2))).const_mul
                (-2 * c))
          change (fderiv ℝ (fun y : E2 ↦ -2 * c * y 0) 0) (c • e₀) < 0
          rw [hd2.fderiv]
          change (-2 * c) * ((c • e₀) 0) < 0
          rw [hX0]
          nlinarith [sq_pos_of_ne_zero hc_ne]
  refine ⟨hmax, fun r hr ↦ ?_⟩
  refine ⟨EuclideanSpace.single 1 (r / 2), ?_, ?_⟩
  · rw [dist_zero_right, EuclideanSpace.single, PiLp.norm_single, Real.norm_eq_abs, abs_div,
      Nat.abs_ofNat, abs_of_pos hr]
    exact half_lt_self hr
  · have hz0 : (EuclideanSpace.single 1 (r / 2) : E2) 0 = 0 := by
      simp only [EuclideanSpace.single, PiLp.single_apply, Fin.reduceEq, ↓reduceIte]
    have hz1 : (EuclideanSpace.single 1 (r / 2) : E2) 1 = r / 2 := by
      simp only [EuclideanSpace.single, PiLp.single_apply, ↓reduceIte]
    change -(0 : E2) 0 ^ 2 + (0 : E2) 1 ^ 2 <
      -(EuclideanSpace.single 1 (r / 2) : E2) 0 ^ 2 + (EuclideanSpace.single 1 (r / 2) : E2) 1 ^ 2
    rw [hz0, hz1]
    simp only [PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      neg_zero, zero_add]
    exact sq_pos_of_pos (half_pos hr)

/-- **Sharpness witness**: along the same horizontal rank-1 foliation, `J_pos(x₀, x₁) = x₀² - x₁²`
fails negative definiteness of the restricted Hessian at `0` and has no strict local maximum on
the leaf through `0` (verified via weak embeddedness). -/
theorem not_strict_leaf_local_max_convex_witness :
    let E2 := EuclideanSpace ℝ (Fin 2)
    let e₀ : E2 := EuclideanSpace.single 0 1
    let S : Submodule ℝ E2 := Submodule.span ℝ {e₀}
    let F : TauCeti.Foliation 𝓘(ℝ, E2) ∞ E2 (finrank ℝ S) :=
      TauCeti.Foliation.ofSubmodule S (by simp)
    let J_pos : E2 → ℝ := fun x ↦ (x 0) ^ 2 - (x 1) ^ 2
    ¬ ∃ O : Set (FoliationLeaf F 0),
      IsOpen O ∧ foliationLeafBase F 0 ∈ O ∧
        ∀ p ∈ O, p ≠ foliationLeafBase F 0 → J_pos p.val < J_pos 0 := by
  intro E2 e₀ S F J_pos ⟨O, hO_open, hO_base, hO_lt⟩
  let γ : ℝ → E2 := fun t ↦ t • e₀
  have hγ_cmd : ContMDiff 𝓘(ℝ) 𝓘(ℝ, E2) ∞ γ := (contDiff_id.smul contDiff_const).contMDiff
  have hγ_hor : TauCeti.IsHorizontalMap 𝓘(ℝ) F.distribution γ := by
    rw [TauCeti.isHorizontalMap_iff]
    intro t v
    have hd : HasFDerivAt γ ((1 : ℝ →L[ℝ] ℝ).smulRight e₀) t :=
      (hasFDerivAt_id t).smul_const e₀
    rw [mfderiv_eq_fderiv, hd.fderiv, TauCeti.Foliation.ofSubmodule_distribution]
    let v' : ℝ := v
    change (v' • e₀ : E2) ∈ S
    exact S.smul_mem v' (Submodule.subset_span (mem_singleton e₀))
  have hγ_range : range γ ⊆ F.leaf 0 := by
    have hr := F.range_subset_leaf_of_isHorizontalMap hγ_hor (hγ_cmd.of_le (by simp)) 0
    simpa [γ] using hr
  obtain ⟨γ_hat, hγ_hat_cmd, hγ_hat_comp⟩ :=
    exists_contMDiff_lift_foliationLeaf_of_horizontal F 0 le_rfl (by simp)
      (hγ_cmd.of_le (by simp)) hγ_hor hγ_range
  have hγ_hat_0 : γ_hat 0 = foliationLeafBase F 0 :=
    foliationLeafIncl_injective F 0 (by simpa [γ] using congrFun hγ_hat_comp 0)
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp
    (hγ_hat_cmd.continuous.continuousAt.preimage_mem_nhds (hγ_hat_0 ▸ hO_open.mem_nhds hO_base))
  let t := δ / 2
  have ht_pos : 0 < t := half_pos hδ_pos
  have ht_mem : γ_hat t ∈ O := hδ_sub (by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos ht_pos]
    exact half_lt_self hδ_pos)
  have hval : (γ_hat t).val = γ t := by simpa using congrFun hγ_hat_comp t
  have he0 : e₀ 0 = 1 := by simp [e₀]
  have he1 : e₀ 1 = 0 := by simp [e₀]
  have hγ0 : (γ t) 0 = t := by
    change (t • e₀) 0 = t
    rw [PiLp.smul_apply, smul_eq_mul, he0, mul_one]
  have hγ1 : (γ t) 1 = 0 := by
    change (t • e₀) 1 = 0
    rw [PiLp.smul_apply, smul_eq_mul, he1, mul_zero]
  have hne : γ_hat t ≠ foliationLeafBase F 0 := fun h ↦ by
    have h0 := congrArg (fun p : FoliationLeaf F 0 ↦ p.val 0) h
    rw [hval, hγ0, val_foliationLeafBase] at h0
    change t = (0 : E2) 0 at h0
    simp only [PiLp.zero_apply] at h0
    exact ht_pos.ne' h0
  have hlt := hO_lt (γ_hat t) ht_mem hne
  rw [hval] at hlt
  change (γ t) 0 ^ 2 - (γ t) 1 ^ 2 < (0 : E2) 0 ^ 2 - (0 : E2) 1 ^ 2 at hlt
  rw [hγ0, hγ1] at hlt
  simp only [PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    sub_zero] at hlt
  nlinarith [sq_pos_of_pos ht_pos]

end ConcreteWitnesses

end Riemannian
