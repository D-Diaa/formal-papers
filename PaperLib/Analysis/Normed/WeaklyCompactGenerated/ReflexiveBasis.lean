module

public import PaperLib.Analysis.Normed.WeaklyCompactGenerated.ShrinkingBasis
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.SetTheory.Cardinal.Ordinal

import PaperLib.Analysis.Normed.WeaklyCompactGenerated.ProjectiveResolution
import PaperLib.Analysis.Normed.WeaklyCompactGenerated.Asplund
import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Analysis.Normed.Lp.Reflexive
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Submodule

/-!
# Shrinking Markushevich Bases and Non-Separable Subspace–Quotient Decomposition in Reflexive Spaces

This module establishes the existence of shrinking Markushevich bases on arbitrary (possibly
non-separable) reflexive Banach spaces over `[RCLike 𝕜]` (`ℝ` or `ℂ`) via transfinite induction on
topological density character along a Projective Resolution of the Identity (PRI), together with
two structural consequences:

1. **Shrinking Markushevich bases on reflexive spaces**
   (`PaperLib.NormedSpace.exists_isShrinkingMarkushevichSystem_of_reflexive`): every reflexive
   normed space `Y` over `[RCLike 𝕜]`
   (`Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 Y)`) admits a shrinking Markushevich
   basis `(y, f)` indexed in `Y`'s universe.
2. **Countable dual coordinate supports**
   (`PaperLib.NormedSpace.exists_countable_coord_of_reflexive`): every reflexive normed space `Y`
   over `[RCLike 𝕜]` admits a norm-total subset `D : Set Y` such that `{d ∈ D | f d ≠ 0}.Countable`
   for every `f : StrongDual 𝕜 Y`.
3. **Simultaneously non-separable closed subspace and quotient**
   (`PaperLib.NormedSpace.exists_isClosed_not_separableSpace_and_quotient_of_reflexive`): every
   non-separable reflexive normed space `Y` over `[RCLike 𝕜]` contains a closed `𝕜`-submodule `W`
   such that neither `W` nor `Y ⧸ W` is separable.
4. **Concrete `ω₁` non-vacuity witness**:
   `PaperLib.NormedSpace.exists_isShrinkingMarkushevichSystem_and_nonsep_quotient_lp_two_omega_one`
   shows that the transfinite Hilbert space `ℓ²(Set.Iio (Ordinal.omega 1 : Ordinal.{0}), ℝ)` is
   non-separable and reflexive, admits a shrinking Markushevich basis, and splits into a closed
   subspace `W` with both `W` and the quotient non-separable.

## Main declarations

- `PaperLib.NormedSpace.exists_isShrinkingMarkushevichSystem_of_reflexive`
- `PaperLib.NormedSpace.exists_countable_coord_of_reflexive`
- `PaperLib.NormedSpace.exists_isClosed_not_separableSpace_and_quotient_of_reflexive`
- `PaperLib.NormedSpace.exists_isShrinkingMarkushevichSystem_and_nonsep_quotient_lp_two_omega_one`
-/

public section

open Filter Function Metric Set Topology
open scoped Cardinal ENNReal Ordinal

universe u

namespace PaperLib.NormedSpace

open _root_.NormedSpace

section PrivateHelpers

private lemma completeSpace_of_surjective_inclusionInDoubleDual
    {𝕜 Y : Type*} [RCLike 𝕜] [NormedAddCommGroup Y] [_root_.NormedSpace 𝕜 Y]
    (hY : Surjective (inclusionInDoubleDual 𝕜 Y)) : CompleteSpace Y := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  let e := inclusionInDoubleDualLi (𝕜 := 𝕜) (E := Y)
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete (e.isometry.uniformContinuous.comp_cauchySeq hu)
  obtain ⟨y, hy⟩ := hY z
  refine ⟨y, (e.isometry.tendsto_nhds_iff (g := u)).mpr ?_⟩
  have hey : e y = z := hy
  rwa [hey]

private lemma separableSpace_strongDual_of_isAsplundSpace
    {𝕜 Y : Type*} [RCLike 𝕜] [NormedAddCommGroup Y] [_root_.NormedSpace 𝕜 Y]
    [TopologicalSpace.SeparableSpace Y] (hAsp : IsAsplundSpace 𝕜 Y) :
    TopologicalSpace.SeparableSpace (StrongDual 𝕜 Y) := by
  let e : (⊤ : Submodule 𝕜 Y) ≃ₗᵢ[𝕜] Y :=
    { toLinearEquiv := Submodule.topEquiv
      norm_map' := fun _ ↦ rfl }
  have : TopologicalSpace.SeparableSpace (⊤ : Submodule 𝕜 Y) :=
    e.symm.surjective.denseRange.separableSpace e.symm.continuous
  have : TopologicalSpace.SeparableSpace (StrongDual 𝕜 (⊤ : Submodule 𝕜 Y)) :=
    (isAsplundSpace_iff.mp hAsp) ⊤ inferInstance
  let pre : StrongDual 𝕜 (⊤ : Submodule 𝕜 Y) →L[𝕜] StrongDual 𝕜 Y :=
    ContinuousLinearMap.precomp 𝕜 e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hsurj : Surjective pre := fun φ ↦
    ⟨φ.comp e.toContinuousLinearEquiv.toContinuousLinearMap, by ext v; simp [pre]⟩
  exact hsurj.denseRange.separableSpace pre.continuous

private lemma exists_isShrinkingMarkushevichSystem_of_reflexive_aux
    {𝕜 : Type*} [RCLike 𝕜] (κ : Cardinal.{u}) :
    ∀ {Y : Type u} [NormedAddCommGroup Y] [_root_.NormedSpace 𝕜 Y],
      PaperLib.TopologicalSpace.densityCharacter Y = κ →
      Surjective (inclusionInDoubleDual 𝕜 Y) →
      ∃ (J : Type u) (y : J → Y) (f : J → StrongDual 𝕜 Y),
        IsShrinkingMarkushevichSystem y f := by
  have hwf : WellFounded ((· < ·) : Cardinal.{u} → Cardinal.{u} → Prop) := wellFounded_lt
  induction κ using hwf.induction with
  | h κ ih =>
    intro Y _ _ hdens hY
    rcases le_or_gt κ Cardinal.aleph0 with hle | hunc
    · have : TopologicalSpace.SeparableSpace Y :=
        (PaperLib.TopologicalSpace.separableSpace_iff_densityCharacter_le_aleph0 Y).mpr
          (hdens.trans_le hle)
      have : TopologicalSpace.SeparableSpace (StrongDual 𝕜 Y) :=
        separableSpace_strongDual_of_isAsplundSpace
          (isAsplundSpace_of_surjective_inclusionInDoubleDual hY)
      obtain ⟨J, _, y, f, hbasis⟩ :=
        exists_isShrinkingMarkushevichSystem_of_separableSpace (𝕜 := 𝕜) (E := Y)
      exact ⟨J, y, f, hbasis⟩
    · have huncY : Cardinal.aleph0 < PaperLib.TopologicalSpace.densityCharacter Y :=
        hdens.symm ▸ hunc
      have : CompleteSpace Y := completeSpace_of_surjective_inclusionInDoubleDual hY
      have hwcg : IsWeaklyCompactlyGenerated 𝕜 Y :=
        IsWeaklyCompactlyGenerated.of_surjective_inclusionInDoubleDual hY
      obtain ⟨P, hP⟩ := hwcg.exists_isProjectiveResolution huncY
      let μ : Ordinal.{u} := (PaperLib.TopologicalSpace.densityCharacter Y).ord
      let Q : μ.ToType → Y →L[𝕜] Y := fun α ↦ P (Order.succ α.toOrd.1) - P α.toOrd.1
      let Yα : μ.ToType → Submodule 𝕜 Y := fun α ↦
        LinearMap.range ((Q α : Y →L[𝕜] Y) : Y →ₗ[𝕜] Y)
      have hYα_closed : ∀ α : μ.ToType, IsClosed (Yα α : Set Y) := fun α ↦ by
        have hset : (Yα α : Set Y) =
            LinearMap.ker ((ContinuousLinearMap.id 𝕜 Y - Q α : Y →L[𝕜] Y) : Y →ₗ[𝕜] Y) := by
          ext v
          simp only [Yα, SetLike.mem_coe, LinearMap.mem_range, ContinuousLinearMap.coe_coe,
            LinearMap.mem_ker, sub_apply, ContinuousLinearMap.id_apply, sub_eq_zero]
          refine ⟨?_, fun h ↦ ⟨v, h.symm⟩⟩
          rintro ⟨w, rfl⟩
          exact (DFunLike.congr_fun (hP.succ_sub_comp_self α.toOrd.2) w).symm
        rw [hset]
        exact (ContinuousLinearMap.id 𝕜 Y - Q α).isClosed_ker
      have hYα_refl : ∀ α : μ.ToType, Surjective (inclusionInDoubleDual 𝕜 (Yα α)) := fun α ↦
        (Yα α).surjective_inclusionInDoubleDual (hYα_closed α) hY
      have hYα_lt : ∀ α : μ.ToType,
          PaperLib.TopologicalSpace.densityCharacter (Yα α) < κ := fun α ↦ by
        have hle := hP.densityCharacter_range_succ_sub_le α.toOrd.2
        have hcard_lt : α.toOrd.1.card < PaperLib.TopologicalSpace.densityCharacter Y :=
          Cardinal.lt_ord.mp α.toOrd.2
        exact hle.trans_lt (hdens ▸ max_lt huncY hcard_lt)
      have hexα : ∀ α : μ.ToType,
          ∃ (Jα : Type u) (yα : Jα → Yα α) (φα : Jα → StrongDual 𝕜 (Yα α)),
            IsShrinkingMarkushevichSystem yα φα := fun α ↦
        ih (PaperLib.TopologicalSpace.densityCharacter (Yα α)) (hYα_lt α) rfl (hYα_refl α)
      choose Jα yα φα hbasisα using hexα
      let qProj : ∀ α : μ.ToType, Y →L[𝕜] Yα α := fun α ↦
        (Q α).codRestrict (Yα α) fun v ↦ ⟨v, rfl⟩
      have hqProj_self : ∀ (α : μ.ToType) (w : Yα α), qProj α (w : Y) = w := fun α w ↦ by
        obtain ⟨v, hv⟩ := w.2
        apply Subtype.ext
        change Q α (w : Y) = (w : Y)
        rw [← hv]
        exact DFunLike.congr_fun (hP.succ_sub_comp_self α.toOrd.2) v
      have hqProj_ne : ∀ {α β : μ.ToType}, α ≠ β → ∀ (w : Yα β), qProj α (w : Y) = 0 := by
        intro α β hαβ w
        obtain ⟨v, hv⟩ := w.2
        apply Subtype.ext
        change Q α (w : Y) = 0
        rw [← hv]
        have hne : α.toOrd.1 ≠ β.toOrd.1 := fun h ↦
          hαβ (Ordinal.ToType.mk.symm.injective (Subtype.ext h))
        exact DFunLike.congr_fun (hP.succ_sub_comp_succ_sub_eq_zero α.toOrd.2 β.toOrd.2 hne) v
      let J : Type u := Σ α : μ.ToType, Jα α
      let y : J → Y := fun p ↦ (yα p.1 p.2 : Y)
      let f : J → StrongDual 𝕜 Y := fun p ↦ (φα p.1 p.2).comp (qProj p.1)
      have hbio : IsBiorthogonal y f := by
        refine isBiorthogonal_iff.mpr ⟨fun ⟨α, j⟩ ↦ ?_, fun ⟨α, i⟩ ⟨β, j⟩ hpq ↦ ?_⟩
        · simp only [f, y, ContinuousLinearMap.comp_apply, hqProj_self]
          exact (hbasisα α).isBiorthogonal.apply_same j
        · by_cases hαβ : α = β
          · subst hαβ
            have hij : i ≠ j := fun h ↦ hpq (congrArg (Sigma.mk α) h)
            simp only [f, y, ContinuousLinearMap.comp_apply, hqProj_self]
            exact (hbasisα α).isBiorthogonal.apply_ne hij
          · simp only [f, y, ContinuousLinearMap.comp_apply, hqProj_ne hαβ, map_zero]
      have hfund_y : IsFundamental 𝕜 y := by
        rw [isFundamental_iff]
        let M : Submodule 𝕜 Y := (Submodule.span 𝕜 (Set.range y)).topologicalClosure
        have hM_closed : IsClosed (M : Set Y) :=
          (Submodule.span 𝕜 (Set.range y)).isClosed_topologicalClosure
        have hM_top : M.topologicalClosure = ⊤ := by
          refine hP.topologicalClosure_eq_top_of_range_succ_sub_le M fun α hα ↦ ?_
          let α' : μ.ToType := Ordinal.ToType.mk ⟨α, hα⟩
          have hα'_ord : α'.toOrd.1 = α :=
            congrArg Subtype.val (Ordinal.ToType.mk.symm_apply_apply ⟨α, hα⟩)
          let N : Submodule 𝕜 (Yα α') := M.comap (Yα α').subtype
          have hN_closed : IsClosed (N : Set (Yα α')) :=
            hM_closed.preimage continuous_subtype_val
          have hN_span : Submodule.span 𝕜 (Set.range (yα α')) ≤ N := by
            rw [Submodule.span_le]
            rintro _ ⟨j, rfl⟩
            exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨⟨α', j⟩, rfl⟩)
          have hN_top : N = ⊤ := by
            have hcl : (Submodule.span 𝕜 (Set.range (yα α'))).topologicalClosure ≤ N :=
              Submodule.topologicalClosure_minimal _ hN_span hN_closed
            rw [isFundamental_iff.mp (hbasisα α').isFundamental] at hcl
            exact top_unique hcl
          rintro _ ⟨v, rfl⟩
          have hv_mem : qProj α' v ∈ N := by rw [hN_top]; trivial
          change P (Order.succ α'.toOrd.1) v - P α'.toOrd.1 v ∈ M at hv_mem
          rwa [hα'_ord] at hv_mem
        have hM_idem : M.topologicalClosure = M :=
          SetLike.coe_injective (M.topologicalClosure_coe.trans hM_closed.closure_eq)
        simpa [M] using hM_idem.symm.trans hM_top
      have hfund_f : IsFundamental 𝕜 f := by
        rw [isFundamental_iff]
        let Fcl : Submodule 𝕜 (StrongDual 𝕜 Y) :=
          (Submodule.span 𝕜 (Set.range f)).topologicalClosure
        have hFcl_closed : IsClosed (Fcl : Set (StrongDual 𝕜 Y)) :=
          (Submodule.span 𝕜 (Set.range f)).isClosed_topologicalClosure
        by_contra hne_top
        have hex_not : ∃ ψ₀ : StrongDual 𝕜 Y, ψ₀ ∉ Fcl := by
          by_contra! hall
          exact hne_top (Submodule.eq_top_iff'.mpr hall)
        obtain ⟨ψ₀, hψ₀⟩ := hex_not
        obtain ⟨Φ, hΦ_zero, hΦ_one⟩ :=
          Submodule.exists_dual_forall_mem_eq_zero_eq_one hFcl_closed hψ₀
        obtain ⟨x, hx⟩ := hY Φ
        have hx_zero : x = 0 := by
          refine hP.eq_zero_of_forall_succ_sub_eq_zero fun α hα ↦ ?_
          let α' : μ.ToType := Ordinal.ToType.mk ⟨α, hα⟩
          have hα'_ord : α'.toOrd.1 = α :=
            congrArg Subtype.val (Ordinal.ToType.mk.symm_apply_apply ⟨α, hα⟩)
          have hq_zero : qProj α' x = 0 := by
            refine isTotalDual_iff.mp (hbasisα α').isTotalDual (qProj α' x) fun j ↦ ?_
            have hmem : f ⟨α', j⟩ ∈ Fcl :=
              Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨⟨α', j⟩, rfl⟩)
            have h0 := hΦ_zero (f ⟨α', j⟩) hmem
            rw [← hx, dual_def] at h0
            exact h0
          have hq_val := congrArg Subtype.val hq_zero
          change P (Order.succ α'.toOrd.1) x - P α'.toOrd.1 x = 0 at hq_val
          rwa [hα'_ord] at hq_val
        have h1 : Φ ψ₀ = 0 := by
          rw [← hx, dual_def, hx_zero, map_zero]
        exact one_ne_zero (hΦ_one.symm.trans h1)
      exact ⟨J, y, f, isShrinkingMarkushevichSystem_iff_of_separatingDual.mpr
        ⟨hbio, hfund_y, hfund_f⟩⟩

end PrivateHelpers

/-! ### Existence of Shrinking Markushevich Bases on Reflexive Spaces -/

/-- **Existence of shrinking Markushevich bases on reflexive spaces**: every reflexive normed space
`Y` over `[RCLike 𝕜]` (`Surjective (inclusionInDoubleDual 𝕜 Y)`) admits a shrinking Markushevich
basis `(y, f)` indexed in `Y`'s universe. -/
theorem exists_isShrinkingMarkushevichSystem_of_reflexive
    {𝕜 : Type*} [RCLike 𝕜] {Y : Type u} [NormedAddCommGroup Y] [_root_.NormedSpace 𝕜 Y]
    (hY : Surjective (inclusionInDoubleDual 𝕜 Y)) :
    ∃ (J : Type u) (y : J → Y) (f : J → StrongDual 𝕜 Y),
      IsShrinkingMarkushevichSystem y f :=
  exists_isShrinkingMarkushevichSystem_of_reflexive_aux
    (PaperLib.TopologicalSpace.densityCharacter Y) rfl hY

/-- Every reflexive normed space `Y` over `[RCLike 𝕜]` contains a norm-total subset `D : Set Y`
whose coordinate support `{d ∈ D | f d ≠ 0}` is countable for every `f : StrongDual 𝕜 Y`. -/
theorem exists_countable_coord_of_reflexive
    {𝕜 : Type*} [RCLike 𝕜] {Y : Type u} [NormedAddCommGroup Y] [_root_.NormedSpace 𝕜 Y]
    (hY : Surjective (inclusionInDoubleDual 𝕜 Y)) :
    ∃ D : Set Y, (Submodule.span 𝕜 D).topologicalClosure = ⊤ ∧
      ∀ f : StrongDual 𝕜 Y, {d ∈ D | f d ≠ 0}.Countable := by
  obtain ⟨J, y, g, hbasis⟩ := exists_isShrinkingMarkushevichSystem_of_reflexive hY
  refine ⟨Set.range y, isFundamental_iff.mp hbasis.isFundamental, fun f ↦ ?_⟩
  refine ((hbasis.countable_support_eval f).image y).mono ?_
  rintro _ ⟨⟨j, rfl⟩, hne⟩
  exact ⟨j, hne, rfl⟩

/-- Every non-separable reflexive normed space `Y` over `[RCLike 𝕜]` contains a closed
`𝕜`-submodule `W` such that neither `W` nor the quotient `Y ⧸ W` is separable. -/
theorem exists_isClosed_not_separableSpace_and_quotient_of_reflexive
    {𝕜 : Type*} [RCLike 𝕜] {Y : Type u} [NormedAddCommGroup Y] [_root_.NormedSpace 𝕜 Y]
    (hY : Surjective (inclusionInDoubleDual 𝕜 Y))
    (hnonsep : ¬ TopologicalSpace.SeparableSpace Y) :
    ∃ W : Submodule 𝕜 Y, IsClosed (W : Set Y) ∧
      ¬ TopologicalSpace.SeparableSpace W ∧ ¬ TopologicalSpace.SeparableSpace (Y ⧸ W) := by
  obtain ⟨J, y, f, hbasis⟩ := exists_isShrinkingMarkushevichSystem_of_reflexive hY
  have hnc : ¬ Countable J := fun hcnt ↦ by
    have hsep_span : TopologicalSpace.IsSeparable
        (Submodule.span 𝕜 (Set.range y) : Set Y) :=
      (Set.countable_range y).isSeparable.span
    have huniv : closure (Submodule.span 𝕜 (Set.range y) : Set Y) = Set.univ := by
      rw [← Submodule.topologicalClosure_coe, isFundamental_iff.mp hbasis.isFundamental,
        Submodule.top_coe]
    exact hnonsep (TopologicalSpace.isSeparable_univ_iff.mp (huniv ▸ hsep_span.closure))
  have : Uncountable J := not_countable_iff.mp hnc
  have hcard_sum : #(J ⊕ J) = #J := by
    rw [Cardinal.mk_sum, Cardinal.lift_id]
    exact Cardinal.add_eq_self (Cardinal.aleph0_le_mk J)
  let e : J ⊕ J ≃ J := Classical.choice (Cardinal.eq.mp hcard_sum)
  let i₁ : J → J := fun j ↦ e (Sum.inl j)
  let i₂ : J → J := fun j ↦ e (Sum.inr j)
  have hi₁ : Injective i₁ := e.injective.comp Sum.inl_injective
  have hi₂ : Injective i₂ := e.injective.comp Sum.inr_injective
  have hdisj : ∀ j k : J, i₂ j ≠ i₁ k := fun j k h ↦ by
    have hsum := e.injective h
    exact Sum.inr_ne_inl hsum
  let W₀ : Submodule 𝕜 Y := Submodule.span 𝕜 (Set.range (y ∘ i₁))
  let W : Submodule 𝕜 Y := W₀.topologicalClosure
  refine ⟨W, W₀.isClosed_topologicalClosure, ?_, ?_⟩
  · let w : J → W := fun j ↦
      ⟨y (i₁ j), W₀.le_topologicalClosure (Submodule.subset_span ⟨j, rfl⟩)⟩
    let g : J → StrongDual 𝕜 W := fun j ↦ (f (i₁ j)).comp W.subtypeL
    have hbio_W : IsBiorthogonal w g := by
      refine isBiorthogonal_iff.mpr ⟨fun j ↦ ?_, fun j k hjk ↦ ?_⟩
      · exact hbasis.isBiorthogonal.apply_same (i₁ j)
      · exact hbasis.isBiorthogonal.apply_ne (hi₁.ne hjk)
    exact hbio_W.not_separableSpace_of_uncountable hnc
  · have hker : ∀ j : J, W ≤ LinearMap.ker ((f (i₂ j) : StrongDual 𝕜 Y) : Y →ₗ[𝕜] 𝕜) := by
      intro j
      have hspan : W₀ ≤ LinearMap.ker ((f (i₂ j) : StrongDual 𝕜 Y) : Y →ₗ[𝕜] 𝕜) := by
        rw [Submodule.span_le]
        rintro _ ⟨k, rfl⟩
        exact hbasis.isBiorthogonal.apply_ne (hdisj j k)
      exact Submodule.topologicalClosure_minimal _ hspan (f (i₂ j)).isClosed_ker
    let q : J → Y ⧸ W := fun j ↦ W.mkQ (y (i₂ j))
    let h : J → StrongDual 𝕜 (Y ⧸ W) := fun j ↦ W.liftQL (f (i₂ j)) (hker j)
    have hbio_Q : IsBiorthogonal q h := by
      refine isBiorthogonal_iff.mpr ⟨fun j ↦ ?_, fun j k hjk ↦ ?_⟩
      · exact hbasis.isBiorthogonal.apply_same (i₂ j)
      · exact hbasis.isBiorthogonal.apply_ne (hi₂.ne hjk)
    exact hbio_Q.not_separableSpace_of_uncountable hnc

/-! ### Concrete `ω₁` Non-Vacuity Witness on `ℓ²(Set.Iio ω₁, ℝ)` -/

/-- Concrete `ω₁` witness on `ℓ²(Set.Iio (Ordinal.omega 1 : Ordinal.{0}), ℝ)`: this Hilbert space is
non-separable and reflexive, admits a shrinking Markushevich basis indexed in `Type 1`, and contains
a closed subspace `W` such that neither `W` nor the quotient is separable. -/
theorem exists_isShrinkingMarkushevichSystem_and_nonsep_quotient_lp_two_omega_one :
    let E := lp (fun _ : Set.Iio (Ordinal.omega 1 : Ordinal.{0}) ↦ ℝ) 2
    ¬ TopologicalSpace.SeparableSpace E ∧
      Surjective (inclusionInDoubleDual ℝ E) ∧
      (∃ (J : Type 1) (y : J → E) (f : J → StrongDual ℝ E),
        IsShrinkingMarkushevichSystem y f) ∧
      ∃ W : Submodule ℝ E, IsClosed (W : Set E) ∧
        ¬ TopologicalSpace.SeparableSpace W ∧ ¬ TopologicalSpace.SeparableSpace (E ⧸ W) := by
  have : Uncountable (Set.Iio (Ordinal.omega 1 : Ordinal.{0})) :=
    Cardinal.aleph0_lt_mk_iff.mp (by simp)
  let Γ : Type 1 := Set.Iio (Ordinal.omega 1 : Ordinal.{0})
  let E := lp (fun _ : Γ ↦ ℝ) 2
  have hnonsep : ¬ TopologicalSpace.SeparableSpace E :=
    lp.not_separableSpace_of_uncountable (p := 2)
  have hrefl : Surjective (inclusionInDoubleDual ℝ E) :=
    lp.surjective_inclusionInDoubleDual ENNReal.one_lt_two ENNReal.ofNat_ne_top
  exact ⟨hnonsep, hrefl, exists_isShrinkingMarkushevichSystem_of_reflexive hrefl,
    exists_isClosed_not_separableSpace_and_quotient_of_reflexive hrefl hnonsep⟩

end PaperLib.NormedSpace
