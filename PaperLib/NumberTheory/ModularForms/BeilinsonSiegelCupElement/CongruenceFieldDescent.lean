/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ModularForms.BeilinsonSiegelCupElement.SmoothedSiegelFunction
public import TauCeti.Analysis.Complex.Fuchsian.Compactification.Comap
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.FunctionField.Basic

import TauCeti.Analysis.Complex.Fuchsian.Compactification.FiniteHolomorphicMap
import TauCeti.Analysis.Complex.Fuchsian.DirichletDomain.Cofinite
import TauCeti.Analysis.Complex.RiemannSurface.FiberMultiset
import TauCeti.FieldTheory.Galois.FixedField
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.FunctionField.Degree
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.FunctionField.Fricke
import TauCeti.NumberTheory.ModularForms.LevelOne.FunctionField
import TauCeti.NumberTheory.ModularForms.WithCenter

/-!
# Function-Field Descent and Galois Correspondence for Congruence Subgroups

This module establishes the general `X_Δ → X_H` descent criterion for `H`-invariant meromorphic
functions, constructs the Galois correspondence inside `ℂ(X(K))` for congruence subgroups
`Γ(K) ≤ H ≤ SL(2, ℤ)`, and proves finite-dimensionality, separability, and the index degree
formula `[ℂ(X_Δ) : ℂ(X_H)] = [H·{±I} : Δ·{±I}]`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.CongruenceSubgroup.actionSubgroup`,
  `PaperLib.CongruenceSubgroup.unopInvActionHom`,
  `PaperLib.CongruenceSubgroup.quotientWithCenterEquivActionSubgroup`: Galois automorphism image
  of `H ≤ SL(2, ℤ)` acting on `ℂ(X(K))` and its canonical identification with
  `H·{±I} / Γ(K)·{±I}`.

## Main results

* `PaperLib.Subgroup.exists_compactifiedQuotientComap_eq_iff_of_le`: `H`-invariance criterion for
  descent of meromorphic functions from `X_Δ` to `X_H`.
* `PaperLib.CongruenceSubgroup.fixedField_actionSubgroup_eq_fieldRange`: Galois fixed field
  of `actionSubgroup K H` equals the pullback of `ℂ(X_H)`.
* `PaperLib.CongruenceSubgroup.finiteDimensional_meromorphicFunction_of_le`,
  `PaperLib.CongruenceSubgroup.isSeparable_meromorphicFunction_of_le`,
  `PaperLib.CongruenceSubgroup.finrank_meromorphicFunction_of_le`: finite separability and degree
  formula `[ℂ(X_Δ) : ℂ(X_H)] = [H·{±I} : Δ·{±I}]`.

## References

* [G. Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*][shimura1971]
  (1971), Princeton Univ. Press, Ch. 6.
* [K. Kato, *p-adic Hodge theory and values of zeta functions of modular forms*][kato2004]
  (2004), Astérisque 295, Ch. I, Sec. 1.
-/

public section

noncomputable section

open Complex Filter Function Matrix MulAction OnePoint Set Topology
open UpperHalfPlane hiding I
open TauCeti TauCeti.RiemannSurface _root_.Subgroup.CompactifiedQuotient
open _root_.CongruenceSubgroup hiding Gamma
open PaperLib.NumberTheory.ModularForms
open scoped MatrixGroups ModularForm Real Manifold Pointwise

namespace PaperLib.Subgroup

private theorem exists_comap_eq_of_eventually_subsingleton_image_general
    {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
    [CompactSpace X] [ConnectedSpace X] [T2Space X]
    [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) 1 Y]
    [ConnectedSpace Y] [T2Space Y]
    (β : TauCeti.RiemannSurface.FiniteHolomorphicMap X Y) (f : MeromorphicFunction X)
    (hy : ∀ y₀ : Y, ∃ u : MeromorphicFunction Y, u ≠ 0 ∧ u y₀ = ((0 : ℂ) : OnePoint ℂ))
    (hf : ∀ᶠ y in Filter.cofinite, (f '' (β ⁻¹' {y})).Subsingleton) :
    ∃ g : MeromorphicFunction Y, MeromorphicFunction.comap β β.holomorphic β.nonconstant g = f := by
  have hAna (g : MeromorphicFunction X) {y₀ : Y} (hy₀ : ∀ x ∈ β ⁻¹' {y₀}, g x ≠ ∞) :
      AnalyticAt ℂ ((fun y ↦ ((TauCeti.RiemannSurface.fiberMultiset β y).map g.finitePart).sum) ∘
        (chartAt ℂ y₀).symm) (chartAt ℂ y₀ y₀) :=
    TauCeti.RiemannSurface.analyticAt_sum_map_fiberMultiset β.holomorphic β.not_eventuallyConst
      (IsManifold.chart_mem_maximalAtlas y₀) (mem_chart_source ℂ y₀) (fun x hx ↦ by
        filter_upwards [g.continuous.continuousAt.eventually (isOpen_ne.mem_nhds (hy₀ x hx))]
          with x' hx'
        exact MeromorphicFunction.mdifferentiableAt_finitePart hx')
  have hCont (g : MeromorphicFunction X) {y₀ : Y} (hy₀ : ∀ x ∈ β ⁻¹' {y₀}, g x ≠ ∞) :
      ContinuousAt
        (fun y ↦ ((TauCeti.RiemannSurface.fiberMultiset β y).map g.finitePart).sum) y₀ := by
    refine ((hAna g hy₀).continuousAt.comp
      ((chartAt ℂ y₀).continuousAt (mem_chart_source ℂ y₀))).congr ?_
    filter_upwards [(chartAt ℂ y₀).open_source.mem_nhds (mem_chart_source ℂ y₀)] with y hy
    simp only [Function.comp_apply, (chartAt ℂ y₀).left_inv hy]
  have hmero : ∀ y₀ : Y, TauCeti.RiemannSurface.MeromorphicAt
      (fun y ↦ (TauCeti.RiemannSurface.degree β : ℂ)⁻¹ *
        ((TauCeti.RiemannSurface.fiberMultiset β y).map f.finitePart).sum) y₀ := by
    intro y₀
    obtain ⟨u, hu, hu₀⟩ := hy y₀
    have hev_N : ∀ x ∈ β ⁻¹' {y₀}, ∀ᶠ N in atTop,
        (f * MeromorphicFunction.comap β β.holomorphic β.nonconstant (u ^ N)) x ≠ ∞ := by
      intro x hx
      have hβx : β x = y₀ := hx
      have hpos : 0 < MeromorphicFunction.order x
          (MeromorphicFunction.comap β β.holomorphic β.nonconstant u) := by
        rw [MeromorphicFunction.order_pos_iff, MeromorphicFunction.comap_apply, hβx, hu₀]
      refine Eventually.mono ?_ fun N (hN : 0 ≤ MeromorphicFunction.order x f +
          N • MeromorphicFunction.order x
            (MeromorphicFunction.comap β β.holomorphic β.nonconstant u)) ↦ by
        rwa [← MeromorphicFunction.order_nonneg_iff, (MeromorphicFunction.order x).map_mul,
          MeromorphicFunction.comap_pow, (MeromorphicFunction.order x).map_pow]
      revert hpos
      induction hox : MeromorphicFunction.order x f using WithTop.recTopCoe with
      | top => exact fun _ ↦ .of_forall fun _ ↦ by simp
      | coe a =>
        induction hou : MeromorphicFunction.order x
            (MeromorphicFunction.comap β β.holomorphic β.nonconstant u)
            using WithTop.recTopCoe with
        | top =>
          refine fun _ ↦ (eventually_ge_atTop 1).mono fun N hN ↦ ?_
          obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
          rw [succ_nsmul, WithTop.add_top, WithTop.add_top]
          exact le_top
        | coe b =>
          refine fun hpos ↦ (eventually_ge_atTop a.natAbs).mono fun N hN ↦ ?_
          have hb : (1 : ℤ) ≤ b := by
            have hpos' := WithTop.coe_pos.1 hpos
            omega
          rw [← WithTop.coe_nsmul, ← WithTop.coe_add, WithTop.coe_nonneg, nsmul_eq_mul]
          have ha : -(a.natAbs : ℤ) ≤ a := by omega
          have hN' : (a.natAbs : ℤ) ≤ N := by exact_mod_cast hN
          have hN₀ : (0 : ℤ) ≤ N := by positivity
          nlinarith [mul_le_mul_of_nonneg_left hb hN₀]
    obtain ⟨N, hN⟩ := ((β.finite_fiber y₀).eventually_all.2 hev_N).exists
    set g := f * MeromorphicFunction.comap β β.holomorphic β.nonconstant (u ^ N)
    have hg_mero : TauCeti.RiemannSurface.MeromorphicAt
        (fun y ↦ ((TauCeti.RiemannSurface.fiberMultiset β y).map g.finitePart).sum) y₀ :=
      (TauCeti.RiemannSurface.meromorphicAt_def _ _).2 (hAna g hN).meromorphicAt
    have hu_mero : TauCeti.RiemannSurface.MeromorphicAt (fun y ↦ (u.finitePart y ^ N)⁻¹) y₀ :=
      ((u.meromorphicAt_finitePart y₀).pow N).inv
    have hpoles : (β '' {x | f x = ∞}).Finite := f.finite_setOf_eq_infty.image β
    have hpoles_nhd : ∀ᶠ y in 𝓝[≠] y₀, y ∉ β '' {x | f x = ∞} := by
      filter_upwards [nhdsWithin_le_nhds ((hpoles.sdiff (t := {y₀})).isClosed.compl_mem_nhds
        (by simp)), self_mem_nhdsWithin] with y hy hyne hmem
      simp only [Set.mem_compl_iff, Set.mem_sdiff, Set.mem_singleton_iff] at hy
      exact hy ⟨hmem, hyne⟩
    refine ((hu_mero.mul hg_mero).const_smul (TauCeti.RiemannSurface.degree β : ℂ)⁻¹).congr ?_
    filter_upwards [u.eventually_ne_infty y₀,
      MeromorphicFunction.eventually_finitePart_ne_zero hu y₀, hpoles_nhd] with y hyu hyu₀ hyf
    have hfib : (TauCeti.RiemannSurface.fiberMultiset β y).map g.finitePart =
        ((TauCeti.RiemannSurface.fiberMultiset β y).map f.finitePart).map
          (u.finitePart y ^ N * ·) := by
      rw [Multiset.map_map]
      refine Multiset.map_congr rfl fun x hx ↦ ?_
      have hβx : β x = y := ((TauCeti.RiemannSurface.mem_fiberMultiset (β.finite_fiber y)).1 hx).1
      have hfx : f x ≠ ∞ := fun h ↦ hyf ⟨x, h, hβx⟩
      refine MeromorphicFunction.finitePart_of_eq_coe ?_
      rw [MeromorphicFunction.mul_apply_of_eq_coe (MeromorphicFunction.coe_finitePart hfx).symm
        (by rw [MeromorphicFunction.comap_apply, hβx, MeromorphicFunction.pow_apply hyu]),
        Function.comp_apply, mul_comm]
    simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul, hfib]
    rw [Multiset.sum_map_mul_left, Multiset.map_id', ← mul_assoc (u.finitePart y ^ N)⁻¹,
      inv_mul_cancel₀ (pow_ne_zero _ hyu₀), one_mul]
  refine ⟨MeromorphicFunction.ofMeromorphic hmero, ?_⟩
  have hB : ({y | ¬ (f '' (β ⁻¹' {y})).Subsingleton} ∪ β '' {x | f x = ∞}).Finite :=
    (Filter.eventually_cofinite.1 hf).union (f.finite_setOf_eq_infty.image β)
  have hpreB : (β ⁻¹' ({y | ¬ (f '' (β ⁻¹' {y})).Subsingleton} ∪ β '' {x | f x = ∞})).Finite :=
    hB.preimage' fun y _ ↦ β.finite_fiber y
  refine MeromorphicFunction.eq_of_forall_apply_eq
      (p := fun x ↦ (f '' (β ⁻¹' {β x})).Subsingleton ∧ ∀ x' ∈ β ⁻¹' {β x}, f x' ≠ ∞)
      (fun x₀ ↦ ?_) fun x hx ↦ ?_
  · filter_upwards [nhdsWithin_le_nhds ((hpreB.sdiff (t := {x₀})).isClosed.compl_mem_nhds
      (by simp)), self_mem_nhdsWithin] with x hx hne
    simp only [Set.mem_compl_iff, Set.mem_sdiff, Set.mem_singleton_iff] at hx
    have hnot : x ∉ β ⁻¹' ({y | ¬ (f '' (β ⁻¹' {y})).Subsingleton} ∪ β '' {x | f x = ∞}) :=
      fun hm ↦ hx ⟨hm, hne⟩
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hnot
    exact ⟨hnot.1, fun x' hx' hfx' ↦ hnot.2 ⟨x', hfx', hx'⟩⟩
  have hfib : (TauCeti.RiemannSurface.fiberMultiset β (β x)).map f.finitePart =
      Multiset.replicate (TauCeti.RiemannSurface.degree β) (f.finitePart x) := by
    refine Multiset.eq_replicate.2 ⟨by rw [Multiset.card_map, β.card_fiberMultiset], ?_⟩
    rintro _ hv
    obtain ⟨x', hx', rfl⟩ := Multiset.mem_map.1 hv
    rw [MeromorphicFunction.finitePart_def, MeromorphicFunction.finitePart_def,
      hx.1 ⟨x', ((TauCeti.RiemannSurface.mem_fiberMultiset (β.finite_fiber _)).1 hx').1, rfl⟩
        ⟨x, rfl, rfl⟩]
  have hn : (TauCeti.RiemannSurface.degree β : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 (TauCeti.RiemannSurface.degree_pos β).ne'
  rw [MeromorphicFunction.comap_apply,
    MeromorphicFunction.ofMeromorphic_apply_of_continuousAt _
      ((hCont f hx.2).const_mul _),
    ← MeromorphicFunction.coe_finitePart (hx.2 x rfl)]
  simp [hfib, hn]

/-- **General descent criterion on compactified modular curves**: for finite-index subgroups
`Δ ≤ H` of `SL(2, ℤ)` with projective inclusion `h : Δ.map sl2zToPSL2R ≤ H.map sl2zToPSL2R`,
a meromorphic function `F` on `X_Δ` is a pullback `compactifiedQuotientComap h G` from `X_H` if
and only if `F` takes equal values at `τ` and `γ • τ` for every `γ ∈ H` and `τ ∈ ℍ`. -/
theorem exists_compactifiedQuotientComap_eq_iff_of_le (Δ H : Subgroup SL(2, ℤ))
    [Δ.FiniteIndex] [H.FiniteIndex]
    (h : Δ.map sl2zToPSL2R ≤ H.map sl2zToPSL2R)
    {F : MeromorphicFunction (Δ.map sl2zToPSL2R).CompactifiedQuotient} :
    (∃ G : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient,
        Subgroup.compactifiedQuotientComap h G = F) ↔
      ∀ (γ : SL(2, ℤ)) (_ : γ ∈ H) (τ : ℍ),
        F (ofQuotient (Quotient.mk _ (γ • τ))) = F (ofQuotient (Quotient.mk _ τ)) := by
  refine ⟨?_, fun hF ↦ ?_⟩
  · rintro ⟨G, rfl⟩ γ hγ τ
    simp only [Subgroup.compactifiedQuotientComap_apply,
      Subgroup.compactifiedQuotientMap_ofQuotient]
    refine congrArg (G ∘ ofQuotient) (Quotient.sound (orbitRel_apply.2 ?_))
    exact ⟨⟨sl2zToPSL2R γ, γ, hγ, rfl⟩, UpperHalfPlane.sl2zToPSL2R_smul γ τ⟩
  have hΔcof := Subgroup.isCofinite_map_sl2zToPSL2R Δ
  have hHcof := Subgroup.isCofinite_map_sl2zToPSL2R H
  have instDiscΔ : DiscreteTopology (Δ.map sl2zToPSL2R) := hΔcof.discreteTopology
  have instDiscH : DiscreteTopology (H.map sl2zToPSL2R) := hHcof.discreteTopology
  have instCompΔ : CompactSpace (Δ.map sl2zToPSL2R).CompactifiedQuotient :=
    hΔcof.compactSpace_compactifiedQuotient
  have instRelΔ : (Δ.map sl2zToPSL2R).IsFiniteRelIndex (H.map sl2zToPSL2R) :=
    Subgroup.isFiniteRelIndex_iff_finiteIndex.mpr
      ((Subgroup.isCofinite_iff_isCofinite_and_finiteIndex h).mp hΔcof).2
  set β := TauCeti.Fuchsian.compactifiedQuotientFiniteHolomorphicMap h
  have hcusp_fin :
      (Set.range (ofCusp : (H.map sl2zToPSL2R).CuspOrbit →
        (H.map sl2zToPSL2R).CompactifiedQuotient)).Finite :=
    Set.finite_range _
  have hfib : ∀ᶠ y in Filter.cofinite, (F '' (β ⁻¹' {y})).Subsingleton := by
    refine hcusp_fin.eventually_cofinite_notMem.mono ?_
    rintro y hy _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hx hx'
    cases x with
    | ofCusp C =>
      have hmemC : β (.ofCusp C) ∈ Set.range (ofCusp : (H.map sl2zToPSL2R).CuspOrbit →
          (H.map sl2zToPSL2R).CompactifiedQuotient) := by
        refine ⟨_root_.Subgroup.cuspOrbitMap h C, ?_⟩
        rw [TauCeti.Fuchsian.coe_compactifiedQuotientFiniteHolomorphicMap,
          Subgroup.compactifiedQuotientMap_ofCusp]
      exact absurd (hx ▸ hmemC) hy
    | ofQuotient p =>
    cases x' with
    | ofCusp C' =>
      have hmemC' : β (.ofCusp C') ∈ Set.range (ofCusp : (H.map sl2zToPSL2R).CuspOrbit →
          (H.map sl2zToPSL2R).CompactifiedQuotient) := by
        refine ⟨_root_.Subgroup.cuspOrbitMap h C', ?_⟩
        rw [TauCeti.Fuchsian.coe_compactifiedQuotientFiniteHolomorphicMap,
          Subgroup.compactifiedQuotientMap_ofCusp]
      exact absurd (hx' ▸ hmemC') hy
    | ofQuotient p' =>
    induction p using Quotient.inductionOn with | h τ =>
    induction p' using Quotient.inductionOn with | h τ' =>
    have he := hx.trans hx'.symm
    simp only [β, TauCeti.Fuchsian.coe_compactifiedQuotientFiniteHolomorphicMap,
      Subgroup.compactifiedQuotientMap_ofQuotient] at he
    have hpq : Quotient.mk (orbitRel (H.map sl2zToPSL2R) ℍ) τ =
        Quotient.mk (orbitRel (H.map sl2zToPSL2R) ℍ) τ' :=
      ofQuotient_injective he
    obtain ⟨g, hg⟩ := orbitRel_apply.1 (Quotient.exact hpq)
    change (g : PSL(2, ℝ)) • τ' = τ at hg
    obtain ⟨γ, hγ, hgγ⟩ := Subgroup.mem_map.mp g.2
    rw [← hgγ, UpperHalfPlane.sl2zToPSL2R_smul] at hg
    rw [← hg, hF γ hγ τ']
  let jH : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient :=
    Subgroup.compactifiedQuotientComap H.map_sl2zToPSL2R_le_range_psl2zToPSL2R
      TauCeti.ModularGroup.jMeromorphicFunction
  have hj_ne_const : ∀ c : ℂ, jH ≠ algebraMap ℂ _ c := fun c hc ↦
    TauCeti.ModularGroup.aeval_jMeromorphicFunction_ne_zero (Polynomial.X_sub_C_ne_zero c) (by
      simp [Subgroup.compactifiedQuotientComap_injective _ (hc.trans (AlgHom.commutes _ c).symm)])
  have hy_vanish : ∀ y₀ : (H.map sl2zToPSL2R).CompactifiedQuotient,
      ∃ u : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient,
        u ≠ 0 ∧ u y₀ = ((0 : ℂ) : OnePoint ℂ) := by
    intro y₀
    by_cases hy₀ : jH y₀ = ∞
    · exact ⟨jH⁻¹, inv_ne_zero (hj_ne_const 0), MeromorphicFunction.inv_apply_of_eq_infty hy₀⟩
    · refine ⟨jH - algebraMap ℂ _ (jH.finitePart y₀),
        sub_ne_zero.mpr (hj_ne_const (jH.finitePart y₀)), ?_⟩
      rw [MeromorphicFunction.sub_apply_of_eq_coe (MeromorphicFunction.coe_finitePart hy₀).symm
        (by rw [MeromorphicFunction.coe_algebraMap]), sub_self]
  obtain ⟨g, hg⟩ := exists_comap_eq_of_eventually_subsingleton_image_general β F hy_vanish hfib
  refine ⟨g, MeromorphicFunction.ext fun x ↦ ?_⟩
  rw [← hg, Subgroup.compactifiedQuotientComap_apply, MeromorphicFunction.comap_apply,
    TauCeti.Fuchsian.coe_compactifiedQuotientFiniteHolomorphicMap]

end PaperLib.Subgroup

namespace PaperLib.CongruenceSubgroup

open PaperLib.Subgroup

/-- `GammaMN M M` equals the principal congruence subgroup `Gamma M`. -/
theorem GammaMN_self (M : ℕ) : GammaMN M M = _root_.CongruenceSubgroup.Gamma M := by
  rw [GammaMN_def]
  apply le_antisymm _ (le_inf (Gamma_le_GammaUpper1 M) (Gamma_le_Gamma1 M))
  intro γ hγ
  rw [Subgroup.mem_inf, mem_GammaUpper1_iff, mem_Gamma1_iff_dvd_lowerRow,
    ← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd] at hγ
  rw [Gamma_mem']
  ext i j
  fin_cases i <;> fin_cases j
  · simpa using hγ.1.1
  · simpa using hγ.1.2
  · simpa using hγ.2.1
  · have h11 : ((γ 1 1 : ℤ) : ZMod M) - 1 = 0 := by simpa using hγ.2.2
    simpa [sub_eq_zero] using h11

private lemma withCenter_mono {G : Type*} [Group G] {A B : Subgroup G} (h : A ≤ B) :
    A.withCenter ≤ B.withCenter :=
  Subgroup.withCenter_le_iff.mpr ⟨h.trans B.le_withCenter, B.center_le_withCenter⟩

private lemma normal_gamma_withCenter (K : ℕ) :
    (_root_.CongruenceSubgroup.Gamma K).withCenter.Normal := by
  have hK_eq : _root_.CongruenceSubgroup.Gamma K =
      (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod K))).ker := by
    ext γ
    rw [Gamma_mem', MonoidHom.mem_ker]
  have hK_norm : (_root_.CongruenceSubgroup.Gamma K).Normal := hK_eq ▸ MonoidHom.normal_ker _
  refine ⟨fun n hn g ↦ ?_⟩
  obtain ⟨n', hn', h_eq | hneg⟩ := Subgroup.mem_withCenter_iff_exists_eq_or_eq_neg.mp hn
  · rw [h_eq]
    exact (_root_.CongruenceSubgroup.Gamma K).le_withCenter (hK_norm.conj_mem n' hn' g)
  · have hconj : g * (-n') * g⁻¹ = -(g * n' * g⁻¹) := by simp [mul_neg, neg_mul]
    rw [hneg, hconj]
    exact Subgroup.mem_withCenter_iff_exists_eq_or_eq_neg.mpr
      ⟨g * n' * g⁻¹, hK_norm.conj_mem n' hn' g, Or.inr rfl⟩

/-- `(Gamma K).withCenter.subgroupOf H.withCenter` is normal in `H.withCenter`. -/
theorem normal_gamma_withCenter_subgroupOf (K : ℕ) (H : Subgroup SL(2, ℤ)) :
    ((_root_.CongruenceSubgroup.Gamma K).withCenter.subgroupOf H.withCenter).Normal :=
  (normal_gamma_withCenter K).subgroupOf H.withCenter

/-- The subgroup of `ℂ`-automorphisms of `ℂ(X(K))` induced by a subgroup `H ≤ SL(2, ℤ)` via
`TauCeti.modularFunctionAction K`. -/
noncomputable def actionSubgroup (K : ℕ) (H : Subgroup SL(2, ℤ)) :
    Subgroup (MeromorphicFunction
        ((_root_.CongruenceSubgroup.Gamma K).map sl2zToPSL2R).CompactifiedQuotient ≃ₐ[ℂ]
      MeromorphicFunction
        ((_root_.CongruenceSubgroup.Gamma K).map sl2zToPSL2R).CompactifiedQuotient) :=
  (H.map (TauCeti.modularFunctionAction K)).unop

/-- Membership in `PaperLib.CongruenceSubgroup.actionSubgroup K H`. -/
theorem mem_actionSubgroup_iff {K : ℕ} {H : Subgroup SL(2, ℤ)}
    {σ : MeromorphicFunction
        ((_root_.CongruenceSubgroup.Gamma K).map sl2zToPSL2R).CompactifiedQuotient ≃ₐ[ℂ]
      MeromorphicFunction
        ((_root_.CongruenceSubgroup.Gamma K).map sl2zToPSL2R).CompactifiedQuotient} :
    σ ∈ actionSubgroup K H ↔ ∃ γ ∈ H, MulOpposite.unop (TauCeti.modularFunctionAction K γ) = σ := by
  rw [actionSubgroup, Subgroup.mem_unop, Subgroup.mem_map]
  constructor
  · rintro ⟨γ, hγ, hσ⟩
    exact ⟨γ, hγ, by rw [hσ]; rfl⟩
  · rintro ⟨γ, hγ, hσ⟩
    exact ⟨γ, hγ, by rw [← hσ]; rfl⟩

/-- `actionSubgroup K H` lies inside the finite Galois group of `ℂ(X(K)) / ℂ(j)`. -/
theorem actionSubgroup_le_range_modularFunctionActionZMod (K : ℕ)
    (H : Subgroup SL(2, ℤ)) :
    actionSubgroup K H ≤ (TauCeti.modularFunctionActionZMod K).range.unop := by
  intro σ hσ
  obtain ⟨γ, _, rfl⟩ := mem_actionSubgroup_iff.mp hσ
  rw [Subgroup.mem_unop, MonoidHom.mem_range]
  exact ⟨Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod K)) γ,
    (TauCeti.modularFunctionActionZMod_map γ).trans rfl⟩

/-- Finiteness of `actionSubgroup K H`. -/
theorem finite_actionSubgroup (K : ℕ) [NeZero K] (H : Subgroup SL(2, ℤ)) :
    Finite (actionSubgroup K H) :=
  Finite.of_injective
    (Subgroup.inclusion (actionSubgroup_le_range_modularFunctionActionZMod K H))
    (Subgroup.inclusion_injective _)

/-- **Galois fixed field of a congruence subgroup**: for `Γ(K) ≤ H` with `H.FiniteIndex`, the
fixed field of `actionSubgroup K H` inside `ℂ(X(K))` equals the image of `ℂ(X_H)` under
`compactifiedQuotientComap`. -/
theorem fixedField_actionSubgroup_eq_fieldRange {K : ℕ} [NeZero K] {H : Subgroup SL(2, ℤ)}
    [H.FiniteIndex] (hKH : _root_.CongruenceSubgroup.Gamma K ≤ H) :
    IntermediateField.fixedField (actionSubgroup K H) =
      (Subgroup.compactifiedQuotientComap
        (Subgroup.map_mono (f := sl2zToPSL2R) hKH)).fieldRange := by
  ext F
  rw [IntermediateField.mem_fixedField_iff, AlgHom.mem_fieldRange]
  constructor
  · intro hF
    refine (PaperLib.Subgroup.exists_compactifiedQuotientComap_eq_iff_of_le
      (_root_.CongruenceSubgroup.Gamma K) H
      (Subgroup.map_mono (f := sl2zToPSL2R) hKH)).mpr fun γ hγ τ ↦ ?_
    have hσ := hF (MulOpposite.unop (TauCeti.modularFunctionAction K γ))
      (mem_actionSubgroup_iff.mpr ⟨γ, hγ, rfl⟩)
    have hpt := congrArg (· (ofQuotient (Quotient.mk _ τ))) hσ
    rwa [TauCeti.modularFunctionAction_apply_ofQuotient] at hpt
  · rintro ⟨G, rfl⟩ σ hσ
    obtain ⟨γ, hγ, rfl⟩ := mem_actionSubgroup_iff.mp hσ
    refine Subgroup.CompactifiedQuotient.meromorphicFunction_ext fun τ ↦ ?_
    rw [TauCeti.modularFunctionAction_apply_ofQuotient]
    exact ((PaperLib.Subgroup.exists_compactifiedQuotientComap_eq_iff_of_le
      (_root_.CongruenceSubgroup.Gamma K) H
      (Subgroup.map_mono (f := sl2zToPSL2R) hKH)).mp ⟨G, rfl⟩) γ hγ τ

/-- Group homomorphism `γ ↦ (unop (modularFunctionAction K γ))⁻¹` from `SL(2, ℤ)` to
`ℂ(X(K)) ≃ₐ[ℂ] ℂ(X(K))`. -/
noncomputable def unopInvActionHom (K : ℕ) :
    SL(2, ℤ) →*
      (MeromorphicFunction
          ((_root_.CongruenceSubgroup.Gamma K).map sl2zToPSL2R).CompactifiedQuotient ≃ₐ[ℂ]
        MeromorphicFunction
          ((_root_.CongruenceSubgroup.Gamma K).map sl2zToPSL2R).CompactifiedQuotient) where
  toFun γ := (MulOpposite.unop (TauCeti.modularFunctionAction K γ))⁻¹
  map_one' := by simp
  map_mul' a b := by
    rw [map_mul, MulOpposite.unop_mul, _root_.mul_inv_rev]

@[simp] theorem unopInvActionHom_apply (K : ℕ) (γ : SL(2, ℤ)) :
    unopInvActionHom K γ = (MulOpposite.unop (TauCeti.modularFunctionAction K γ))⁻¹ := by
  rw [unopInvActionHom]
  rfl

/-- The kernel of `unopInvActionHom K` is `(Gamma K).withCenter`. -/
theorem ker_unopInvActionHom (K : ℕ) [NeZero K] :
    (unopInvActionHom K).ker = (_root_.CongruenceSubgroup.Gamma K).withCenter := by
  ext γ
  rw [MonoidHom.mem_ker, unopInvActionHom_apply, inv_eq_one,
    Subgroup.mem_withCenter_iff_exists_eq_or_eq_neg]
  constructor
  · intro h
    have hfricke : ∀ a : Fin 2 → ZMod K, a ≠ 0 →
        MulOpposite.unop
            (TauCeti.modularFunctionActionZMod K
              (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod K)) γ))
            (TauCeti.frickeMeromorphicFunction a) =
          TauCeti.frickeMeromorphicFunction a := by
      intro a _
      rw [TauCeti.modularFunctionActionZMod_map, h, AlgEquiv.one_apply]
    rcases (TauCeti.forall_unop_modularFunctionActionZMod_frickeMeromorphicFunction_eq_iff _).mp
        hfricke with h1 | hm1
    · refine ⟨γ, ?_, Or.inl rfl⟩
      exact Gamma_mem'.mpr h1
    · refine ⟨-γ, ?_, Or.inr (neg_neg γ).symm⟩
      have hneg : Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod K)) (-γ) =
          -Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod K)) γ := by
        ext i j
        simp
      rw [Gamma_mem', hneg, hm1, neg_neg]
  · rintro ⟨γ', hγ', rfl | rfl⟩
    · rw [TauCeti.modularFunctionAction_eq_one_of_mem hγ', MulOpposite.unop_one]
    · rw [TauCeti.modularFunctionAction_neg, TauCeti.modularFunctionAction_eq_one_of_mem hγ',
        MulOpposite.unop_one]

/-- The image of `H.withCenter` under `unopInvActionHom K` equals `actionSubgroup K H`. -/
theorem range_restrict_unopInvActionHom (K : ℕ) (H : Subgroup SL(2, ℤ)) :
    ((unopInvActionHom K).domRestrict H.withCenter).range = actionSubgroup K H := by
  ext σ
  rw [MonoidHom.mem_range, mem_actionSubgroup_iff]
  constructor
  · rintro ⟨⟨γ, hγ⟩, rfl⟩
    rw [MonoidHom.domRestrict_apply, unopInvActionHom_apply]
    obtain ⟨γ', hγ', hγ_eq⟩ := Subgroup.mem_withCenter_iff_exists_eq_or_eq_neg.mp hγ
    have hact : TauCeti.modularFunctionAction K (↑(⟨γ, hγ⟩ : H.withCenter) : SL(2, ℤ)) =
        TauCeti.modularFunctionAction K γ' := by
      rcases hγ_eq with hγ_eq | hγ_eq
      · exact congrArg (TauCeti.modularFunctionAction K) hγ_eq
      · exact (congrArg (TauCeti.modularFunctionAction K) hγ_eq).trans
          (TauCeti.modularFunctionAction_neg γ')
    refine ⟨γ'⁻¹, H.inv_mem hγ', ?_⟩
    rw [hact, map_inv, MulOpposite.unop_inv]
  · rintro ⟨γ, hγ, rfl⟩
    refine ⟨⟨γ⁻¹, H.withCenter.inv_mem (H.le_withCenter hγ)⟩, ?_⟩
    rw [MonoidHom.domRestrict_apply, unopInvActionHom_apply, map_inv, MulOpposite.unop_inv, inv_inv]

/-- Canonical isomorphism
`H.withCenter ⧸ (Gamma K).withCenter.subgroupOf H.withCenter ≃* actionSubgroup K H`
whenever `Gamma K ≤ H`. -/
noncomputable def quotientWithCenterEquivActionSubgroup {K : ℕ} [NeZero K]
    {H : Subgroup SL(2, ℤ)} (_hKH : _root_.CongruenceSubgroup.Gamma K ≤ H) :
    let _instNorm :
        ((_root_.CongruenceSubgroup.Gamma K).withCenter.subgroupOf H.withCenter).Normal :=
      normal_gamma_withCenter_subgroupOf K H
    (H.withCenter ⧸ (_root_.CongruenceSubgroup.Gamma K).withCenter.subgroupOf H.withCenter) ≃*
      actionSubgroup K H :=
  have hker : ((unopInvActionHom K).domRestrict H.withCenter).ker =
      (_root_.CongruenceSubgroup.Gamma K).withCenter.subgroupOf H.withCenter := by
    ext ⟨γ, _⟩
    change unopInvActionHom K γ = 1 ↔ γ ∈ (_root_.CongruenceSubgroup.Gamma K).withCenter
    rw [← MonoidHom.mem_ker, ker_unopInvActionHom]
  have _instNorm :
      ((_root_.CongruenceSubgroup.Gamma K).withCenter.subgroupOf H.withCenter).Normal :=
    normal_gamma_withCenter_subgroupOf K H
  (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    ((QuotientGroup.quotientKerEquivRange ((unopInvActionHom K).domRestrict H.withCenter)).trans
      (MulEquiv.subgroupCongr (range_restrict_unopInvActionHom K H)))

@[simp] theorem quotientWithCenterEquivActionSubgroup_mk {K : ℕ} [NeZero K]
    {H : Subgroup SL(2, ℤ)} (hKH : _root_.CongruenceSubgroup.Gamma K ≤ H) (γ : H.withCenter) :
    let _instNorm :
        ((_root_.CongruenceSubgroup.Gamma K).withCenter.subgroupOf H.withCenter).Normal :=
      normal_gamma_withCenter_subgroupOf K H
    ((quotientWithCenterEquivActionSubgroup hKH (QuotientGroup.mk γ) : actionSubgroup K H) :
        MeromorphicFunction
            ((_root_.CongruenceSubgroup.Gamma K).map sl2zToPSL2R).CompactifiedQuotient ≃ₐ[ℂ]
          MeromorphicFunction
            ((_root_.CongruenceSubgroup.Gamma K).map sl2zToPSL2R).CompactifiedQuotient) =
      unopInvActionHom K γ := by
  intro _instNorm
  rw [quotientWithCenterEquivActionSubgroup]
  rfl

private lemma comap_comp_eq {K : ℕ} {Δ H : Subgroup SL(2, ℤ)}
    (hK : _root_.CongruenceSubgroup.Gamma K ≤ Δ) (hΔH : Δ ≤ H) :
    (Subgroup.compactifiedQuotientComap (Subgroup.map_mono (f := sl2zToPSL2R) hK)).comp
        (Subgroup.compactifiedQuotientComap (Subgroup.map_mono (f := sl2zToPSL2R) hΔH)) =
      Subgroup.compactifiedQuotientComap
        (Subgroup.map_mono (f := sl2zToPSL2R) (hK.trans hΔH)) :=
  AlgHom.ext fun x ↦ (Subgroup.compactifiedQuotientComap_trans
    (Subgroup.map_mono (f := sl2zToPSL2R) hK) (Subgroup.map_mono (f := sl2zToPSL2R) hΔH) x).symm

private lemma finiteDimensional_and_finrank_of_le {K : ℕ} [NeZero K]
    {Δ H : Subgroup SL(2, ℤ)} [Δ.FiniteIndex] [H.FiniteIndex]
    (hK : _root_.CongruenceSubgroup.Gamma K ≤ Δ) (hΔH : Δ ≤ H) :
    let _instAlg : Algebra
        (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
        (MeromorphicFunction (Δ.map sl2zToPSL2R).CompactifiedQuotient) :=
      (Subgroup.compactifiedQuotientComap
        (Subgroup.map_mono (f := sl2zToPSL2R) hΔH)).toRingHom.toAlgebra
    FiniteDimensional
        (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
        (MeromorphicFunction (Δ.map sl2zToPSL2R).CompactifiedQuotient) ∧
      Module.finrank
          (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
          (MeromorphicFunction (Δ.map sl2zToPSL2R).CompactifiedQuotient) =
        Δ.withCenter.relIndex H.withCenter := by
  intro _instAlg
  let ι_H := Subgroup.compactifiedQuotientComap
    (Subgroup.map_mono (f := sl2zToPSL2R) (hK.trans hΔH))
  let ι_Δ := Subgroup.compactifiedQuotientComap (Subgroup.map_mono (f := sl2zToPSL2R) hK)
  let ι_HΔ := Subgroup.compactifiedQuotientComap (Subgroup.map_mono (f := sl2zToPSL2R) hΔH)
  have hcomp := comap_comp_eq hK hΔH
  have instFinActH : Finite (actionSubgroup K H) := finite_actionSubgroup K H
  have instFinActΔ : Finite (actionSubgroup K Δ) := finite_actionSubgroup K Δ
  have hfin_K : FiniteDimensional ι_H.fieldRange
      (MeromorphicFunction
        ((_root_.CongruenceSubgroup.Gamma K).map sl2zToPSL2R).CompactifiedQuotient) := by
    rw [← fixedField_actionSubgroup_eq_fieldRange (hK.trans hΔH)]
    exact IntermediateField.finiteDimensional_fixedField (actionSubgroup K H)
  let eH := ι_H.equivFieldRange
  let eΔ := ι_Δ.equivFieldRange
  have hle : ι_H.fieldRange ≤ ι_Δ.fieldRange := by
    rintro _ ⟨x, rfl⟩
    exact ⟨ι_HΔ x, congrArg (· x) hcomp⟩
  let _instAlgRange : Algebra ι_H.fieldRange ι_Δ.fieldRange :=
    RingHom.toAlgebra (Subsemiring.inclusion hle)
  have htower : IsScalarTower ι_H.fieldRange ι_Δ.fieldRange
      (MeromorphicFunction
        ((_root_.CongruenceSubgroup.Gamma K).map sl2zToPSL2R).CompactifiedQuotient) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have instFinRange : FiniteDimensional ι_H.fieldRange ι_Δ.fieldRange :=
    Module.Finite.left ι_H.fieldRange ι_Δ.fieldRange
      (MeromorphicFunction
        ((_root_.CongruenceSubgroup.Gamma K).map sl2zToPSL2R).CompactifiedQuotient)
  let _instAlgHRange : Algebra
      (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient) ι_H.fieldRange :=
    RingHom.toAlgebra eH.toRingHom
  let _instAlgFΔ : Algebra
      (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient) ι_Δ.fieldRange :=
    RingHom.toAlgebra ((Subsemiring.inclusion hle).comp eH.toRingHom)
  have htowerFH : IsScalarTower
      (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
      ι_H.fieldRange ι_Δ.fieldRange :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let eFH : (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient) ≃ₗ[
      MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient] ι_H.fieldRange :=
    { toEquiv := eH.toEquiv
      map_add' := map_add eH
      map_smul' := fun r y ↦ by
        change eH (r * y) = eH r * eH y
        rw [map_mul] }
  let eFΔ : (MeromorphicFunction (Δ.map sl2zToPSL2R).CompactifiedQuotient) ≃ₗ[
      MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient] ι_Δ.fieldRange :=
    { toEquiv := eΔ.toEquiv
      map_add' := map_add eΔ
      map_smul' := fun r y ↦ by
        change eΔ (ι_HΔ r * y) = (Subsemiring.inclusion hle (eH r)) * eΔ y
        rw [map_mul]
        congr 1
        apply Subtype.ext
        change ι_Δ (ι_HΔ r) = ι_H r
        exact congrArg (· r) hcomp }
  have instFinH : FiniteDimensional
      (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient) ι_H.fieldRange :=
    Module.Finite.equiv eFH
  have instFinΔ : FiniteDimensional
      (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient) ι_Δ.fieldRange :=
    Module.Finite.trans ι_H.fieldRange ι_Δ.fieldRange
  refine ⟨Module.Finite.equiv eFΔ.symm, ?_⟩
  have hfin_H : Module.finrank ι_H.fieldRange
      (MeromorphicFunction
        ((_root_.CongruenceSubgroup.Gamma K).map sl2zToPSL2R).CompactifiedQuotient) =
      Nat.card (actionSubgroup K H) := by
    rw [← fixedField_actionSubgroup_eq_fieldRange (hK.trans hΔH)]
    exact Subgroup.finrank_fixedField_eq_card (actionSubgroup K H)
  have hfin_Δ : Module.finrank ι_Δ.fieldRange
      (MeromorphicFunction
        ((_root_.CongruenceSubgroup.Gamma K).map sl2zToPSL2R).CompactifiedQuotient) =
      Nat.card (actionSubgroup K Δ) := by
    rw [← fixedField_actionSubgroup_eq_fieldRange hK]
    exact Subgroup.finrank_fixedField_eq_card (actionSubgroup K Δ)
  have hmul := Module.finrank_mul_finrank ι_H.fieldRange ι_Δ.fieldRange
    (MeromorphicFunction
      ((_root_.CongruenceSubgroup.Gamma K).map sl2zToPSL2R).CompactifiedQuotient)
  rw [hfin_Δ, hfin_H] at hmul
  have hcard_H : Nat.card (actionSubgroup K H) =
      Δ.withCenter.relIndex H.withCenter * Nat.card (actionSubgroup K Δ) := by
    have _instNormH := normal_gamma_withCenter_subgroupOf K H
    have _instNormΔ := normal_gamma_withCenter_subgroupOf K Δ
    have heH := Nat.card_congr (quotientWithCenterEquivActionSubgroup (hK.trans hΔH)).toEquiv
    have heΔ := Nat.card_congr (quotientWithCenterEquivActionSubgroup hK).toEquiv
    have hK_Δ : (_root_.CongruenceSubgroup.Gamma K).withCenter ≤ Δ.withCenter := withCenter_mono hK
    have hΔ_H : Δ.withCenter ≤ H.withCenter := withCenter_mono hΔH
    have hrel : (_root_.CongruenceSubgroup.Gamma K).withCenter.relIndex H.withCenter =
        Δ.withCenter.relIndex H.withCenter *
          (_root_.CongruenceSubgroup.Gamma K).withCenter.relIndex Δ.withCenter :=
      (Subgroup.relIndex_mul_relIndex _ _ _ hK_Δ hΔ_H).symm.trans (Nat.mul_comm _ _)
    change ((_root_.CongruenceSubgroup.Gamma K).withCenter.subgroupOf H.withCenter).index =
        Δ.withCenter.relIndex H.withCenter *
          ((_root_.CongruenceSubgroup.Gamma K).withCenter.subgroupOf Δ.withCenter).index at hrel
    rw [Subgroup.index_eq_card, Subgroup.index_eq_card, heH, heΔ] at hrel
    exact hrel
  have hpos : 0 < Nat.card (actionSubgroup K Δ) := Nat.card_pos
  have hfin_range : Module.finrank ι_H.fieldRange ι_Δ.fieldRange =
      Δ.withCenter.relIndex H.withCenter := by
    rw [hcard_H] at hmul
    exact Nat.mul_right_cancel hpos hmul
  have hrankH : Module.finrank
      (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient) ι_H.fieldRange = 1 :=
    (LinearEquiv.finrank_eq eFH).symm.trans (Module.finrank_self _)
  have hmulRange := Module.finrank_mul_finrank
    (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient) ι_H.fieldRange ι_Δ.fieldRange
  rw [hrankH, one_mul] at hmulRange
  rw [LinearEquiv.finrank_eq eFΔ, ← hmulRange, hfin_range]

/-- For `Γ(K) ≤ Δ ≤ H`, `ℂ(X_Δ)` is finite-dimensional over `ℂ(X_H)` via
`compactifiedQuotientComap`. -/
theorem finiteDimensional_meromorphicFunction_of_le {K : ℕ} [NeZero K]
    {Δ H : Subgroup SL(2, ℤ)} [Δ.FiniteIndex] [H.FiniteIndex]
    (hK : _root_.CongruenceSubgroup.Gamma K ≤ Δ) (hΔH : Δ ≤ H) :
    let _instAlg : Algebra
        (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
        (MeromorphicFunction (Δ.map sl2zToPSL2R).CompactifiedQuotient) :=
      (Subgroup.compactifiedQuotientComap
        (Subgroup.map_mono (f := sl2zToPSL2R) hΔH)).toRingHom.toAlgebra
    FiniteDimensional
      (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
      (MeromorphicFunction (Δ.map sl2zToPSL2R).CompactifiedQuotient) :=
  (finiteDimensional_and_finrank_of_le hK hΔH).1

/-- In characteristic zero, every finite congruence cover `ℂ(X_Δ) / ℂ(X_H)` is separable. -/
theorem isSeparable_meromorphicFunction_of_le {K : ℕ} [NeZero K]
    {Δ H : Subgroup SL(2, ℤ)} [Δ.FiniteIndex] [H.FiniteIndex]
    (hK : _root_.CongruenceSubgroup.Gamma K ≤ Δ) (hΔH : Δ ≤ H) :
    let _instAlg : Algebra
        (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
        (MeromorphicFunction (Δ.map sl2zToPSL2R).CompactifiedQuotient) :=
      (Subgroup.compactifiedQuotientComap
        (Subgroup.map_mono (f := sl2zToPSL2R) hΔH)).toRingHom.toAlgebra
    Algebra.IsSeparable
      (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
      (MeromorphicFunction (Δ.map sl2zToPSL2R).CompactifiedQuotient) := by
  intro _instAlg
  have _instFin : FiniteDimensional
      (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
      (MeromorphicFunction (Δ.map sl2zToPSL2R).CompactifiedQuotient) :=
    finiteDimensional_meromorphicFunction_of_le hK hΔH
  have _instChar0 : CharZero (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient) :=
    _root_.charZero_of_injective_algebraMap
      (algebraMap ℂ (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)).injective
  exact inferInstance

/-- **Degree equals projective subgroup index**: for `Γ(K) ≤ Δ ≤ H`,
`[ℂ(X_Δ) : ℂ(X_H)] = [H·{±I} : Δ·{±I}]`. -/
theorem finrank_meromorphicFunction_of_le {K : ℕ} [NeZero K]
    {Δ H : Subgroup SL(2, ℤ)} [Δ.FiniteIndex] [H.FiniteIndex]
    (hK : _root_.CongruenceSubgroup.Gamma K ≤ Δ) (hΔH : Δ ≤ H) :
    let _instAlg : Algebra
        (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
        (MeromorphicFunction (Δ.map sl2zToPSL2R).CompactifiedQuotient) :=
      (Subgroup.compactifiedQuotientComap
        (Subgroup.map_mono (f := sl2zToPSL2R) hΔH)).toRingHom.toAlgebra
    Module.finrank
        (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
        (MeromorphicFunction (Δ.map sl2zToPSL2R).CompactifiedQuotient) =
      Δ.withCenter.relIndex H.withCenter :=
  (finiteDimensional_and_finrank_of_le hK hΔH).2

end PaperLib.CongruenceSubgroup

end
