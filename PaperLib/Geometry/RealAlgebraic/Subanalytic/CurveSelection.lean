/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.AnalyticOMinimality.GabrielovSubanalytic
public import PaperLib.Analysis.AnalyticOMinimality.PowerField.AnalyticStruct
public import PaperLib.Geometry.Complex.Analytic.AnalyticSet
public import PaperLib.Geometry.RealAlgebraic.Subanalytic.Basic
public import PaperLib.Geometry.RealAlgebraic.Subanalytic.DefinableBridge

import PaperLib.Analysis.AnalyticOMinimality.ExpansionBridge.Basic
import PaperLib.Analysis.AnalyticOMinimality.PowerField.Puiseux
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Analytic Curve Selection Lemma for Subanalytic Sets

Proves the real-analytic curve selection lemma (Łojasiewicz–Milnor) for definable sets in the
restricted-analytic o-minimal structure `ℝ_an` and for subanalytic sets in arbitrary
finite-dimensional real normed spaces, together with corollaries for semianalytic, real-analytic,
and complex-analytic sets, a cusp illustration, and a sharpness counterexample showing that the
flat exponential graph `{(x, exp (-x⁻¹)) | x > 0}` admits no real-analytic curve selection at `0`
and is therefore not subanalytic at `0`.

All proofs depend only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `PaperLib.Subanalytic.isDefinable_analytic_of_isDefinable_restrictedAnalytic`: every set
  definable in `Real.restrictedAnalyticOMinimalStructure` is definable in
  `Real.analyticOMinimalStructure`.
* `PaperLib.Subanalytic.exists_analytic_curve_selection_of_isDefinable_analytic`,
  `PaperLib.Subanalytic.exists_analytic_curve_selection_of_isDefinable_restrictedAnalytic`:
  real-analytic curve selection for `ℝ_an`-definable sets in `Fin n → ℝ`.
* `PaperLib.Subanalytic.SubanalyticAt.exists_isSubanalytic_bounded_inter`: local reduction of
  `SubanalyticAt S x₀` to a bounded globally subanalytic intersection `S ∩ U`.
* `PaperLib.Subanalytic.SubanalyticAt.exists_analytic_curve_selection`,
  `PaperLib.Subanalytic.SubanalyticAt.exists_analytic_curve_selection_ne`,
  `PaperLib.Subanalytic.IsSubanalytic.exists_analytic_curve_selection`,
  `PaperLib.Subanalytic.IsSubanalytic.exists_analytic_curve_selection_ne`: real-analytic curve
  selection for local and global subanalytic sets in finite-dimensional real normed spaces.
* `PaperLib.Subanalytic.SubanalyticAt.of_complexAnalyticAt`,
  `PaperLib.Subanalytic.exists_analytic_curve_selection_of_semianalyticAt`,
  `PaperLib.Subanalytic.exists_analytic_curve_selection_of_semianalyticAt_ne`,
  `PaperLib.Subanalytic.exists_analytic_curve_selection_of_realAnalyticAt`,
  `PaperLib.Subanalytic.exists_analytic_curve_selection_of_realAnalyticAt_ne`,
  `PaperLib.Subanalytic.exists_analytic_curve_selection_of_complexAnalyticAt`,
  `PaperLib.Subanalytic.exists_analytic_curve_selection_of_complexAnalyticAt_ne`: corollaries for
  semianalytic, real-analytic, and complex-analytic sets.
* `PaperLib.Subanalytic.subanalyticAt_cusp_zero`,
  `PaperLib.Subanalytic.exists_analytic_curve_selection_cusp`,
  `PaperLib.Subanalytic.zero_mem_closure_expNegInvGraph`,
  `PaperLib.Subanalytic.not_exists_analytic_curve_selection_expNegInvGraph`,
  `PaperLib.Subanalytic.not_subanalyticAt_expNegInvGraph_zero`: non-degenerate cusp witness and
  flat exponential sharpness counterexample.

## Formalization notes

None.
-/

public section

open Filter PaperLib.Geometry.Complex.Analytic Set Topology

namespace PaperLib

namespace Subanalytic

/-! ### 1. Bridge from `restrictedAnalyticOMinimalStructure` to `analyticOMinimalStructure` -/

/-- Every set definable in `Real.restrictedAnalyticOMinimalStructure` is definable in
`Real.analyticOMinimalStructure`. -/
theorem isDefinable_analytic_of_isDefinable_restrictedAnalytic {n : ℕ} {S : Set (Fin n → ℝ)}
    (hS : Real.restrictedAnalyticOMinimalStructure.IsDefinable S) :
    Real.analyticOMinimalStructure.IsDefinable S := by
  rw [Real.OMinimalStructure.isDefinable_iff,
    Real.mem_restrictedAnalyticOMinimalStructure_definableSets_iff] at hS
  exact FirstOrder.Language.isDefinable_of_hasExistentialDefinableElimination
    Real.hasExistentialDefinableElimination_restrictedAnalytic
    Real.analyticOMinimalStructure_isExpansion_restrictedAnalyticFamily hS

/-! ### 2. Analytic Curve Selection for `ℝ_an`-Definable Sets -/

private lemma isDefinable_iInter_fin {D : Real.OMinimalStructure} {m k : ℕ}
    {A : Fin k → Set (Fin m → ℝ)} (hA : ∀ j, D.IsDefinable (A j)) :
    D.IsDefinable (⋂ j : Fin k, A j) := by
  have hfin : ∀ s : Finset (Fin k), D.IsDefinable (⋂ j ∈ s, A j) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      simpa using Real.OMinimalStructure.IsDefinable.univ D m
    | @insert a s _ ih =>
      have heq : (⋂ j ∈ insert a s, A j) = A a ∩ (⋂ j ∈ s, A j) := by
        ext x
        simp
      rw [heq]
      exact (hA a).inter ih
  have heq : (⋂ j : Fin k, A j) = ⋂ j ∈ (Finset.univ : Finset (Fin k)), A j := by
    ext x
    simp
  rw [heq]
  exact hfin Finset.univ

private lemma isDefinable_poly_lt (D : Real.OMinimalStructure) {m : ℕ}
    (P Q : MvPolynomial (Fin m) ℝ) :
    D.IsDefinable {x : Fin m → ℝ | MvPolynomial.eval x P < MvPolynomial.eval x Q} := by
  have heq : {x : Fin m → ℝ | MvPolynomial.eval x P < MvPolynomial.eval x Q} =
      {x : Fin m → ℝ | MvPolynomial.eval x Q ≤ MvPolynomial.eval x P}ᶜ := by
    ext x
    simp [not_le]
  rw [heq]
  exact (Real.OMinimalStructure.IsDefinable.poly_le D Q P).compl

private lemma tendsto_pow_nhdsGT_zero {K : ℕ} (hK : 0 < K) :
    Tendsto (fun s : ℝ ↦ s ^ K) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have hcont : Continuous (fun s : ℝ ↦ s ^ K) := continuous_pow K
    simpa [zero_pow hK.ne'] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  · exact eventually_nhdsWithin_of_forall fun s hs ↦ pow_pos hs K

/-- **Analytic Curve Selection Lemma for `ℝ_an`-Definable Sets**: if `S ⊆ ℝ^n` is definable in
`Real.analyticOMinimalStructure` and `x₀ ∈ closure S`, then there exist `ε > 0` and a curve
`γ : ℝ → Fin n → ℝ` real-analytic at `0` with `γ 0 = x₀` and `γ s ∈ S` for all `s ∈ (0, ε)`. -/
theorem exists_analytic_curve_selection_of_isDefinable_analytic {n : ℕ}
    {S : Set (Fin n → ℝ)} (hS : Real.analyticOMinimalStructure.IsDefinable S)
    {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ _root_.closure S) :
    ∃ (ε : ℝ) (γ : ℝ → Fin n → ℝ),
      0 < ε ∧ AnalyticAt ℝ γ 0 ∧ γ 0 = x₀ ∧ ∀ s ∈ Set.Ioo 0 ε, γ s ∈ S := by
  let i₀ : Fin (1 + n) := Fin.castAdd n 0
  let W : Set (Fin (1 + n) → ℝ) :=
    {z | 0 < z i₀ ∧ (fun j : Fin n ↦ z (Fin.natAdd 1 j)) ∈ S ∧
      ∀ j : Fin n, |z (Fin.natAdd 1 j) - x₀ j| < z i₀}
  have hW : Real.analyticOMinimalStructure.IsDefinable W := by
    have h1 : Real.analyticOMinimalStructure.IsDefinable {z : Fin (1 + n) → ℝ | 0 < z i₀} :=
      Real.OMinimalStructure.IsDefinable.const_lt_coord Real.analyticOMinimalStructure 0 i₀
    have h2 : Real.analyticOMinimalStructure.IsDefinable
        {z : Fin (1 + n) → ℝ | (fun j : Fin n ↦ z (Fin.natAdd 1 j)) ∈ S} :=
      hS.preimage_coord (Fin.natAdd 1)
    have h3 : Real.analyticOMinimalStructure.IsDefinable
        {z : Fin (1 + n) → ℝ | ∀ j : Fin n, |z (Fin.natAdd 1 j) - x₀ j| < z i₀} := by
      have hcoord : ∀ j : Fin n, Real.analyticOMinimalStructure.IsDefinable
          {z : Fin (1 + n) → ℝ | |z (Fin.natAdd 1 j) - x₀ j| < z i₀} := fun j ↦ by
        have hlo : Real.analyticOMinimalStructure.IsDefinable
            {z : Fin (1 + n) → ℝ | x₀ j < z i₀ + z (Fin.natAdd 1 j)} := by
          have heq : {z : Fin (1 + n) → ℝ |
              MvPolynomial.eval z (MvPolynomial.C (x₀ j)) <
              MvPolynomial.eval z (MvPolynomial.X i₀ + MvPolynomial.X (Fin.natAdd 1 j))} =
              {z : Fin (1 + n) → ℝ | x₀ j < z i₀ + z (Fin.natAdd 1 j)} := by
            ext z
            simp [MvPolynomial.eval_add, MvPolynomial.eval_X, MvPolynomial.eval_C]
          rw [← heq]
          exact isDefinable_poly_lt Real.analyticOMinimalStructure
            (MvPolynomial.C (x₀ j)) (MvPolynomial.X i₀ + MvPolynomial.X (Fin.natAdd 1 j))
        have hhi : Real.analyticOMinimalStructure.IsDefinable
            {z : Fin (1 + n) → ℝ | z (Fin.natAdd 1 j) < z i₀ + x₀ j} := by
          have heq : {z : Fin (1 + n) → ℝ |
              MvPolynomial.eval z (MvPolynomial.X (Fin.natAdd 1 j)) <
              MvPolynomial.eval z (MvPolynomial.X i₀ + MvPolynomial.C (x₀ j))} =
              {z : Fin (1 + n) → ℝ | z (Fin.natAdd 1 j) < z i₀ + x₀ j} := by
            ext z
            simp [MvPolynomial.eval_add, MvPolynomial.eval_X, MvPolynomial.eval_C]
          rw [← heq]
          exact isDefinable_poly_lt Real.analyticOMinimalStructure
            (MvPolynomial.X (Fin.natAdd 1 j)) (MvPolynomial.X i₀ + MvPolynomial.C (x₀ j))
        have heq : {z : Fin (1 + n) → ℝ | |z (Fin.natAdd 1 j) - x₀ j| < z i₀} =
            {z : Fin (1 + n) → ℝ | x₀ j < z i₀ + z (Fin.natAdd 1 j)} ∩
            {z : Fin (1 + n) → ℝ | z (Fin.natAdd 1 j) < z i₀ + x₀ j} := by
          ext z
          simp only [mem_ofPred_eq, mem_inter_iff, abs_lt]
          constructor <;> intro ⟨ha, hb⟩ <;> constructor <;> linarith
        rw [heq]
        exact hlo.inter hhi
      have heq : {z : Fin (1 + n) → ℝ | ∀ j : Fin n, |z (Fin.natAdd 1 j) - x₀ j| < z i₀} =
          ⋂ j : Fin n, {z : Fin (1 + n) → ℝ | |z (Fin.natAdd 1 j) - x₀ j| < z i₀} := by
        ext z
        simp
      rw [heq]
      exact isDefinable_iInter_fin hcoord
    have heq : W = {z : Fin (1 + n) → ℝ | 0 < z i₀} ∩
        ({z : Fin (1 + n) → ℝ | (fun j : Fin n ↦ z (Fin.natAdd 1 j)) ∈ S} ∩
        {z : Fin (1 + n) → ℝ | ∀ j : Fin n, |z (Fin.natAdd 1 j) - x₀ j| < z i₀}) := by
      ext z
      simp [W]
    rw [heq]
    exact h1.inter (h2.inter h3)
  obtain ⟨K, hK_pos, hK⟩ := Real.exists_uniform_puiseux_witness_of_isDefinable_analytic hW
  have hg_puis : ∀ _ : Fin 1, Real.IsPuiseuxWith 1 (fun t : ℝ ↦ t) := fun _ ↦
    Real.isPuiseuxWith_id one_pos
  have hev_ex : ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ y : Fin n → ℝ,
      Fin.append (fun _ : Fin 1 ↦ t) y ∈ W := by
    refine eventually_nhdsWithin_of_forall fun t ht ↦ ?_
    obtain ⟨y, hyS, hydist⟩ := Metric.mem_closure_iff.mp hx₀ t ht
    rw [dist_comm] at hydist
    refine ⟨y, ?_, ?_, ?_⟩
    · simpa [i₀, Fin.append_left] using ht
    · have hright : (fun j : Fin n ↦ Fin.append (fun _ : Fin 1 ↦ t) y (Fin.natAdd 1 j)) = y := by
        funext j
        exact Fin.append_right (fun _ : Fin 1 ↦ t) y j
      simpa [hright] using hyS
    · intro j
      have hj : dist (y j) (x₀ j) < t := (dist_pi_lt_iff ht).mp hydist j
      rw [Real.dist_eq] at hj
      simpa [i₀, Fin.append_left, Fin.append_right] using hj
  obtain ⟨y, hy_puis, hy_mem⟩ := hK 1 one_pos hg_puis hev_ex
  have hy_S : ∀ᶠ t : ℝ in 𝓝[>] 0, (fun j : Fin n ↦ y j t) ∈ S := by
    filter_upwards [hy_mem] with t ht
    have hright : (fun j : Fin n ↦
        Fin.append (fun _ : Fin 1 ↦ t) (fun j ↦ y j t) (Fin.natAdd 1 j)) =
        (fun j ↦ y j t) := by
      funext j
      exact Fin.append_right (fun _ : Fin 1 ↦ t) (fun j ↦ y j t) j
    simpa [W, hright] using ht.2.1
  have hy_tend : ∀ j : Fin n, Tendsto (y j) (𝓝[>] 0) (𝓝 (x₀ j)) := by
    intro j
    rw [Metric.tendsto_nhds]
    intro δ hδ
    have hlt : ∀ᶠ t : ℝ in 𝓝[>] 0, t < δ :=
      (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).eventually (gt_mem_nhds hδ)
    filter_upwards [hy_mem, hlt] with t ht htδ
    have hj : |y j t - x₀ j| < t := by
      simpa [W, i₀, Fin.append_left, Fin.append_right] using ht.2.2 j
    rw [Real.dist_eq]
    exact hj.trans htδ
  have hu_ex : ∀ j : Fin n, ∃ u : ℝ → ℝ,
      AnalyticAt ℝ u 0 ∧ u 0 = x₀ j ∧ ∀ᶠ s : ℝ in 𝓝[>] 0, y j (s ^ K) = u s := fun j ↦ by
    have hpuis : Real.IsPuiseuxWith K (y j) := by
      simpa [one_mul] using hy_puis j
    exact hpuis.exists_analyticAt_pow_of_tendsto (hy_tend j)
  choose u hu_an hu_zero hu_eq using hu_ex
  have hev_eq : ∀ᶠ s : ℝ in 𝓝[>] 0, (fun j : Fin n ↦ y j (s ^ K)) = (fun j : Fin n ↦ u j s) := by
    have hall : ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ j : Fin n, y j (s ^ K) = u j s :=
      eventually_all.mpr hu_eq
    filter_upwards [hall] with s hs
    exact funext hs
  have hev_pow_S : ∀ᶠ s : ℝ in 𝓝[>] 0, (fun j : Fin n ↦ y j (s ^ K)) ∈ S :=
    (tendsto_pow_nhdsGT_zero hK_pos).eventually hy_S
  have hev_u_S : ∀ᶠ s : ℝ in 𝓝[>] 0, (fun j : Fin n ↦ u j s) ∈ S := by
    filter_upwards [hev_pow_S, hev_eq] with s hs heq
    rwa [← heq]
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_u_S
  obtain ⟨ε, hε, hε_mem⟩ := hev_u_S
  refine ⟨ε, fun s j ↦ u j s, hε, analyticAt_pi_iff.mpr hu_an, funext hu_zero, ?_⟩
  intro s hs
  have hdist : dist s 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]
    exact hs.2
  exact hε_mem hdist hs.1

/-- **Analytic Curve Selection Lemma for Restricted-Analytic Definable Sets**: if `S ⊆ ℝ^n` is
definable in `Real.restrictedAnalyticOMinimalStructure` and `x₀ ∈ closure S`, then there exist
`ε > 0` and a curve `γ : ℝ → Fin n → ℝ` real-analytic at `0` with `γ 0 = x₀` and `γ s ∈ S` for all
`s ∈ (0, ε)`. -/
theorem exists_analytic_curve_selection_of_isDefinable_restrictedAnalytic {n : ℕ}
    {S : Set (Fin n → ℝ)} (hS : Real.restrictedAnalyticOMinimalStructure.IsDefinable S)
    {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ _root_.closure S) :
    ∃ (ε : ℝ) (γ : ℝ → Fin n → ℝ),
      0 < ε ∧ AnalyticAt ℝ γ 0 ∧ γ 0 = x₀ ∧ ∀ s ∈ Set.Ioo 0 ε, γ s ∈ S :=
  exists_analytic_curve_selection_of_isDefinable_analytic
    (isDefinable_analytic_of_isDefinable_restrictedAnalytic hS) hx₀

/-! ### 3. Analytic Curve Selection for Subanalytic Sets in Finite-Dimensional Normed Spaces -/

private lemma isSubanalytic_openBox {n : ℕ} (c : Fin n → ℝ) (r : ℝ) :
    IsSubanalytic (Set.pi Set.univ fun i : Fin n ↦ Set.Ioo (c i - r) (c i + r)) := by
  have heq : (Set.pi Set.univ fun i : Fin n ↦ Set.Ioo (c i - r) (c i + r)) =
      ⋂ i : Fin n,
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i) ⁻¹'
          Set.Ioo (c i - r) (c i + r) := by
    ext x
    simp
  rw [heq]
  exact IsSubanalytic.iInter fun i ↦
    ContinuousLinearMap.isSubanalytic_preimage
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i) isSubanalytic_Ioo

/-- Every set subanalytic at `x₀` in a finite-dimensional real normed space admits a bounded open
neighborhood `U` of `x₀` such that `S ∩ U` is globally subanalytic. -/
theorem SubanalyticAt.exists_isSubanalytic_bounded_inter {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {S : Set E} {x₀ : E} (hS : SubanalyticAt S x₀) :
    ∃ U : Set E, IsOpen U ∧ x₀ ∈ U ∧ Bornology.IsBounded U ∧ IsSubanalytic (S ∩ U) := by
  let n : ℕ := Module.finrank ℝ E
  let e : E ≃L[ℝ] (Fin n → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℝ).symm
  obtain ⟨V, hV_sub, hV_open, hx₀V⟩ := eventually_nhds_iff.mp hS.eventually
  have heV_open : IsOpen (e '' V) := e.toHomeomorph.isOpenMap V hV_open
  have hex₀V : e x₀ ∈ e '' V := ⟨x₀, hx₀V, rfl⟩
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp heV_open (e x₀) hex₀V
  let r : ℝ := δ / 2
  have hr_pos : 0 < r := half_pos hδ_pos
  let B₀ : Set (Fin n → ℝ) := Set.pi Set.univ fun i ↦ Set.Ioo (e x₀ i - r) (e x₀ i + r)
  have hB₀_open : IsOpen B₀ := isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo
  have hB₀_mem : e x₀ ∈ B₀ := fun i _ ↦ ⟨by linarith, by linarith⟩
  have hB₀_sub_closedBall : B₀ ⊆ Metric.closedBall (e x₀) r := by
    intro y hy
    rw [Metric.mem_closedBall, dist_pi_le_iff hr_pos.le]
    intro i
    rw [Real.dist_eq, abs_le]
    have hi := hy i (mem_univ i)
    constructor <;> linarith [hi.1, hi.2]
  have hB₀_bdd : Bornology.IsBounded B₀ :=
    Metric.isBounded_closedBall.subset hB₀_sub_closedBall
  have hclB₀_sub : _root_.closure B₀ ⊆ e '' V := by
    refine (closure_minimal hB₀_sub_closedBall Metric.isClosed_closedBall).trans ?_
    refine (Metric.closedBall_subset_ball (half_lt_self hδ_pos)).trans hδ_sub
  have hB₀_suban : IsSubanalytic B₀ := isSubanalytic_openBox (e x₀) r
  let U : Set E := e ⁻¹' B₀
  refine ⟨U, hB₀_open.preimage e.continuous, hB₀_mem, ?_, ?_⟩
  · have hU_eq : U = e.symm '' B₀ := by
      ext x
      simp [U, mem_image, e.symm_apply_eq]
    rw [hU_eq]
    exact e.symm.toContinuousLinearMap.lipschitzWith.isBounded_image hB₀_bdd
  · rw [isSubanalytic_iff]
    intro x
    by_cases hx : x ∈ _root_.closure U
    · have hex : e x ∈ _root_.closure B₀ := by
        have hcl : _root_.closure U = e ⁻¹' _root_.closure B₀ :=
          (e.toHomeomorph.preimage_closure B₀).symm
        rwa [hcl] at hx
      obtain ⟨y, hyV, hey⟩ := hclB₀_sub hex
      have hxy : y = x := e.injective hey
      subst hxy
      exact (hV_sub y hyV).inter
        ((ContinuousLinearMap.isSubanalytic_preimage e.toContinuousLinearMap
          hB₀_suban).subanalyticAt y)
    · have hdisj : (S ∩ U) =ᶠ[𝓝 x] (∅ : Set E) := by
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with z hz
        exact ⟨fun ⟨_, hzU⟩ ↦ hz (subset_closure hzU), False.elim⟩
      exact subanalyticAt_empty.congr_nhds hdisj.symm

/-- **Analytic Curve Selection Lemma for Local Subanalytic Sets**: if `S` is a subset of a
finite-dimensional real normed space `E` that is subanalytic at `x₀ ∈ closure S`, then there exist
`ε > 0` and a curve `γ : ℝ → E` real-analytic at `0` with `γ 0 = x₀` and `γ s ∈ S` for all
`s ∈ (0, ε)`. -/
theorem SubanalyticAt.exists_analytic_curve_selection {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {S : Set E} {x₀ : E}
    (hS : SubanalyticAt S x₀) (hx₀ : x₀ ∈ _root_.closure S) :
    ∃ (ε : ℝ) (γ : ℝ → E),
      0 < ε ∧ AnalyticAt ℝ γ 0 ∧ γ 0 = x₀ ∧ ∀ s ∈ Set.Ioo 0 ε, γ s ∈ S := by
  obtain ⟨U, hU_open, hx₀U, hU_bdd, hSU_suban⟩ := hS.exists_isSubanalytic_bounded_inter
  let n : ℕ := Module.finrank ℝ E
  let e : E ≃L[ℝ] (Fin n → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℝ).symm
  let T : Set (Fin n → ℝ) := e '' (S ∩ U)
  have hT_suban : IsSubanalytic T :=
    (ContinuousLinearEquiv.isSubanalytic_image_iff e).mpr hSU_suban
  have hT_bdd : Bornology.IsBounded T :=
    e.toContinuousLinearMap.lipschitzWith.isBounded_image (hU_bdd.subset inter_subset_right)
  have hT_def : Real.restrictedAnalyticOMinimalStructure.IsDefinable T :=
    Bornology.IsBounded.isDefinable_restrictedAnalytic_of_isSubanalytic hT_bdd hT_suban
  have hx₀_SU : x₀ ∈ _root_.closure (S ∩ U) := by
    rw [mem_closure_iff]
    intro W hW hx₀W
    obtain ⟨y, ⟨hyW, hyU⟩, hyS⟩ :=
      mem_closure_iff.mp hx₀ (W ∩ U) (hW.inter hU_open) ⟨hx₀W, hx₀U⟩
    exact ⟨y, hyW, hyS, hyU⟩
  have hex₀_T : e x₀ ∈ _root_.closure T := by
    have hcl : e '' _root_.closure (S ∩ U) = _root_.closure (e '' (S ∩ U)) :=
      e.toHomeomorph.image_closure (S ∩ U)
    rw [← hcl]
    exact ⟨x₀, hx₀_SU, rfl⟩
  obtain ⟨ε, γ₀, hε, hγ₀_an, hγ₀_zero, hγ₀_mem⟩ :=
    exists_analytic_curve_selection_of_isDefinable_restrictedAnalytic hT_def hex₀_T
  refine ⟨ε, fun s ↦ e.symm (γ₀ s), hε,
    (e.symm.toContinuousLinearMap.analyticAt (γ₀ 0)).comp hγ₀_an, by simp [hγ₀_zero], ?_⟩
  intro s hs
  obtain ⟨y, ⟨hyS, _⟩, hy_eq⟩ := hγ₀_mem s hs
  dsimp only
  rw [← hy_eq, e.symm_apply_apply]
  exact hyS

/-- **Non-Constant Analytic Curve Selection Lemma for Local Subanalytic Sets**: if `S` is a subset
of a finite-dimensional real normed space `E` that is subanalytic at `x₀ ∈ closure (S \ {x₀})`,
then there exist `ε > 0` and a curve `γ : ℝ → E` real-analytic at `0` with `γ 0 = x₀` and
`γ s ∈ S` and `γ s ≠ x₀` for all `s ∈ (0, ε)`. -/
theorem SubanalyticAt.exists_analytic_curve_selection_ne {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {S : Set E} {x₀ : E}
    (hS : SubanalyticAt S x₀) (hx₀ : x₀ ∈ _root_.closure (S \ {x₀})) :
    ∃ (ε : ℝ) (γ : ℝ → E),
      0 < ε ∧ AnalyticAt ℝ γ 0 ∧ γ 0 = x₀ ∧ ∀ s ∈ Set.Ioo 0 ε, γ s ∈ S ∧ γ s ≠ x₀ := by
  have hS' : SubanalyticAt (S \ {x₀}) x₀ :=
    hS.sdiff ((isSubanalytic_singleton x₀).subanalyticAt x₀)
  obtain ⟨ε, γ, hε, hγ_an, hγ_zero, hγ_mem⟩ := hS'.exists_analytic_curve_selection hx₀
  refine ⟨ε, γ, hε, hγ_an, hγ_zero, fun s hs ↦ ?_⟩
  simpa [Set.mem_sdiff, mem_singleton_iff] using hγ_mem s hs

/-- **Analytic Curve Selection Lemma for Globally Subanalytic Sets**. -/
theorem IsSubanalytic.exists_analytic_curve_selection {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {S : Set E} {x₀ : E}
    (hS : IsSubanalytic S) (hx₀ : x₀ ∈ _root_.closure S) :
    ∃ (ε : ℝ) (γ : ℝ → E),
      0 < ε ∧ AnalyticAt ℝ γ 0 ∧ γ 0 = x₀ ∧ ∀ s ∈ Set.Ioo 0 ε, γ s ∈ S :=
  (hS.subanalyticAt x₀).exists_analytic_curve_selection hx₀

/-- **Non-Constant Analytic Curve Selection Lemma for Globally Subanalytic Sets**. -/
theorem IsSubanalytic.exists_analytic_curve_selection_ne {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {S : Set E} {x₀ : E}
    (hS : IsSubanalytic S) (hx₀ : x₀ ∈ _root_.closure (S \ {x₀})) :
    ∃ (ε : ℝ) (γ : ℝ → E),
      0 < ε ∧ AnalyticAt ℝ γ 0 ∧ γ 0 = x₀ ∧ ∀ s ∈ Set.Ioo 0 ε, γ s ∈ S ∧ γ s ≠ x₀ :=
  (hS.subanalyticAt x₀).exists_analytic_curve_selection_ne hx₀

/-! ### 4. Corollaries for Semianalytic, Real-Analytic, and Complex-Analytic Sets -/

/-- Every set complex-analytic at `x₀` in a complex normed space is subanalytic at `x₀` for the
underlying real normed-space structure. -/
theorem SubanalyticAt.of_complexAnalyticAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {S : Set E} {x₀ : E} (hS : ComplexAnalyticAt S x₀) :
    SubanalyticAt S x₀ :=
  SubanalyticAt.of_realAnalyticAt
    (TauCeti.realAnalyticAt_def.mpr hS.exists_real_analyticOnNhd_eq_zero)

/-- Analytic curve selection for semianalytic sets. -/
theorem exists_analytic_curve_selection_of_semianalyticAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {S : Set E} {x₀ : E}
    (hS : TauCeti.SemianalyticAt S x₀) (hx₀ : x₀ ∈ _root_.closure S) :
    ∃ (ε : ℝ) (γ : ℝ → E),
      0 < ε ∧ AnalyticAt ℝ γ 0 ∧ γ 0 = x₀ ∧ ∀ s ∈ Set.Ioo 0 ε, γ s ∈ S :=
  (SubanalyticAt.of_semianalyticAt hS).exists_analytic_curve_selection hx₀

/-- Non-constant analytic curve selection for semianalytic sets. -/
theorem exists_analytic_curve_selection_of_semianalyticAt_ne {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {S : Set E} {x₀ : E}
    (hS : TauCeti.SemianalyticAt S x₀) (hx₀ : x₀ ∈ _root_.closure (S \ {x₀})) :
    ∃ (ε : ℝ) (γ : ℝ → E),
      0 < ε ∧ AnalyticAt ℝ γ 0 ∧ γ 0 = x₀ ∧ ∀ s ∈ Set.Ioo 0 ε, γ s ∈ S ∧ γ s ≠ x₀ :=
  (SubanalyticAt.of_semianalyticAt hS).exists_analytic_curve_selection_ne hx₀

/-- Analytic curve selection for real-analytic sets. -/
theorem exists_analytic_curve_selection_of_realAnalyticAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {S : Set E} {x₀ : E}
    (hS : TauCeti.RealAnalyticAt S x₀) (hx₀ : x₀ ∈ _root_.closure S) :
    ∃ (ε : ℝ) (γ : ℝ → E),
      0 < ε ∧ AnalyticAt ℝ γ 0 ∧ γ 0 = x₀ ∧ ∀ s ∈ Set.Ioo 0 ε, γ s ∈ S :=
  (SubanalyticAt.of_realAnalyticAt hS).exists_analytic_curve_selection hx₀

/-- Non-constant analytic curve selection for real-analytic sets. -/
theorem exists_analytic_curve_selection_of_realAnalyticAt_ne {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {S : Set E} {x₀ : E}
    (hS : TauCeti.RealAnalyticAt S x₀) (hx₀ : x₀ ∈ _root_.closure (S \ {x₀})) :
    ∃ (ε : ℝ) (γ : ℝ → E),
      0 < ε ∧ AnalyticAt ℝ γ 0 ∧ γ 0 = x₀ ∧ ∀ s ∈ Set.Ioo 0 ε, γ s ∈ S ∧ γ s ≠ x₀ :=
  (SubanalyticAt.of_realAnalyticAt hS).exists_analytic_curve_selection_ne hx₀

/-- Analytic curve selection for complex-analytic sets (producing a real-analytic curve in the
underlying finite-dimensional real normed space). -/
theorem exists_analytic_curve_selection_of_complexAnalyticAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℝ E] {S : Set E} {x₀ : E}
    (hS : ComplexAnalyticAt S x₀) (hx₀ : x₀ ∈ _root_.closure S) :
    ∃ (ε : ℝ) (γ : ℝ → E),
      0 < ε ∧ AnalyticAt ℝ γ 0 ∧ γ 0 = x₀ ∧ ∀ s ∈ Set.Ioo 0 ε, γ s ∈ S :=
  (SubanalyticAt.of_complexAnalyticAt hS).exists_analytic_curve_selection hx₀

/-- Non-constant analytic curve selection for complex-analytic sets. -/
theorem exists_analytic_curve_selection_of_complexAnalyticAt_ne {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℝ E] {S : Set E} {x₀ : E}
    (hS : ComplexAnalyticAt S x₀) (hx₀ : x₀ ∈ _root_.closure (S \ {x₀})) :
    ∃ (ε : ℝ) (γ : ℝ → E),
      0 < ε ∧ AnalyticAt ℝ γ 0 ∧ γ 0 = x₀ ∧ ∀ s ∈ Set.Ioo 0 ε, γ s ∈ S ∧ γ s ≠ x₀ :=
  (SubanalyticAt.of_complexAnalyticAt hS).exists_analytic_curve_selection_ne hx₀

/-! ### 5. Non-Degenerate Positive Witness (Cusp) and Sharpness Counterexample -/

/-- The punctured semicubical cusp `{(x, y) ∈ ℝ² | y² = x³ ∧ x > 0}` is subanalytic at the
origin. -/
theorem subanalyticAt_cusp_zero :
    SubanalyticAt {p : Fin 2 → ℝ | p 1 ^ 2 = p 0 ^ 3 ∧ 0 < p 0} 0 := by
  have hzero : TauCeti.RealAnalyticAt {p : Fin 2 → ℝ | p 1 ^ 2 - p 0 ^ 3 = 0} 0 := by
    have h1 : AnalyticAt ℝ (fun p : Fin 2 → ℝ ↦ p 1) 0 :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)).analyticAt 0
    have h0 : AnalyticAt ℝ (fun p : Fin 2 → ℝ ↦ p 0) 0 :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)).analyticAt 0
    exact ((h1.pow 2).sub (h0.pow 3)).realAnalyticAt_setOf_eq_zero
  have hpos : IsSubanalytic {p : Fin 2 → ℝ | 0 < p 0} := by
    have hIoi : IsSubanalytic (Set.Ioi (0 : ℝ)) := by
      have heq : Set.Ioi (0 : ℝ) = (Set.Iic (0 : ℝ))ᶜ := Set.compl_Iic.symm
      rw [heq]
      exact isSubanalytic_Iic.compl
    exact ContinuousLinearMap.isSubanalytic_preimage
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)) hIoi
  have heq : {p : Fin 2 → ℝ | p 1 ^ 2 = p 0 ^ 3 ∧ 0 < p 0} =
      {p : Fin 2 → ℝ | p 1 ^ 2 - p 0 ^ 3 = 0} ∩ {p : Fin 2 → ℝ | 0 < p 0} := by
    ext p
    simp [sub_eq_zero]
  rw [heq]
  exact (SubanalyticAt.of_realAnalyticAt hzero).inter (hpos.subanalyticAt 0)

/-- Non-degenerate application of curve selection to the singular semicubical cusp
`{(x, y) ∈ ℝ² | y² = x³ ∧ x > 0}` at the origin. -/
theorem exists_analytic_curve_selection_cusp :
    ∃ (ε : ℝ) (γ : ℝ → Fin 2 → ℝ),
      0 < ε ∧ AnalyticAt ℝ γ 0 ∧ γ 0 = 0 ∧
        ∀ s ∈ Set.Ioo 0 ε, γ s 1 ^ 2 = γ s 0 ^ 3 ∧ 0 < γ s 0 := by
  have hcl : (0 : Fin 2 → ℝ) ∈
      _root_.closure {p : Fin 2 → ℝ | p 1 ^ 2 = p 0 ^ 3 ∧ 0 < p 0} := by
    rw [Metric.mem_closure_iff]
    intro δ hδ
    let t : ℝ := min (δ / 2) (1 / 2)
    have ht_pos : 0 < t := lt_min (half_pos hδ) (by norm_num)
    have ht_lt : t < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
    have ht_le_one : t ≤ 1 := (min_le_right _ _).trans (by norm_num)
    refine ⟨![t ^ 2, t ^ 3], ⟨by simp; ring, by simpa using pow_pos ht_pos 2⟩, ?_⟩
    rw [dist_pi_lt_iff hδ]
    intro i
    fin_cases i
    · have h0 : dist (0 : ℝ) (t ^ 2) < δ := by
        rw [Real.dist_eq, zero_sub, abs_neg, abs_of_pos (pow_pos ht_pos 2)]
        nlinarith
      simpa using h0
    · have h1 : dist (0 : ℝ) (t ^ 3) < δ := by
        rw [Real.dist_eq, zero_sub, abs_neg, abs_of_pos (pow_pos ht_pos 3)]
        have hsq : t ^ 2 ≤ t := by nlinarith
        nlinarith
      simpa using h1
  exact subanalyticAt_cusp_zero.exists_analytic_curve_selection hcl

/-- The origin lies in the closure of the flat exponential graph
`{(x, exp (-x⁻¹)) ∈ ℝ² | x > 0}`. -/
theorem zero_mem_closure_expNegInvGraph :
    (0 : Fin 2 → ℝ) ∈
      _root_.closure {p : Fin 2 → ℝ | 0 < p 0 ∧ p 1 = Real.exp (-(p 0)⁻¹)} := by
  have htend : Tendsto (fun t : ℝ ↦ (![t, Real.exp (-t⁻¹)] : Fin 2 → ℝ)) (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_pi_nhds]
    intro i
    fin_cases i
    · have h0 : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) :=
        (tendsto_id : Tendsto (fun t : ℝ ↦ t) (𝓝 (0 : ℝ)) (𝓝 0)).mono_left nhdsWithin_le_nhds
      exact h0
    · have hinv : Tendsto (fun t : ℝ ↦ t⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
      have hneg : Tendsto (fun t : ℝ ↦ -t⁻¹) (𝓝[>] 0) atBot :=
        tendsto_neg_atTop_atBot.comp hinv
      exact Real.tendsto_exp_atBot.comp hneg
  exact mem_closure_of_tendsto htend
    (eventually_nhdsWithin_of_forall fun t ht ↦ ⟨ht, rfl⟩)

/-- **Sharpness counterexample**: the flat exponential graph `{(x, exp (-x⁻¹)) ∈ ℝ² | x > 0}`
admits no real-analytic curve selection at the origin. -/
theorem not_exists_analytic_curve_selection_expNegInvGraph :
    ¬ ∃ (ε : ℝ) (γ : ℝ → Fin 2 → ℝ),
      0 < ε ∧ AnalyticAt ℝ γ 0 ∧ γ 0 = 0 ∧
        ∀ s ∈ Set.Ioo 0 ε, 0 < γ s 0 ∧ γ s 1 = Real.exp (-(γ s 0)⁻¹) := by
  rintro ⟨ε, γ, hε, hγ_an, hγ_zero, hγ_mem⟩
  let f : ℝ → ℝ := fun s ↦ γ s 0
  let g : ℝ → ℝ := fun s ↦ γ s 1
  have hf_an : AnalyticAt ℝ f 0 := (analyticAt_pi_iff.mp hγ_an) 0
  have hg_an : AnalyticAt ℝ g 0 := (analyticAt_pi_iff.mp hγ_an) 1
  have hf0 : f 0 = 0 := congr_fun hγ_zero 0
  have hg_not_zero : ¬ ∀ᶠ s in 𝓝 (0 : ℝ), g s = 0 := by
    intro hzero
    rw [Metric.eventually_nhds_iff] at hzero
    obtain ⟨δ, hδ, hδ_eq⟩ := hzero
    let s : ℝ := min (ε / 2) (δ / 2)
    have hs_pos : 0 < s := lt_min (half_pos hε) (half_pos hδ)
    have hs_mem : s ∈ Set.Ioo 0 ε :=
      ⟨hs_pos, lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)⟩
    have hs_dist : dist s 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hs_pos]
      exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ)
    have hgs : g s = Real.exp (-(f s)⁻¹) := (hγ_mem s hs_mem).2
    have hgs0 : g s = 0 := hδ_eq hs_dist
    exact (Real.exp_pos _).ne' (hgs ▸ hgs0)
  obtain ⟨k, h, hh_an, hh0, hge⟩ :=
    (hg_an.exists_eventuallyEq_pow_smul_ne_zero_iff).mpr hg_not_zero
  -- Upper linear bound on `f` near `0⁺` from differentiability at `0`.
  have hderiv : HasDerivAt f (deriv f 0) 0 := hf_an.differentiableAt.hasDerivAt
  let C : ℝ := |deriv f 0| + 1
  have hC_pos : 0 < C := by positivity
  have hf_le : ∀ᶠ s : ℝ in 𝓝[>] 0, f s ≤ C * s := by
    have hslope : Tendsto (fun s : ℝ ↦ (f s - f 0) / s) (𝓝[≠] 0) (𝓝 (deriv f 0)) :=
      (hasDerivAt_iff_tendsto_slope.mp hderiv).congr fun s ↦ by
        simp [slope_def_field]
    have hlt : ∀ᶠ s : ℝ in 𝓝[>] 0, (f s - f 0) / s < C := by
      have hC_gt : deriv f 0 < C := lt_of_le_of_lt (le_abs_self _) (lt_add_one _)
      have hmono : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ) :=
        nhdsWithin_mono 0 fun _ (h : (0 : ℝ) < _) ↦ h.ne'
      exact (hslope.mono_left hmono).eventually (gt_mem_nhds hC_gt)
    filter_upwards [hlt, self_mem_nhdsWithin] with s hs hs_pos
    rw [hf0, sub_zero] at hs
    exact le_of_lt ((div_lt_iff₀ hs_pos).mp hs)
  -- Compare `h s = g s / s ^ k` against `Real.exp (-(C * s)⁻¹) / s ^ k → 0`.
  have hgt_mem : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < f s ∧ g s = Real.exp (-(f s)⁻¹) := by
    have hlt : ∀ᶠ s : ℝ in 𝓝[>] 0, s < ε :=
      (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).eventually (gt_mem_nhds hε)
    filter_upwards [self_mem_nhdsWithin, hlt] with s hs_pos hs_lt
    exact hγ_mem s ⟨hs_pos, hs_lt⟩
  have hdiv_le : ∀ᶠ s : ℝ in 𝓝[>] 0,
      0 ≤ h s ∧ h s ≤ C ^ k * ((C * s)⁻¹ ^ k * Real.exp (-(C * s)⁻¹)) := by
    filter_upwards [hge.filter_mono nhdsWithin_le_nhds, hf_le, hgt_mem,
      self_mem_nhdsWithin] with s hgs hfC ⟨hf_pos, hge_exp⟩ hs_pos
    have hsk_pos : 0 < s ^ k := pow_pos hs_pos k
    have hgs' : g s = s ^ k * h s := by simpa [sub_zero, smul_eq_mul] using hgs
    have hhs_eq : h s = g s / s ^ k := by
      rw [hgs', mul_div_cancel_left₀ _ hsk_pos.ne']
    have hinv_le : (C * s)⁻¹ ≤ (f s)⁻¹ := inv_anti₀ hf_pos hfC
    have hexp_le : Real.exp (-(f s)⁻¹) ≤ Real.exp (-(C * s)⁻¹) :=
      Real.exp_le_exp.mpr (neg_le_neg hinv_le)
    have hpow_eq : C ^ k * (C * s)⁻¹ ^ k = (s ^ k)⁻¹ := by
      rw [mul_inv, mul_pow, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hC_pos.ne', one_pow,
        one_mul, inv_pow]
    refine ⟨?_, ?_⟩
    · rw [hhs_eq, hge_exp]
      exact div_nonneg (Real.exp_pos _).le hsk_pos.le
    · rw [hhs_eq, hge_exp, div_eq_mul_inv, ← hpow_eq, mul_comm (Real.exp _), mul_assoc]
      have hs0 : 0 < s := hs_pos
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hexp_le (by positivity)) (by positivity)
  have hright_tend : Tendsto (fun s : ℝ ↦ C ^ k * ((C * s)⁻¹ ^ k * Real.exp (-(C * s)⁻¹)))
      (𝓝[>] 0) (𝓝 0) := by
    have hCs : Tendsto (fun s : ℝ ↦ C * s) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have h0 : Tendsto (fun s : ℝ ↦ C * s) (𝓝 (0 : ℝ)) (𝓝 (C * 0)) :=
          (tendsto_const_nhds (x := C)).mul tendsto_id
        simpa using h0.mono_left nhdsWithin_le_nhds
      · exact eventually_nhdsWithin_of_forall fun s hs ↦ mul_pos hC_pos hs
    have hu : Tendsto (fun s : ℝ ↦ (C * s)⁻¹) (𝓝[>] 0) atTop :=
      tendsto_inv_nhdsGT_zero.comp hCs
    have hmain : Tendsto (fun s : ℝ ↦ (C * s)⁻¹ ^ k * Real.exp (-(C * s)⁻¹)) (𝓝[>] 0) (𝓝 0) :=
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp hu
    simpa using (tendsto_const_nhds (x := C ^ k)).mul hmain
  have hh_tend_zero : Tendsto h (𝓝[>] 0) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hright_tend
      (hdiv_le.mono fun _ hp ↦ hp.1) (hdiv_le.mono fun _ hp ↦ hp.2)
  have hh_tend_h0 : Tendsto h (𝓝[>] 0) (𝓝 (h 0)) :=
    hh_an.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  exact hh0 (tendsto_nhds_unique hh_tend_h0 hh_tend_zero)

/-- As an immediate consequence of curve selection, the flat exponential graph
`{(x, exp (-x⁻¹)) ∈ ℝ² | x > 0}` is not subanalytic at the origin. -/
theorem not_subanalyticAt_expNegInvGraph_zero :
    ¬ SubanalyticAt {p : Fin 2 → ℝ | 0 < p 0 ∧ p 1 = Real.exp (-(p 0)⁻¹)} 0 := fun hS ↦
  not_exists_analytic_curve_selection_expNegInvGraph
    (hS.exists_analytic_curve_selection zero_mem_closure_expNegInvGraph)

end Subanalytic

end PaperLib
