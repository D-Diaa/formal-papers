/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.RankinSelberg.AdelicSliceDecay

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.RestrictedProduct.TopologicalSpace
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Separation.Basic

/-!
# Rapid Cusp Decay and Global Boundedness of Smoothed Cusp Forms

Under standard Lean axioms, building on
`PaperLib.NumberTheory.Automorphic.RankinSelberg.AdelicSliceDecay`, this module proves
uniform rapid decay of
smoothed cusp forms $F_{\psi, K_f}(x)$ with respect to both the Mahler quotient height
$\mathcal{M}_n(g)$ and the contragredient Mahler height $\mathcal{M}_n({}^t g^{-1})$, together with
global boundedness on $\mathrm{GL}_n(\mathbb{A}_F)$:

1. **Rapid cusp decay and global boundedness of smoothed cusp forms**:
   `AutomorphicForm.norm_smoothCuspForm_le_mahlerHeight_inv_pow` and
   `AutomorphicForm.exists_bound_smoothCuspForm`.

## Main declarations

- `AutomorphicForm.norm_smoothCuspForm_le_mahlerHeight_inv_pow`,
  `AutomorphicForm.exists_bound_smoothCuspForm`.

## Source clarifications

None.
-/

public noncomputable section

open Complex Filter Function IsDedekindDomain MeasureTheory Matrix NumberField Set Topology
open NumberField.AdelicTheta.Global
open TauCeti TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
open scoped BigOperators ENNReal Matrix MatrixGroups NNReal
open scoped NumberField NumberField.AdeleRing NumberField.AdelicTheta.Global Pointwise
open scoped RestrictedProduct nonZeroDivisors

open AutomorphicForm
namespace PaperLib
namespace AutomorphicForm.RankinSelberg

section RapidCuspDecay

private lemma exists_descended_twoBlock_profile {F : Type*} [Field F] [NumberField F] {n r : ℕ}
    (hr1 : 1 ≤ r) (hrn : r < n)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ω : HeckeCharacter F} {π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H}
    (hπ : IsUnitaryCuspidalAutomorphicRep ω π)
    {ψ : ArchMixedMat F n → ℂ} (hψ : IsAdmissibleArchBump ψ)
    {Kf : Subgroup (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))} (hKf : IsOpenCompactSubgroup Kf)
    (x : H) (g₀ : GL (Fin n) (AdeleRing (𝓞 F) F)) :
    let _ : MeasurableSpace (AdelicAddQuotient F) := borel (AdelicAddQuotient F)
    ∃ Ψ_idx : (Fin r × Fin (n - r) → AdelicAddQuotient F) → ℂ,
      (∀ X : Fin r × Fin (n - r) → AdeleRing (𝓞 F) F,
        Ψ_idx (fun p ↦ QuotientAddGroup.mk (X p)) =
          smoothCuspForm ω π ψ Kf x (twoBlockUnipotentGL hrn.le X * g₀)) ∧
      Continuous Ψ_idx ∧
      (∫ q, Ψ_idx q
        ∂Measure.pi (fun _ : Fin r × Fin (n - r) ↦ adelicAddQuotientProbMeasure F)) = 0 := by
  let _ : MeasurableSpace (AdelicAddQuotient F) := borel (AdelicAddQuotient F)
  have hunip_ad_cont : Continuous (twoBlockUnipotentGL hrn.le :
      (Fin r × Fin (n - r) → AdeleRing (𝓞 F) F) → GL (Fin n) (AdeleRing (𝓞 F) F)) :=
    continuous_twoBlockUnipotentGL hrn.le
  have hall_rat : ∀ X₁ X₂ : Fin r × Fin (n - r) → AdeleRing (𝓞 F) F,
      (∀ p : Fin r × Fin (n - r),
        QuotientAddGroup.leftRel (AdeleRing.principalSubgroup (𝓞 F) F) (X₁ p) (X₂ p)) →
      smoothCuspForm ω π ψ Kf x (twoBlockUnipotentGL hrn.le X₁ * g₀) =
        smoothCuspForm ω π ψ Kf x (twoBlockUnipotentGL hrn.le X₂ * g₀) := by
    intro X₁ X₂ hrel
    have hex_q : ∀ p : Fin r × Fin (n - r),
        ∃ q_p : F, X₂ p = algebraMap F (AdeleRing (𝓞 F) F) q_p + X₁ p := by
      intro p
      obtain ⟨q_p, hq_p⟩ := QuotientAddGroup.leftRel_apply.mp (hrel p)
      exact ⟨q_p, by
        calc X₂ p = (-X₁ p + X₂ p) + X₁ p := by abel
          _ = algebraMap F (AdeleRing (𝓞 F) F) q_p + X₁ p := by rw [← hq_p]⟩
    choose q_vec hq_vec using hex_q
    have hX₂ : X₂ = (fun p ↦ algebraMap F (AdeleRing (𝓞 F) F) (q_vec p)) + X₁ :=
      funext fun p ↦ hq_vec p
    have hrat_v : twoBlockUnipotentGL hrn.le (fun p ↦ algebraMap F (AdeleRing (𝓞 F) F) (q_vec p)) =
        rationalGLHom (𝓞 F) F n (twoBlockUnipotentGL hrn.le q_vec) := by
      apply Units.ext
      refine Matrix.ext fun i j ↦ ?_
      rw [twoBlockUnipotentGL_val_apply, rationalGLHom_val_apply, twoBlockUnipotentGL_val_apply]
      by_cases hij : i = j
      · subst hij
        by_cases hi : i.1 < r
        · have hj : ¬(r ≤ i.1) := by omega
          simp only [↓reduceIte, hi, hj, ↓reduceDIte, add_zero, map_one]
        · simp only [↓reduceIte, hi, ↓reduceDIte, add_zero, map_one]
      · simp only [hij, ↓reduceIte, zero_add]
        by_cases hi : i.1 < r
        · by_cases hj : r ≤ j.1
          · simp only [hi, hj, ↓reduceDIte]
          · simp only [hi, hj, ↓reduceDIte, map_zero]
        · simp only [hi, ↓reduceDIte, map_zero]
    rw [hX₂, twoBlockUnipotentGL_add, mul_assoc, hrat_v, smoothCuspForm_rationalGL_mul hπ hψ hKf]
  let Ψ_idx : (Fin r × Fin (n - r) → AdelicAddQuotient F) → ℂ := fun q ↦
    smoothCuspForm ω π ψ Kf x (twoBlockUnipotentGL hrn.le (fun p ↦ Quotient.out (q p)) * g₀)
  have hΨ_mk : ∀ X : Fin r × Fin (n - r) → AdeleRing (𝓞 F) F,
      Ψ_idx (fun p ↦ QuotientAddGroup.mk (X p)) =
        smoothCuspForm ω π ψ Kf x (twoBlockUnipotentGL hrn.le X * g₀) := by
    intro X
    dsimp only [Ψ_idx]
    refine hall_rat _ X fun p ↦ QuotientAddGroup.leftRel_apply.mpr (QuotientAddGroup.eq.mp ?_)
    exact QuotientAddGroup.out_eq' (QuotientAddGroup.mk (X p) : AdelicAddQuotient F)
  have hΨ_cont : Continuous Ψ_idx := by
    have hq_pi : Topology.IsQuotientMap
        (fun (X : Fin r × Fin (n - r) → AdeleRing (𝓞 F) F) (p : Fin r × Fin (n - r)) ↦
          (QuotientAddGroup.mk (X p) : AdelicAddQuotient F)) := by
      have hopen_mk : IsOpenMap
          (QuotientAddGroup.mk : AdeleRing (𝓞 F) F → AdelicAddQuotient F) :=
        QuotientAddGroup.isOpenQuotientMap_mk.isOpenMap
      refine IsOpenMap.isQuotientMap ?_
        (continuous_pi fun p ↦ continuous_quot_mk.comp (continuous_apply p))
        (fun q ↦ ⟨fun p ↦ Quotient.out (q p), funext fun p ↦ QuotientAddGroup.out_eq' (q p)⟩)
      intro U hU
      rw [isOpen_pi_iff] at hU ⊢
      intro q ⟨X, hXU, hXq⟩
      subst hXq
      obtain ⟨J, V_p, hVp_op, hbox⟩ := hU X hXU
      refine ⟨J, fun p ↦ QuotientAddGroup.mk '' V_p p,
        fun p hp ↦ ⟨hopen_mk _ (hVp_op p hp).1, ⟨X p, (hVp_op p hp).2, rfl⟩⟩, ?_⟩
      intro q' hq'
      have hex_y : ∀ p : Fin r × Fin (n - r), ∃ y_p : AdeleRing (𝓞 F) F,
          (p ∈ J → y_p ∈ V_p p) ∧ (QuotientAddGroup.mk y_p : AdelicAddQuotient F) = q' p := by
        intro p
        by_cases hp : p ∈ J
        · obtain ⟨y_p, hy_p, hy_eq⟩ := hq' p hp
          exact ⟨y_p, fun _ ↦ hy_p, hy_eq⟩
        · exact ⟨Quotient.out (q' p), fun h ↦ absurd h hp, QuotientAddGroup.out_eq' (q' p)⟩
      choose y_vec hy_in hy_mk using hex_y
      exact ⟨y_vec, hbox (fun p hp ↦ hy_in p hp), funext hy_mk⟩
    rw [hq_pi.continuous_iff]
    have hcomp_eq : Ψ_idx ∘ (fun (X : Fin r × Fin (n - r) → AdeleRing (𝓞 F) F)
          (p : Fin r × Fin (n - r)) ↦ (QuotientAddGroup.mk (X p) : AdelicAddQuotient F)) =
        fun X ↦ smoothCuspForm ω π ψ Kf x (twoBlockUnipotentGL hrn.le X * g₀) :=
      funext hΨ_mk
    rw [hcomp_eq]
    exact (continuous_smoothCuspForm hπ hψ hKf x).comp (hunip_ad_cont.mul continuous_const)
  exact ⟨Ψ_idx, hΨ_mk, hΨ_cont, integral_twoBlockUnipotent_eq_zero hr1 hrn hπ hψ hKf x g₀⟩

private lemma norm_telescope_pi_le_sum {F : Type*} [Field F] [NumberField F] (K : ℕ)
    (Φ : (Fin K → AdelicAddQuotient F) → ℂ) (hΦ_cont : Continuous Φ) :
    let _ : MeasurableSpace (AdelicAddQuotient F) := borel (AdelicAddQuotient F)
    (∫ q_fin, Φ q_fin ∂Measure.pi (fun _ : Fin K ↦ adelicAddQuotientProbMeasure F)) = 0 →
    ∀ B : Fin K → ℝ,
      (∀ (l : Fin K) (p_pr : Fin l.1 → AdelicAddQuotient F),
        ‖Φ (fun i : Fin K ↦ if h : i.1 < l.1 then p_pr ⟨i.1, h⟩ else 0) -
          ∫ z : AdelicAddQuotient F,
            Φ (fun i : Fin K ↦
              if h : i.1 < l.1 then p_pr ⟨i.1, h⟩
              else if i.1 = l.1 then z else 0)
            ∂adelicAddQuotientProbMeasure F‖ ≤ B l) →
      ‖Φ (fun _ ↦ 0)‖ ≤ ∑ l : Fin K, B l := by
  let _ : MeasurableSpace (AdelicAddQuotient F) := borel (AdelicAddQuotient F)
  have _ : BorelSpace (AdelicAddQuotient F) := ⟨rfl⟩
  have _ : IsProbabilityMeasure (adelicAddQuotientProbMeasure F) :=
    isProbabilityMeasure_adelicAddQuotientProbMeasure F
  have _ : SecondCountableTopology (AdelicAddQuotient F) := by
    have _ : SecondCountableTopology (AdeleRing (𝓞 F) F) := secondCountableTopology_adeleRing F
    exact QuotientAddGroup.isOpenQuotientMap_mk.secondCountableTopology
  have _ : IsClosed (AdeleRing.principalSubgroup (𝓞 F) F : Set (AdeleRing (𝓞 F) F)) :=
    (AdeleRing.principalSubgroup (𝓞 F) F).isClosed_of_discreteTopology
  have _ : T2Space (AdelicAddQuotient F) := by
    have _ : T3Space (AdelicAddQuotient F) :=
      QuotientAddGroup.instT3Space (AdeleRing.principalSubgroup (𝓞 F) F)
    infer_instance
  have _ : IsProbabilityMeasure (adelicAddQuotientProbMeasure F) :=
    isProbabilityMeasure_adelicAddQuotientProbMeasure F
  dsimp only
  intro hint_Φ_zero B hpt
  have htel := pi_prob_telescope_sum (adelicAddQuotientProbMeasure F) (0 : AdelicAddQuotient F)
    K hΦ_cont
  rw [hint_Φ_zero, sub_zero] at htel
  rw [htel]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
  have hslice_c : Continuous (fun p_pr : Fin l.1 → AdelicAddQuotient F ↦
      Φ (fun i : Fin K ↦ if h : i.1 < l.1 then p_pr ⟨i.1, h⟩ else 0) -
        ∫ z : AdelicAddQuotient F,
          Φ (fun i : Fin K ↦
            if h : i.1 < l.1 then p_pr ⟨i.1, h⟩
            else if i.1 = l.1 then z else 0)
          ∂adelicAddQuotientProbMeasure F) := by
    have hc1 : Continuous (fun p_pr : Fin l.1 → AdelicAddQuotient F ↦
        Φ (fun i : Fin K ↦ if h : i.1 < l.1 then p_pr ⟨i.1, h⟩ else 0)) := by
      have hg1 : Continuous (fun (p_pr : Fin l.1 → AdelicAddQuotient F)
          (i : Fin K) ↦ if h : i.1 < l.1 then p_pr ⟨i.1, h⟩ else 0) := by
        refine continuous_pi fun i ↦ ?_
        by_cases h : i.1 < l.1
        · simp only [h, ↓reduceDIte]
          exact continuous_apply (⟨i.1, h⟩ : Fin l.1)
        · simp only [h, ↓reduceDIte]
          exact continuous_const
      exact hΦ_cont.comp hg1
    have hc_j : Continuous (fun r_p : (Fin l.1 → AdelicAddQuotient F) × AdelicAddQuotient F ↦
        Φ (fun i : Fin K ↦
          if h : i.1 < l.1 then r_p.1 ⟨i.1, h⟩
          else if i.1 = l.1 then r_p.2 else 0)) := by
      have hg2 : Continuous (fun (r_p : (Fin l.1 → AdelicAddQuotient F) × AdelicAddQuotient F)
          (i : Fin K) ↦
          if h : i.1 < l.1 then r_p.1 ⟨i.1, h⟩
          else if i.1 = l.1 then r_p.2 else 0) := by
        refine continuous_pi fun i ↦ ?_
        by_cases h : i.1 < l.1
        · simp only [h, ↓reduceDIte]
          exact (continuous_apply (⟨i.1, h⟩ : Fin l.1)).comp continuous_fst
        · by_cases heq : i.1 = l.1
          · simp only [heq, lt_irrefl, ↓reduceDIte, ↓reduceIte]
            exact continuous_snd
          · simp only [h, ↓reduceDIte, heq, ↓reduceIte]
            exact continuous_const
      exact hΦ_cont.comp hg2
    obtain ⟨B_j, hB_j⟩ := isCompact_univ.bddAbove_image (continuous_norm.comp hc_j).continuousOn
    have hc2 : Continuous (fun p_pr : Fin l.1 → AdelicAddQuotient F ↦
        ∫ z : AdelicAddQuotient F,
          Φ (fun i : Fin K ↦
            if h : i.1 < l.1 then p_pr ⟨i.1, h⟩
            else if i.1 = l.1 then z else 0)
          ∂adelicAddQuotientProbMeasure F) :=
      continuous_iff_continuousAt.mpr fun _ ↦
        MeasureTheory.tendsto_integral_filter_of_norm_le_const
          (Filter.Eventually.of_forall fun _ ↦
            (hc_j.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
          ⟨B_j, Filter.Eventually.of_forall fun p_pr ↦
            Filter.Eventually.of_forall fun z ↦ hB_j ⟨(p_pr, z), Set.mem_univ _, rfl⟩⟩
          (Filter.Eventually.of_forall fun _ ↦
            (hc_j.comp (continuous_id.prodMk continuous_const)).continuousAt)
    exact hc1.sub hc2
  calc ‖∫ p_pr : Fin l.1 → AdelicAddQuotient F, _
          ∂Measure.pi (fun _ ↦ adelicAddQuotientProbMeasure F)‖
      ≤ ∫ p_pr : Fin l.1 → AdelicAddQuotient F, ‖_‖
          ∂Measure.pi (fun _ ↦ adelicAddQuotientProbMeasure F) :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ _ : Fin l.1 → AdelicAddQuotient F, B l
          ∂Measure.pi (fun _ ↦ adelicAddQuotientProbMeasure F) :=
        integral_mono
          ((continuous_norm.comp hslice_c).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
          (integrable_const _) (hpt l)
    _ = B l := by
        rw [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]

private lemma rapid_decay_twoBlock_at_index {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ω : HeckeCharacter F} {π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H}
    (hπ : IsUnitaryCuspidalAutomorphicRep ω π)
    {ψ : ArchMixedMat F n → ℂ} (hψ : IsAdmissibleArchBump ψ)
    {Kf : Subgroup (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))} (hKf : IsOpenCompactSubgroup Kf)
    {Ω_U Ω_K : Set (GL (Fin n) (AdeleRing (𝓞 F) F))}
    (hΩ_U_comp : IsCompact Ω_U) (hΩ_K_comp : IsCompact Ω_K)
    (hΩ_U_unip : ∀ u ∈ Ω_U, IsUpperUnipotent u)
    {c' : ℝ} (hc'_pos : 0 < c') (hc'_le : c' ≤ 1)
    (r : ℕ) (hr1 : 1 ≤ r) (hrn : r < n) (M : ℕ) :
    ∃ K_r : ℝ, 0 < K_r ∧
      ∀ (x : H) (u : GL (Fin n) (AdeleRing (𝓞 F) F)), u ∈ Ω_U →
      ∀ (k : GL (Fin n) (AdeleRing (𝓞 F) F)), k ∈ Ω_K →
      ∀ (t' : Fin n → ℝ≥0ˣ),
        t' ⟨n - 1, by omega⟩ = 1 →
        (∀ (s : ℕ) (hs : s + 1 < n),
          c' ≤ ((t' ⟨s, Nat.lt_of_succ_lt hs⟩ : ℝ≥0) : ℝ) / ((t' ⟨s + 1, hs⟩ : ℝ≥0) : ℝ)) →
        (∀ (s : ℕ) (hs : s + 1 < n),
          ((t' ⟨s, Nat.lt_of_succ_lt hs⟩ : ℝ≥0) : ℝ) / ((t' ⟨s + 1, hs⟩ : ℝ≥0) : ℝ) ≤
            ((t' ⟨r - 1, by omega⟩ : ℝ≥0) : ℝ) / ((t' ⟨r, hrn⟩ : ℝ≥0) : ℝ)) →
        1 ≤ ((t' ⟨r - 1, by omega⟩ : ℝ≥0) : ℝ) / ((t' ⟨r, hrn⟩ : ℝ≥0) : ℝ) →
        ‖smoothCuspForm ω π ψ Kf x (u * realArchDiagGL (F := F) t' * k)‖ ≤
          K_r * ((((t' ⟨r - 1, by omega⟩ : ℝ≥0) : ℝ) /
            ((t' ⟨r, hrn⟩ : ℝ≥0) : ℝ)) ^ (n * M))⁻¹ * ‖x‖ := by
  let eqvIdx : Fin r × Fin (n - r) ≃ Fin (r * (n - r)) := finProdFinEquiv
  let _ : MeasurableSpace (AdelicAddQuotient F) := borel (AdelicAddQuotient F)
  have _ : BorelSpace (AdelicAddQuotient F) := ⟨rfl⟩
  have _ : IsProbabilityMeasure (adelicAddQuotientProbMeasure F) :=
    isProbabilityMeasure_adelicAddQuotientProbMeasure F
  have _ : SecondCountableTopology (AdelicAddQuotient F) := by
    have _ : SecondCountableTopology (AdeleRing (𝓞 F) F) := secondCountableTopology_adeleRing F
    exact QuotientAddGroup.isOpenQuotientMap_mk.secondCountableTopology
  obtain ⟨D_F, hD_comp, hD_cov⟩ := exists_isCompact_forall_exists_sub_algebraMap_mem F
  let D₀ : Set (AdeleRing (𝓞 F) F) := insert 0 D_F
  have hD₀_comp : IsCompact D₀ := hD_comp.insert 0
  have h0_D₀ : (0 : AdeleRing (𝓞 F) F) ∈ D₀ := Or.inl rfl
  have hrep_Q : ∀ q : AdelicAddQuotient F, ∃ z ∈ D₀,
      (QuotientAddGroup.mk z : AdelicAddQuotient F) = q := by
    intro q
    obtain ⟨x_raw, rfl⟩ := QuotientAddGroup.mk_surjective q
    obtain ⟨r₀, hr₀⟩ := hD_cov x_raw
    refine ⟨x_raw - algebraMap F (AdeleRing (𝓞 F) F) r₀, Or.inr hr₀, ?_⟩
    rw [QuotientAddGroup.eq]
    exact ⟨r₀, by abel⟩
  choose repQ hrepQ_mem hrepQ_mk using hrep_Q
  choose K_p hKp_pos hKp_bnd using fun p : Fin r × Fin (n - r) ↦
    rapid_decay_twoBlock_single_coord hπ hψ hKf hΩ_U_comp hΩ_K_comp hΩ_U_unip
      hD₀_comp h0_D₀ (fun q ↦ ⟨repQ q, hrepQ_mem q, hrepQ_mk q⟩) hc'_pos hc'_le r hr1 hrn p M
  let K_r : ℝ := 1 + ∑ l : Fin (r * (n - r)), K_p (eqvIdx.symm l)
  have hKr_pos : 0 < K_r :=
    add_pos_of_pos_of_nonneg zero_lt_one
      (Finset.sum_nonneg fun l _ ↦ (hKp_pos (eqvIdx.symm l)).le)
  refine ⟨K_r, hKr_pos, fun x u hu_mem k hk_mem t' ht_last hrat hub hρ1 ↦ ?_⟩
  let g₀ := u * realArchDiagGL (F := F) t' * k
  let ρ : ℝ := ((t' ⟨r - 1, by omega⟩ : ℝ≥0) : ℝ) / ((t' ⟨r, hrn⟩ : ℝ≥0) : ℝ)
  have : 0 < ρ := zero_lt_one.trans_le hρ1
  obtain ⟨Ψ_idx, hΨ_mk, hΨ_cont, hint_Ψ_zero⟩ :=
    exists_descended_twoBlock_profile hr1 hrn hπ hψ hKf x g₀
  let Φ : (Fin (r * (n - r)) → AdelicAddQuotient F) → ℂ :=
    fun q_fin ↦ Ψ_idx (fun p ↦ q_fin (eqvIdx p))
  have hΦ_cont : Continuous Φ :=
    hΨ_cont.comp (continuous_pi fun p ↦ continuous_apply (eqvIdx p))
  have hint_Φ_zero : (∫ q_fin, Φ q_fin
      ∂Measure.pi (fun _ : Fin (r * (n - r)) ↦ adelicAddQuotientProbMeasure F)) = 0 := by
    have hmp := MeasureTheory.measurePreserving_piCongrLeft
      (fun _ : Fin (r * (n - r)) ↦ adelicAddQuotientProbMeasure F) eqvIdx
    have heq_f : ∀ q : Fin r × Fin (n - r) → AdelicAddQuotient F,
        Φ (MeasurableEquiv.piCongrLeft
          (fun _ : Fin (r * (n - r)) ↦ AdelicAddQuotient F) eqvIdx q) = Ψ_idx q := by
      intro q
      dsimp only [Φ]
      congr 1
      funext p
      rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
    rw [← hmp.integral_comp']
    simp_rw [heq_f]
    exact hint_Ψ_zero
  have hΦ0 : Φ (fun _ ↦ 0) = smoothCuspForm ω π ψ Kf x g₀ := by
    dsimp only [Φ]
    rw [show (fun _ : Fin r × Fin (n - r) ↦ (0 : AdelicAddQuotient F)) =
        fun p ↦ QuotientAddGroup.mk ((0 : Fin r × Fin (n - r) → AdeleRing (𝓞 F) F) p) from rfl,
      hΨ_mk, twoBlockUnipotentGL_zero, one_mul]
  have hsum_le : ‖Φ (fun _ ↦ 0)‖ ≤
      ∑ l : Fin (r * (n - r)), K_p (eqvIdx.symm l) * ((ρ ^ (n * M))⁻¹) * ‖x‖ := by
    refine norm_telescope_pi_le_sum (r * (n - r)) Φ hΦ_cont hint_Φ_zero _ fun l p_pr ↦ ?_
    let p_l : Fin r × Fin (n - r) := eqvIdx.symm l
    let X_prev : Fin r × Fin (n - r) → AdeleRing (𝓞 F) F := fun q ↦
      if h : (eqvIdx q).1 < l.1 then repQ (p_pr ⟨(eqvIdx q).1, h⟩) else 0
    have hX_prev_mem : ∀ q : Fin r × Fin (n - r), X_prev q ∈ D₀ := by
      intro q
      dsimp only [X_prev]
      by_cases h : (eqvIdx q).1 < l.1
      · simp only [h, ↓reduceDIte]
        exact hrepQ_mem _
      · simp only [h, ↓reduceDIte]
        exact h0_D₀
    have hbnd := hKp_bnd p_l x u hu_mem k hk_mem t' ht_last hrat hub hρ1 X_prev hX_prev_mem
    refine le_trans (le_of_eq (congrArg Norm.norm (congrArg₂ Sub.sub ?_ ?_))) hbnd
    · rw [← hΨ_mk X_prev]
      dsimp only [Φ]
      congr 1
      funext q
      dsimp only [X_prev]
      by_cases h : (eqvIdx q).1 < l.1
      · simp only [h, ↓reduceDIte, hrepQ_mk]
      · simp only [h, ↓reduceDIte, QuotientAddGroup.mk_zero]
    · refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
      obtain ⟨z_ad, rfl⟩ := QuotientAddGroup.mk_surjective z
      refine Eq.trans ?_ (hΨ_mk _)
      dsimp only [Φ]
      congr 1
      funext q
      rw [Pi.add_apply]
      dsimp only [X_prev]
      by_cases hlt : (eqvIdx q).1 < l.1
      · have hne : q ≠ p_l := by
          intro hqp
          subst hqp
          simp [p_l] at hlt
        rw [Pi.single_eq_of_ne hne, zero_add]
        simp only [hlt, ↓reduceDIte, hrepQ_mk]
      · by_cases heq_l : (eqvIdx q).1 = l.1
        · have hqp : q = p_l := eqvIdx.injective (Fin.ext (by simp [p_l, heq_l]))
          subst hqp
          simp only [Pi.single_eq_same, heq_l, lt_irrefl, ↓reduceDIte, ↓reduceIte, add_zero]
        · have hne : q ≠ p_l := fun hqp ↦ heq_l (by simp [hqp, p_l])
          rw [Pi.single_eq_of_ne hne]
          simp only [hlt, ↓reduceDIte, zero_add, heq_l, ↓reduceIte, QuotientAddGroup.mk_zero]
  rw [← hΦ0]
  calc ‖Φ (fun _ ↦ 0)‖
      ≤ ∑ l : Fin (r * (n - r)), K_p (eqvIdx.symm l) * ((ρ ^ (n * M))⁻¹) * ‖x‖ := hsum_le
    _ = (∑ l : Fin (r * (n - r)), K_p (eqvIdx.symm l)) * ((ρ ^ (n * M))⁻¹) * ‖x‖ := by
        rw [Finset.sum_mul, Finset.sum_mul]
    _ ≤ K_r * ((ρ ^ (n * M))⁻¹) * ‖x‖ := by
        dsimp only [K_r]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (norm_nonneg x)

private lemma single_factor_mahler_decay {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ω : HeckeCharacter F} {π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H}
    (hπ : IsUnitaryCuspidalAutomorphicRep ω π)
    {ψ : ArchMixedMat F n → ℂ} (hψ : IsAdmissibleArchBump ψ)
    {Kf : Subgroup (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))} (hKf : IsOpenCompactSubgroup Kf)
    (M : ℕ) :
    ∃ K_M : ℝ, 0 < K_M ∧ ∀ (x : H) (g : GL (Fin n) (AdeleRing (𝓞 F) F)),
      ‖smoothCuspForm ω π ψ Kf x g‖ ≤ K_M * (((mahlerHeight g) ^ M)⁻¹) * ‖x‖ := by
  have hn1 : 1 ≤ n := hπ.1
  have hω_shift : ω.shift = 0 := hπ.2.1
  have hω_norm_one : ∀ z : IdeleGroup (𝓞 F) F, ‖(ω (QuotientGroup.mk z) : ℂ)‖ = 1 := by
    intro z
    rw [HeckeCharacter.norm_apply_eq_rpow_shift, hω_shift, Real.rpow_zero]
  obtain ⟨c_n, Ω_U, Ω_K, hc_n, hΩ_U_comp, hΩ_K_comp, hΩ_U_unip, _, hsieg⟩ :=
    exists_siegel_representative F n
  let c' : ℝ := min c_n 1
  have hc'_pos : 0 < c' := lt_min hc_n zero_lt_one
  have hc'_le : c' ≤ 1 := min_le_right _ _
  let I_seg := Set.Icc (c' ^ n) 1
  have hcn_le1 : c' ^ n ≤ 1 := pow_le_one₀ hc'_pos.le hc'_le
  have hcn_pos : 0 < c' ^ n := pow_pos hc'_pos n
  let _ : CompactSpace I_seg := isCompact_iff_compactSpace.mp isCompact_Icc
  let coreDiag : (Fin n → I_seg) → GL (Fin n) (AdeleRing (𝓞 F) F) :=
    fun s_v ↦ realArchDiagGL (F := F) (fun i ↦
      Units.mk0 ⟨(s_v i).1, le_trans hcn_pos.le (s_v i).2.1⟩
        (NNReal.coe_ne_zero.mp (lt_of_lt_of_le hcn_pos (s_v i).2.1).ne'))
  have hcoreDiag_cont : Continuous coreDiag := by
    have hrad_c : Continuous (fun x : I_seg ↦
        (radialIdele F (Units.mk0 ⟨x.1, le_trans hcn_pos.le x.2.1⟩
          (NNReal.coe_ne_zero.mp (lt_of_lt_of_le hcn_pos x.2.1).ne')) : IdeleGroup (𝓞 F) F)) := by
      refine (radialIdele F).continuous.comp ?_
      rw [(Units.isEmbedding_embedProduct (M := ℝ≥0)).continuous_iff]
      have hv : Continuous (fun x : I_seg ↦ (⟨x.1, le_trans hcn_pos.le x.2.1⟩ : ℝ≥0)) :=
        continuous_subtype_val.subtype_mk _
      have hi : Continuous (fun x : I_seg ↦
          (((Units.mk0 (⟨x.1, le_trans hcn_pos.le x.2.1⟩ : ℝ≥0)
            (NNReal.coe_ne_zero.mp (lt_of_lt_of_le hcn_pos x.2.1).ne'))⁻¹ : ℝ≥0ˣ) : ℝ≥0)) := by
        have heq_i : (fun x : I_seg ↦
            (((Units.mk0 (⟨x.1, le_trans hcn_pos.le x.2.1⟩ : ℝ≥0)
              (NNReal.coe_ne_zero.mp (lt_of_lt_of_le hcn_pos x.2.1).ne'))⁻¹ : ℝ≥0ˣ) : ℝ≥0)) =
            fun x ↦ ⟨x.1⁻¹, inv_nonneg.mpr (le_trans hcn_pos.le x.2.1)⟩ :=
          funext fun x ↦ by
            apply NNReal.eq
            rw [Units.val_inv_eq_inv_val, NNReal.coe_inv]
            rfl
        rw [heq_i]
        exact (Continuous.inv₀ continuous_subtype_val
          fun x ↦ (lt_of_lt_of_le hcn_pos x.2.1).ne').subtype_mk _
      exact hv.prodMk (MulOpposite.continuous_op.comp hi)
    have hcd_eq : coreDiag = diagonalGL ∘ fun s_v : Fin n → I_seg ↦ fun i : Fin n ↦
        radialIdele F (Units.mk0 ⟨(s_v i).1, le_trans hcn_pos.le (s_v i).2.1⟩
          (NNReal.coe_ne_zero.mp (lt_of_lt_of_le hcn_pos (s_v i).2.1).ne')) := by
      funext s_v
      apply Units.ext
      rw [Function.comp_apply, coe_realArchDiagGL, coe_diagonalGL]
    rw [hcd_eq]
    exact continuous_diagonalGL.comp (continuous_pi fun i ↦ hrad_c.comp (continuous_apply i))
  let Ω_core_diag : Set (GL (Fin n) (AdeleRing (𝓞 F) F)) := Set.range coreDiag
  have hΩ_cd_comp : IsCompact Ω_core_diag := isCompact_range hcoreDiag_cont
  let Ω_core : Set (GL (Fin n) (AdeleRing (𝓞 F) F)) :=
    (fun q : (GL (Fin n) (AdeleRing (𝓞 F) F) × GL (Fin n) (AdeleRing (𝓞 F) F)) ×
        GL (Fin n) (AdeleRing (𝓞 F) F) ↦ q.1.1 * q.1.2 * q.2) ''
      ((Ω_U ×ˢ Ω_core_diag) ×ˢ Ω_K)
  have hΩ_core_comp : IsCompact Ω_core :=
    ((hΩ_U_comp.prod hΩ_cd_comp).prod hΩ_K_comp).image
      (((continuous_fst.comp continuous_fst).mul (continuous_snd.comp continuous_fst)).mul
        continuous_snd)
  obtain ⟨M_core, hM_core_pos, hM_core⟩ :=
    norm_smoothCuspForm_le_on_compact hπ hψ hKf hΩ_core_comp
  by_cases hn_eq1 : n = 1
  · refine ⟨M_core, hM_core_pos, fun x g ↦ ?_⟩
    obtain ⟨γ, u, t, k, hu_mem, hk_mem, hg_eq, _, hmah_g⟩ := hsieg g
    let i_last : Fin n := ⟨n - 1, Nat.sub_lt hn1 zero_lt_one⟩
    have hmah_1 : mahlerHeight g = 1 := by
      rw [(hmah_g hn1).2]
      subst hn_eq1
      have hi0 : (⟨1 - 1, by omega⟩ : Fin 1) = 0 := rfl
      rw [hi0, Fin.prod_univ_one, Nat.cast_one, inv_one, Real.rpow_one,
        div_self (NNReal.coe_ne_zero.mpr (t 0).ne_zero)]
    rw [hmah_1, one_pow, inv_one, mul_one]
    let t' : Fin n → ℝ≥0ˣ := fun i ↦ t i * (t i_last)⁻¹
    have ht'_eq1 : ∀ i : Fin n, t' i = 1 := by
      intro i
      have hi_eq : i = i_last := by
        apply Fin.ext
        dsimp only [i_last]
        omega
      rw [hi_eq]
      exact mul_inv_cancel (t i_last)
    have hsc_eq : realArchDiagGL (F := F) t =
        Matrix.GeneralLinearGroup.scalar (Fin n) (radialIdele F (t i_last)) *
          realArchDiagGL (F := F) t' := by
      apply Units.ext
      refine Matrix.ext fun i j ↦ ?_
      rw [Units.val_mul, coe_realArchDiagGL, coe_realArchDiagGL,
        Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Matrix.diagonal_mul_diagonal]
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.diagonal_apply_eq, ← Units.val_mul, ← map_mul]
        dsimp only [t']
        rw [mul_comm (t i_last), inv_mul_cancel_right]
      · simp [Matrix.diagonal_apply_ne _ hij]
    have hg_sp : g = Matrix.GeneralLinearGroup.scalar (Fin n) (radialIdele F (t i_last)) *
        (rationalGLHom (𝓞 F) F n γ * (u * realArchDiagGL (F := F) t' * k)) := by
      rw [hg_eq, hsc_eq]
      have hcomm_z : ∀ h : GL (Fin n) (AdeleRing (𝓞 F) F),
          h * Matrix.GeneralLinearGroup.scalar (Fin n) (radialIdele F (t i_last)) =
            Matrix.GeneralLinearGroup.scalar (Fin n) (radialIdele F (t i_last)) * h := by
        intro h
        apply Units.ext
        refine Matrix.ext fun a b ↦ ?_
        rw [Units.val_mul, Units.val_mul, Matrix.GeneralLinearGroup.coe_scalar,
          Matrix.scalar_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
        exact mul_comm _ _
      calc rationalGLHom (𝓞 F) F n γ * u *
            (Matrix.GeneralLinearGroup.scalar (Fin n) (radialIdele F (t i_last)) *
              realArchDiagGL (F := F) t') * k
          = ((rationalGLHom (𝓞 F) F n γ * u) *
              Matrix.GeneralLinearGroup.scalar (Fin n) (radialIdele F (t i_last))) *
              realArchDiagGL (F := F) t' * k := by simp only [mul_assoc]
        _ = Matrix.GeneralLinearGroup.scalar (Fin n) (radialIdele F (t i_last)) *
              (rationalGLHom (𝓞 F) F n γ * (u * realArchDiagGL (F := F) t' * k)) := by
            rw [hcomm_z]
            simp only [mul_assoc]
    rw [hg_sp, smoothCuspForm_scalar_mul hπ hψ hKf, smoothCuspForm_rationalGL_mul hπ hψ hKf,
      norm_mul, hω_norm_one, one_mul]
    have hcd_mem : realArchDiagGL (F := F) t' ∈ Ω_core_diag := by
      refine ⟨fun _ ↦ ⟨1, ⟨hcn_le1, le_rfl⟩⟩, ?_⟩
      dsimp only [coreDiag]
      congr 1
      funext i
      rw [ht'_eq1 i]
      ext
      rfl
    exact hM_core _ ⟨((u, _), k), ⟨⟨hu_mem, hcd_mem⟩, hk_mem⟩, rfl⟩ x
  · have hidx_r : ∀ j : Fin (n - 1),
        ∃ K_j : ℝ, 0 < K_j ∧
          ∀ (x : H) (u : GL (Fin n) (AdeleRing (𝓞 F) F)), u ∈ Ω_U →
          ∀ (k : GL (Fin n) (AdeleRing (𝓞 F) F)), k ∈ Ω_K →
          ∀ (t' : Fin n → ℝ≥0ˣ),
            t' ⟨n - 1, by omega⟩ = 1 →
            (∀ (s : ℕ) (hs : s + 1 < n),
              c' ≤ ((t' ⟨s, Nat.lt_of_succ_lt hs⟩ : ℝ≥0) : ℝ) / ((t' ⟨s + 1, hs⟩ : ℝ≥0) : ℝ)) →
            (∀ (s : ℕ) (hs : s + 1 < n),
              ((t' ⟨s, Nat.lt_of_succ_lt hs⟩ : ℝ≥0) : ℝ) / ((t' ⟨s + 1, hs⟩ : ℝ≥0) : ℝ) ≤
                ((t' ⟨j.1, by omega⟩ : ℝ≥0) : ℝ) / ((t' ⟨j.1 + 1, by omega⟩ : ℝ≥0) : ℝ)) →
            1 ≤ ((t' ⟨j.1, by omega⟩ : ℝ≥0) : ℝ) / ((t' ⟨j.1 + 1, by omega⟩ : ℝ≥0) : ℝ) →
            ‖smoothCuspForm ω π ψ Kf x (u * realArchDiagGL (F := F) t' * k)‖ ≤
              K_j * ((((t' ⟨j.1, by omega⟩ : ℝ≥0) : ℝ) /
                ((t' ⟨j.1 + 1, by omega⟩ : ℝ≥0) : ℝ)) ^ (n * M))⁻¹ * ‖x‖ := by
      intro j
      obtain ⟨K_r, hKr_pos, hKr⟩ := rapid_decay_twoBlock_at_index hπ hψ hKf
        hΩ_U_comp hΩ_K_comp hΩ_U_unip hc'_pos hc'_le (j.1 + 1) (Nat.succ_pos _)
        (by omega) M
      exact ⟨K_r, hKr_pos, hKr⟩
    choose K_j hKj_pos hKj_bnd using hidx_r
    let K_M : ℝ := M_core + ∑ j : Fin (n - 1), K_j j
    have hKM_pos : 0 < K_M :=
      add_pos_of_pos_of_nonneg hM_core_pos (Finset.sum_nonneg fun j _ ↦ (hKj_pos j).le)
    refine ⟨K_M, hKM_pos, fun x g ↦ ?_⟩
    obtain ⟨γ, u, t, k, hu_mem, hk_mem, hg_eq, hrat_raw, hmah_g⟩ := hsieg g
    let i_last : Fin n := ⟨n - 1, Nat.sub_lt hn1 zero_lt_one⟩
    let t' : Fin n → ℝ≥0ˣ := fun i ↦ t i * (t i_last)⁻¹
    have ht'_last : t' i_last = 1 := mul_inv_cancel (t i_last)
    have hrat : ∀ (s : ℕ) (hs : s + 1 < n),
        c' ≤ ((t' ⟨s, Nat.lt_of_succ_lt hs⟩ : ℝ≥0) : ℝ) / ((t' ⟨s + 1, hs⟩ : ℝ≥0) : ℝ) := by
      intro s hs
      have htl_ne : ((t i_last : ℝ≥0) : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr (t i_last).ne_zero
      have hrat_eq : ((t' ⟨s, Nat.lt_of_succ_lt hs⟩ : ℝ≥0) : ℝ) /
          ((t' ⟨s + 1, hs⟩ : ℝ≥0) : ℝ) =
          ((t ⟨s, Nat.lt_of_succ_lt hs⟩ : ℝ≥0) : ℝ) / ((t ⟨s + 1, hs⟩ : ℝ≥0) : ℝ) := by
        dsimp only [t']
        simp only [Units.val_mul, NNReal.coe_mul, Units.val_inv_eq_inv_val, NNReal.coe_inv]
        field_simp [htl_ne]
      rw [hrat_eq]
      exact (min_le_left c_n 1).trans (hrat_raw s hs)
    have hsc_eq : realArchDiagGL (F := F) t =
        Matrix.GeneralLinearGroup.scalar (Fin n) (radialIdele F (t i_last)) *
          realArchDiagGL (F := F) t' := by
      apply Units.ext
      refine Matrix.ext fun i j ↦ ?_
      rw [Units.val_mul, coe_realArchDiagGL, coe_realArchDiagGL,
        Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Matrix.diagonal_mul_diagonal]
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.diagonal_apply_eq, ← Units.val_mul, ← map_mul]
        dsimp only [t']
        rw [mul_comm (t i_last), inv_mul_cancel_right]
      · simp [Matrix.diagonal_apply_ne _ hij]
    have hg_sp : g = Matrix.GeneralLinearGroup.scalar (Fin n) (radialIdele F (t i_last)) *
        (rationalGLHom (𝓞 F) F n γ * (u * realArchDiagGL (F := F) t' * k)) := by
      rw [hg_eq, hsc_eq]
      have hcomm_z : ∀ h : GL (Fin n) (AdeleRing (𝓞 F) F),
          h * Matrix.GeneralLinearGroup.scalar (Fin n) (radialIdele F (t i_last)) =
            Matrix.GeneralLinearGroup.scalar (Fin n) (radialIdele F (t i_last)) * h := by
        intro h
        apply Units.ext
        refine Matrix.ext fun a b ↦ ?_
        rw [Units.val_mul, Units.val_mul, Matrix.GeneralLinearGroup.coe_scalar,
          Matrix.scalar_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
        exact mul_comm _ _
      calc rationalGLHom (𝓞 F) F n γ * u *
            (Matrix.GeneralLinearGroup.scalar (Fin n) (radialIdele F (t i_last)) *
              realArchDiagGL (F := F) t') * k
          = ((rationalGLHom (𝓞 F) F n γ * u) *
              Matrix.GeneralLinearGroup.scalar (Fin n) (radialIdele F (t i_last))) *
              realArchDiagGL (F := F) t' * k := by simp only [mul_assoc]
        _ = Matrix.GeneralLinearGroup.scalar (Fin n) (radialIdele F (t i_last)) *
              (rationalGLHom (𝓞 F) F n γ * (u * realArchDiagGL (F := F) t' * k)) := by
            rw [hcomm_z]
            simp only [mul_assoc]
    conv_lhs =>
      rw [hg_sp, smoothCuspForm_scalar_mul hπ hψ hKf, smoothCuspForm_rationalGL_mul hπ hψ hKf,
        norm_mul, hω_norm_one, one_mul]
    have hmah_t' : mahlerHeight g =
        (((∏ i : Fin n, t' i : ℝ≥0ˣ) : ℝ≥0) : ℝ) ^ ((n : ℝ)⁻¹) := by
      rw [(hmah_g hn1).2]
      have hprod_t' : ∏ i : Fin n, ((t' i : ℝ≥0) : ℝ) =
          (∏ i : Fin n, ((t i : ℝ≥0) : ℝ)) / (((t i_last : ℝ≥0) : ℝ) ^ n) := by
        dsimp only [t']
        simp_rw [Units.val_mul, NNReal.coe_mul, Units.val_inv_eq_inv_val, NNReal.coe_inv]
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          inv_pow, div_eq_mul_inv]
      have hc1 : (((∏ i : Fin n, t i : ℝ≥0ˣ) : ℝ≥0) : ℝ) = ∏ i : Fin n, ((t i : ℝ≥0) : ℝ) := by
        change ((Units.coeHom ℝ≥0) (∏ i : Fin n, t i) : ℝ) = _
        rw [map_prod, NNReal.coe_prod]
        rfl
      have hc2 : (((∏ i : Fin n, t' i : ℝ≥0ˣ) : ℝ≥0) : ℝ) = ∏ i : Fin n, ((t' i : ℝ≥0) : ℝ) := by
        change ((Units.coeHom ℝ≥0) (∏ i : Fin n, t' i) : ℝ) = _
        rw [map_prod, NNReal.coe_prod]
        rfl
      have htl_pos : (0 : ℝ) < ((t i_last : ℝ≥0) : ℝ) :=
        NNReal.coe_pos.mpr (t i_last).ne_zero.bot_lt
      rw [hc1, hc2, hprod_t', Real.div_rpow (Finset.prod_nonneg fun _ _ ↦ NNReal.coe_nonneg _)
        (pow_nonneg htl_pos.le n), ← Real.rpow_natCast ((t i_last : ℝ≥0) : ℝ),
        ← Real.rpow_mul htl_pos.le, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega)),
        Real.rpow_one]
    have hnonempty_nm1 : (Finset.univ : Finset (Fin (n - 1))).Nonempty := by
      rw [Finset.univ_nonempty_iff]
      exact ⟨⟨0, by omega⟩⟩
    obtain ⟨j_max, _, hj_max⟩ := Finset.exists_max_image Finset.univ
      (fun j : Fin (n - 1) ↦
        ((t' ⟨j.1, by omega⟩ : ℝ≥0) : ℝ) / ((t' ⟨j.1 + 1, by omega⟩ : ℝ≥0) : ℝ))
      hnonempty_nm1
    let ρ_max : ℝ := ((t' ⟨j_max.1, by omega⟩ : ℝ≥0) : ℝ) /
      ((t' ⟨j_max.1 + 1, by omega⟩ : ℝ≥0) : ℝ)
    have hub_all : ∀ (s : ℕ) (hs : s + 1 < n),
        ((t' ⟨s, Nat.lt_of_succ_lt hs⟩ : ℝ≥0) : ℝ) / ((t' ⟨s + 1, hs⟩ : ℝ≥0) : ℝ) ≤ ρ_max :=
      fun s hs ↦ hj_max ⟨s, by omega⟩ (Finset.mem_univ _)
    by_cases hρ_le1 : ρ_max ≤ 1
    · have hub_1 : ∀ (s : ℕ) (hs : s + 1 < n),
          ((t' ⟨s, Nat.lt_of_succ_lt hs⟩ : ℝ≥0) : ℝ) / ((t' ⟨s + 1, hs⟩ : ℝ≥0) : ℝ) ≤ 1 :=
        fun s hs ↦ (hub_all s hs).trans hρ_le1
      have ht'_le1 : ∀ i : Fin n, ((t' i : ℝ≥0) : ℝ) ≤ 1 := by
        intro i
        simpa only [one_pow] using siegel_torus_upper_of_ratio_le hn1 le_rfl ht'_last hub_1 i
      have ht'_ge_cn : ∀ i : Fin n, c' ^ n ≤ ((t' i : ℝ≥0) : ℝ) := by
        intro i
        have hs0 := siegel_torus_lower_of_ratio_ge hc'_pos hc'_le hrat
          (show i ≤ i_last by
            change i.1 ≤ n - 1
            omega)
        rwa [ht'_last, Units.val_one, NNReal.coe_one, mul_one] at hs0
      have hcd_mem : realArchDiagGL (F := F) t' ∈ Ω_core_diag := by
        refine ⟨fun i ↦ ⟨((t' i : ℝ≥0) : ℝ), ⟨ht'_ge_cn i, ht'_le1 i⟩⟩, ?_⟩
        dsimp only [coreDiag]
        congr 1
        funext i
        apply Units.ext
        apply NNReal.eq
        rfl
      have hmah_le1 : mahlerHeight g ≤ 1 := by
        rw [hmah_t']
        have hprod_le1 : (((∏ i : Fin n, t' i : ℝ≥0ˣ) : ℝ≥0) : ℝ) ≤ 1 := by
          have hc2 : (((∏ i : Fin n, t' i : ℝ≥0ˣ) : ℝ≥0) : ℝ) =
              ∏ i : Fin n, ((t' i : ℝ≥0) : ℝ) := by
            change ((Units.coeHom ℝ≥0) (∏ i : Fin n, t' i) : ℝ) = _
            rw [map_prod, NNReal.coe_prod]
            rfl
          have hnn_le1 : ∏ i : Fin n, (t' i : ℝ≥0) ≤ 1 :=
            Finset.prod_le_one fun i _ ↦ NNReal.coe_le_coe.mp (ht'_le1 i)
          rw [hc2]
          exact_mod_cast hnn_le1
        exact (Real.rpow_le_rpow (NNReal.coe_nonneg _) hprod_le1
          (inv_nonneg.mpr (Nat.cast_nonneg n))).trans_eq (Real.one_rpow _)
      have hmah_pos : 0 < mahlerHeight g := mahlerHeight_pos g
      have h1_le_inv : 1 ≤ ((mahlerHeight g) ^ M)⁻¹ :=
        one_le_inv₀ (pow_pos hmah_pos M) |>.mpr (pow_le_one₀ hmah_pos.le hmah_le1)
      have hKM_ge_core : M_core ≤ K_M :=
        le_add_of_nonneg_right (Finset.sum_nonneg fun j _ ↦ (hKj_pos j).le)
      calc ‖smoothCuspForm ω π ψ Kf x (u * realArchDiagGL (F := F) t' * k)‖
          ≤ M_core * ‖x‖ := hM_core _ ⟨((u, _), k), ⟨⟨hu_mem, hcd_mem⟩, hk_mem⟩, rfl⟩ x
        _ = M_core * 1 * ‖x‖ := by ring
        _ ≤ K_M * (((mahlerHeight g) ^ M)⁻¹) * ‖x‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul hKM_ge_core h1_le_inv zero_le_one hKM_pos.le) (norm_nonneg x)
    · have hρ_ge1 : 1 ≤ ρ_max := (not_le.mp hρ_le1).le
      have hρ_pos : 0 < ρ_max := zero_lt_one.trans_le hρ_ge1
      have ht'_le_ρ : ∀ i : Fin n, ((t' i : ℝ≥0) : ℝ) ≤ ρ_max ^ n :=
        siegel_torus_upper_of_ratio_le hn1 hρ_ge1 ht'_last hub_all
      have hmah_le_ρ : mahlerHeight g ≤ ρ_max ^ n := by
        rw [hmah_t']
        have hc2 : (((∏ i : Fin n, t' i : ℝ≥0ˣ) : ℝ≥0) : ℝ) =
            ∏ i : Fin n, ((t' i : ℝ≥0) : ℝ) := by
          change ((Units.coeHom ℝ≥0) (∏ i : Fin n, t' i) : ℝ) = _
          rw [map_prod, NNReal.coe_prod]
          rfl
        have hprod_le : (((∏ i : Fin n, t' i : ℝ≥0ˣ) : ℝ≥0) : ℝ) ≤ (ρ_max ^ n) ^ n := by
          have hp_c : (ρ_max ^ n) ^ n = ∏ _ : Fin n, (ρ_max ^ n) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          rw [hc2, hp_c]
          exact Finset.prod_le_prod₀ (fun _ _ ↦ NNReal.coe_nonneg _) fun i _ ↦ ht'_le_ρ i
        calc (((∏ i : Fin n, t' i : ℝ≥0ˣ) : ℝ≥0) : ℝ) ^ ((n : ℝ)⁻¹)
            ≤ ((ρ_max ^ n) ^ n) ^ ((n : ℝ)⁻¹) :=
              Real.rpow_le_rpow (NNReal.coe_nonneg _) hprod_le
                (inv_nonneg.mpr (Nat.cast_nonneg n))
          _ = ρ_max ^ n := by
              rw [← Real.rpow_natCast (ρ_max ^ n), ← Real.rpow_mul (pow_nonneg hρ_pos.le n),
                mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]
      have hmah_pos : 0 < mahlerHeight g := mahlerHeight_pos g
      have hinv_le : ((ρ_max ^ (n * M))⁻¹) ≤ ((mahlerHeight g) ^ M)⁻¹ := by
        rw [pow_mul]
        exact inv_anti₀ (pow_pos hmah_pos M) (pow_le_pow_left₀ hmah_pos.le hmah_le_ρ M)
      have hKj_le_KM : K_j j_max ≤ K_M := by
        dsimp only [K_M]
        have hs : K_j j_max ≤ ∑ j : Fin (n - 1), K_j j :=
          Finset.single_le_sum (fun j _ ↦ (hKj_pos j).le) (Finset.mem_univ j_max)
        linarith
      calc ‖smoothCuspForm ω π ψ Kf x (u * realArchDiagGL (F := F) t' * k)‖
          ≤ K_j j_max * ((ρ_max ^ (n * M))⁻¹) * ‖x‖ :=
            hKj_bnd j_max x u hu_mem k hk_mem t' ht'_last hrat hub_all hρ_ge1
        _ ≤ K_M * (((mahlerHeight g) ^ M)⁻¹) * ‖x‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul hKj_le_KM hinv_le (inv_nonneg.mpr (pow_nonneg hρ_pos.le _)) hKM_pos.le)
              (norm_nonneg x)

/-- Simultaneous rapid decay of smoothed cusp forms $F_{\psi, K_f}(x)$ with respect to both
$\mathcal{M}_n(g)$ and $\mathcal{M}_n({}^t g^{-1})$. -/
theorem norm_smoothCuspForm_le_mahlerHeight_inv_pow {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ω : HeckeCharacter F} {π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H}
    (hπ : IsUnitaryCuspidalAutomorphicRep ω π)
    {ψ : ArchMixedMat F n → ℂ} (hψ : IsAdmissibleArchBump ψ)
    {Kf : Subgroup (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))} (hKf : IsOpenCompactSubgroup Kf)
    (x : H) (N : ℕ) :
    ∃ C_N : ℝ, 0 < C_N ∧ ∀ g : GL (Fin n) (AdeleRing (𝓞 F) F),
      ‖smoothCuspForm ω π ψ Kf x g‖ ≤
        C_N * min (((mahlerHeight g) ^ N)⁻¹)
          (((mahlerHeight (GodementJacquet.StandardL.contragredientGL g)) ^ N)⁻¹) := by
  obtain ⟨K_N, hKN_pos, hKN⟩ := single_factor_mahler_decay hπ hψ hKf N
  obtain ⟨K_nN, hKnN_pos, hKnN⟩ := single_factor_mahler_decay hπ hψ hKf (n * N)
  obtain ⟨C_contra, hCc_pos, hCc⟩ := mahlerHeight_contragredientGL_le F n
  let C_N : ℝ := (K_N + K_nN * (C_contra ^ N)) * (‖x‖ + 1)
  have hCN_pos : 0 < C_N := by
    dsimp only [C_N]
    positivity
  refine ⟨C_N, hCN_pos, fun g ↦ ?_⟩
  rw [mul_min_of_nonneg _ _ hCN_pos.le]
  refine le_min ?_ ?_
  · calc ‖smoothCuspForm ω π ψ Kf x g‖
        ≤ K_N * (((mahlerHeight g) ^ N)⁻¹) * ‖x‖ := hKN x g
      _ ≤ (K_N + K_nN * (C_contra ^ N)) * (‖x‖ + 1) * (((mahlerHeight g) ^ N)⁻¹) := by
          have hinv_nn : 0 ≤ ((mahlerHeight g) ^ N)⁻¹ :=
            inv_nonneg.mpr (pow_nonneg (mahlerHeight_pos g).le N)
          have h1 : K_N * ‖x‖ ≤ (K_N + K_nN * (C_contra ^ N)) * (‖x‖ + 1) := by
            nlinarith [norm_nonneg x, mul_pos hKnN_pos (pow_pos hCc_pos N)]
          calc K_N * (((mahlerHeight g) ^ N)⁻¹) * ‖x‖
              = (K_N * ‖x‖) * (((mahlerHeight g) ^ N)⁻¹) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right h1 hinv_nn
  · have hmc_pos : 0 < mahlerHeight (GodementJacquet.StandardL.contragredientGL g) :=
      mahlerHeight_pos _
    have hpow_c : (mahlerHeight (GodementJacquet.StandardL.contragredientGL g)) ^ N ≤
        (C_contra ^ N) * (mahlerHeight g) ^ (n * N) := by
      calc (mahlerHeight (GodementJacquet.StandardL.contragredientGL g)) ^ N
          ≤ (C_contra * (mahlerHeight g) ^ n) ^ N :=
            pow_le_pow_left₀ hmc_pos.le (hCc g) N
        _ = (C_contra ^ N) * (mahlerHeight g) ^ (n * N) := by rw [mul_pow, ← pow_mul]
    have hinv_c : ((mahlerHeight g) ^ (n * N))⁻¹ ≤
        (C_contra ^ N) *
          (((mahlerHeight (GodementJacquet.StandardL.contragredientGL g)) ^ N)⁻¹) := by
      have hmg_pos : 0 < (mahlerHeight g) ^ (n * N) := pow_pos (mahlerHeight_pos g) _
      rw [inv_le_iff_one_le_mul₀ hmg_pos]
      calc (1 : ℝ) = ((mahlerHeight (GodementJacquet.StandardL.contragredientGL g)) ^ N) *
            (((mahlerHeight (GodementJacquet.StandardL.contragredientGL g)) ^ N)⁻¹) :=
            (mul_inv_cancel₀ (pow_pos hmc_pos N).ne').symm
        _ ≤ ((C_contra ^ N) * (mahlerHeight g) ^ (n * N)) *
            (((mahlerHeight (GodementJacquet.StandardL.contragredientGL g)) ^ N)⁻¹) :=
            mul_le_mul_of_nonneg_right hpow_c (inv_nonneg.mpr (pow_nonneg hmc_pos.le N))
        _ = (C_contra ^ N) *
            (((mahlerHeight (GodementJacquet.StandardL.contragredientGL g)) ^ N)⁻¹) *
            (mahlerHeight g) ^ (n * N) := by ring
    calc ‖smoothCuspForm ω π ψ Kf x g‖
        ≤ K_nN * (((mahlerHeight g) ^ (n * N))⁻¹) * ‖x‖ := hKnN x g
      _ ≤ K_nN * ((C_contra ^ N) *
            (((mahlerHeight (GodementJacquet.StandardL.contragredientGL g)) ^ N)⁻¹)) * ‖x‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hinv_c hKnN_pos.le) (norm_nonneg x)
      _ = (K_nN * (C_contra ^ N) * ‖x‖) *
            (((mahlerHeight (GodementJacquet.StandardL.contragredientGL g)) ^ N)⁻¹) := by ring
      _ ≤ C_N * (((mahlerHeight (GodementJacquet.StandardL.contragredientGL g)) ^ N)⁻¹) := by
          dsimp only [C_N]
          refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (pow_nonneg hmc_pos.le N))
          nlinarith [norm_nonneg x, hKN_pos, hKnN_pos, pow_pos hCc_pos N]

/-- Global boundedness of smoothed cusp forms $F_{\psi, K_f}(x)$ on
$\mathrm{GL}_n(\mathbb{A}_F)$. -/
theorem exists_bound_smoothCuspForm {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ω : HeckeCharacter F} {π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H}
    (hπ : IsUnitaryCuspidalAutomorphicRep ω π)
    {ψ : ArchMixedMat F n → ℂ} (hψ : IsAdmissibleArchBump ψ)
    {Kf : Subgroup (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))} (hKf : IsOpenCompactSubgroup Kf)
    (x : H) :
    ∃ B : ℝ, 0 < B ∧ ∀ g : GL (Fin n) (AdeleRing (𝓞 F) F),
      ‖smoothCuspForm ω π ψ Kf x g‖ ≤ B := by
  obtain ⟨C_0, hC0_pos, hC0⟩ := norm_smoothCuspForm_le_mahlerHeight_inv_pow hπ hψ hKf x 0
  refine ⟨C_0, hC0_pos, fun g ↦ ?_⟩
  simpa only [pow_zero, inv_one, min_self, mul_one] using hC0 g

end RapidCuspDecay

end AutomorphicForm.RankinSelberg
end PaperLib
