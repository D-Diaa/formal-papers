/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.ODE.Compartmental
public import PaperLib.Analysis.ODE.DetailedBalance
public import PaperLib.Analysis.ODE.QuasiFejer
public import PaperLib.Analysis.ODE.SiphonDynamics
public import PaperLib.Analysis.ODE.SignVector

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Complex-Balanced Mass-Action Networks: Weak Reversibility and Global Stability

Structural and dynamical foundations for complex-balanced mass-action reaction networks:
1. **Directed complex graph & weak reversibility**: `DirAdj`, `DirReachable`,
   `IsWeaklyReversible`, linkage-class equivalence, rate invariance, and Horn--Feinberg.
2. **Horn--Jackson characterization & uniqueness**: `IsComplexBalanced.massActionDrift_eq_zero`,
   `isComplexBalanced_of_posLog_sub_mem_orthCompl`, `posLog_sub_mem_orthCompl_of_steadyState`,
   `isComplexBalanced_of_steadyState`, `eq_of_sub_mem_of_posLog_sub_mem_orthCompl`,
   `eq_of_isComplexBalanced_of_sub_mem_stoichiometricSubspace`, and
   `eq_of_steadyState_of_sub_mem_stoichiometricSubspace`.
3. **Boundedness, origin exclusion & Siegel--MacLean convergence**:
   `isBounded_of_isComplexBalanced`, `not_zero_mem_omegaLimitSet_of_isComplexBalanced`,
   `tendsto_of_mem_omegaLimitSet_posOrthant_of_isComplexBalanced`, and
   `tendsto_eq_of_mem_omegaLimitSet_posOrthant_of_isComplexBalanced`.
4. **Canonical witnesses**: `reversibleAssociationNetwork` and `decayNetwork`.

## Main declarations

- `ODE.MassActionNetwork.{DirAdj,dirAdj_def,dirAdj_iff,dirAdj_withRate_iff,DirReachable,
  dirReachable_def,DirReachable.refl,DirReachable.step,DirReachable.tail,DirReachable.trans,
  DirReachable.linkageGraph_reachable,dirReachable_withRate_iff,IsWeaklyReversible,
  isWeaklyReversible_def,isWeaklyReversible_iff,isWeaklyReversible_iff_reachable_imp_dirReachable,
  isWeaklyReversible_withRate_iff,IsComplexBalanced.isWeaklyReversible,
  IsComplexBalanced.massActionDrift_eq_zero,isComplexBalanced_of_posLog_sub_mem_orthCompl,
  posLog_sub_mem_orthCompl_of_steadyState,isComplexBalanced_of_steadyState,
  eq_of_sub_mem_of_posLog_sub_mem_orthCompl,
  eq_of_isComplexBalanced_of_sub_mem_stoichiometricSubspace,
  eq_of_steadyState_of_sub_mem_stoichiometricSubspace,isBounded_of_isComplexBalanced,
  not_zero_mem_omegaLimitSet_of_isComplexBalanced,
  tendsto_of_mem_omegaLimitSet_posOrthant_of_isComplexBalanced,
  tendsto_eq_of_mem_omegaLimitSet_posOrthant_of_isComplexBalanced,
  reversibleAssociationNetwork_isWeaklyReversible,reversibleAssociationNetwork_unique_steadyState,
  not_isWeaklyReversible_decayNetwork,not_isComplexBalanced_decayNetwork}`.
-/

public section

open Filter Finset Matrix Set
open scoped Matrix NNReal Topology

namespace ODE.MassActionNetwork

/-! ## Directed Complex Graph and Weak Reversibility -/

section DirectedGraph

variable {σ κ ρ R S : Type*}

/-- Directed reaction adjacency `u → v` on complexes via a reaction `j : ρ`. -/
def DirAdj (M : MassActionNetwork σ κ ρ R) (u v : κ) : Prop :=
  ∃ j : ρ, M.sourceComplex j = u ∧ M.targetComplex j = v

/-- Definitional equality for `ODE.MassActionNetwork.DirAdj`. -/
theorem dirAdj_def (M : MassActionNetwork σ κ ρ R) (u v : κ) :
    M.DirAdj u v = (∃ j : ρ, M.sourceComplex j = u ∧ M.targetComplex j = v) := by rfl

/-- Characterization of `ODE.MassActionNetwork.DirAdj`. -/
@[grind =]
theorem dirAdj_iff (M : MassActionNetwork σ κ ρ R) (u v : κ) :
    M.DirAdj u v ↔ ∃ j : ρ, M.sourceComplex j = u ∧ M.targetComplex j = v := by rw [dirAdj_def]

/-- Replacing rate constants preserves directed reaction adjacency. -/
@[simp]
theorem dirAdj_withRate_iff (M : MassActionNetwork σ κ ρ R) (k : ρ → S) (u v : κ) :
    (M.withRate k).DirAdj u v ↔ M.DirAdj u v := by
  simp only [dirAdj_iff, withRate_sourceComplex, withRate_targetComplex]

/-- Directed reachability `u →* v` as the reflexive transitive closure of `DirAdj`. -/
def DirReachable (M : MassActionNetwork σ κ ρ R) (u v : κ) : Prop :=
  Relation.ReflTransGen M.DirAdj u v

/-- Definitional equality for `ODE.MassActionNetwork.DirReachable`. -/
theorem dirReachable_def (M : MassActionNetwork σ κ ρ R) (u v : κ) :
    M.DirReachable u v = Relation.ReflTransGen M.DirAdj u v := by rfl

/-- Reflexivity of directed complex reachability. -/
theorem DirReachable.refl {M : MassActionNetwork σ κ ρ R} (u : κ) : M.DirReachable u u :=
  Relation.ReflTransGen.refl

/-- Every directed reaction edge yields a one-step directed path. -/
theorem DirReachable.step {M : MassActionNetwork σ κ ρ R} {u v : κ} (h : M.DirAdj u v) :
    M.DirReachable u v := Relation.ReflTransGen.single h

/-- Appending a directed reaction edge on the right extends a directed path. -/
theorem DirReachable.tail {M : MassActionNetwork σ κ ρ R} {u v w : κ}
    (h₁ : M.DirReachable u v) (h₂ : M.DirAdj v w) : M.DirReachable u w :=
  Relation.ReflTransGen.tail h₁ h₂

/-- Transitivity of directed complex reachability. -/
theorem DirReachable.trans {M : MassActionNetwork σ κ ρ R} {u v w : κ}
    (h₁ : M.DirReachable u v) (h₂ : M.DirReachable v w) : M.DirReachable u w :=
  Relation.ReflTransGen.trans h₁ h₂

/-- Directed reachability implies undirected reachability in `M.linkageGraph`. -/
theorem DirReachable.linkageGraph_reachable {M : MassActionNetwork σ κ ρ R} {u v : κ}
    (h : M.DirReachable u v) : M.linkageGraph.Reachable u v := by
  rw [dirReachable_def] at h
  induction h with
  | refl => exact SimpleGraph.Reachable.refl u
  | @tail b c _ hbc ih =>
    rw [dirAdj_iff] at hbc; obtain ⟨j, rfl, rfl⟩ := hbc
    by_cases heq : M.sourceComplex j = M.targetComplex j
    · exact heq ▸ ih
    · exact ih.trans (M.linkageGraph_adj_of_reaction heq).reachable

/-- Replacing rate constants preserves directed complex reachability. -/
@[simp]
theorem dirReachable_withRate_iff (M : MassActionNetwork σ κ ρ R) (k : ρ → S) (u v : κ) :
    (M.withRate k).DirReachable u v ↔ M.DirReachable u v := by
  have hrel : (M.withRate k).DirAdj = M.DirAdj :=
    funext fun a ↦ funext fun b ↦ propext (M.dirAdj_withRate_iff k a b)
  rw [dirReachable_def, dirReachable_def, hrel]

/-- A network is **weakly reversible** if every reaction `j` has a directed return path. -/
def IsWeaklyReversible (M : MassActionNetwork σ κ ρ R) : Prop :=
  ∀ j : ρ, M.DirReachable (M.targetComplex j) (M.sourceComplex j)

/-- Definitional equality for `ODE.MassActionNetwork.IsWeaklyReversible`. -/
theorem isWeaklyReversible_def (M : MassActionNetwork σ κ ρ R) :
    M.IsWeaklyReversible = ∀ j : ρ, M.DirReachable (M.targetComplex j) (M.sourceComplex j) := by
  rfl

/-- Characterization of `ODE.MassActionNetwork.IsWeaklyReversible`. -/
@[grind =]
theorem isWeaklyReversible_iff (M : MassActionNetwork σ κ ρ R) :
    M.IsWeaklyReversible ↔ ∀ j : ρ, M.DirReachable (M.targetComplex j) (M.sourceComplex j) := by
  rw [isWeaklyReversible_def]

/-- A network is weakly reversible iff undirected linkage reachability implies directed
reachability. -/
theorem isWeaklyReversible_iff_reachable_imp_dirReachable (M : MassActionNetwork σ κ ρ R) :
    M.IsWeaklyReversible ↔ ∀ u v : κ, M.linkageGraph.Reachable u v → M.DirReachable u v := by
  constructor
  · intro hwr u v hreach; rw [isWeaklyReversible_iff] at hwr; obtain ⟨w⟩ := hreach
    induction w with
    | nil => exact DirReachable.refl _
    | @cons u b v hadj _ ih =>
      rw [linkageGraph_adj_iff] at hadj
      rcases hadj with ⟨_, j, ⟨hsrc, htgt⟩ | ⟨hsrc, htgt⟩⟩
      · exact (DirReachable.step ((dirAdj_iff M u b).mpr ⟨j, hsrc, htgt⟩)).trans ih
      · exact (hsrc ▸ htgt ▸ hwr j).trans ih
  · intro h; rw [isWeaklyReversible_iff]; intro j
    by_cases heq : M.targetComplex j = M.sourceComplex j
    · exact heq ▸ DirReachable.refl _
    · exact h _ _ (M.linkageGraph_adj_of_reaction (Ne.symm heq)).symm.reachable

/-- Replacing rate constants preserves weak reversibility. -/
@[simp]
theorem isWeaklyReversible_withRate_iff (M : MassActionNetwork σ κ ρ R) (k : ρ → S) :
    (M.withRate k).IsWeaklyReversible ↔ M.IsWeaklyReversible := by
  simp only [isWeaklyReversible_iff, withRate_targetComplex, withRate_sourceComplex,
    dirReachable_withRate_iff]

end DirectedGraph

/-! ## Horn--Feinberg Weak Reversibility and Horn--Jackson Log-Linear Theory -/

section HornJackson

private lemma sum_flux_mul_eq_of_isComplexBalanced {σ κ ρ R : Type*} [Fintype σ] [Fintype ρ]
    [DecidableEq κ] [CommSemiring R] {M : MassActionNetwork σ κ ρ R} {c : σ → R}
    (hcb : M.IsComplexBalanced c) (f : κ → R) :
    (∑ j : ρ, M.massActionFlux c j * f (M.sourceComplex j)) =
      ∑ j : ρ, M.massActionFlux c j * f (M.targetComplex j) := by
  let U : Finset κ := Finset.univ.image M.sourceComplex ∪ Finset.univ.image M.targetComplex
  have hcollapse (g : ρ → κ) (hg : ∀ j : ρ, g j ∈ U) :
      (∑ u ∈ U, (∑ j : ρ, if g j = u then M.massActionFlux c j else 0) * f u) =
        ∑ j : ρ, M.massActionFlux c j * f (g j) := by
    simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_eq_single (g j)]
    · simp
    · intro u _ hu; simp [hu.symm]
    · intro hmem; exact absurd (hg j) hmem
  rw [← hcollapse M.sourceComplex fun j ↦ mem_union_left _ (mem_image_of_mem _ (mem_univ j)),
    ← hcollapse M.targetComplex fun j ↦ mem_union_right _ (mem_image_of_mem _ (mem_univ j))]
  rw [isComplexBalanced_def] at hcb; exact Finset.sum_congr rfl fun u _ ↦ by rw [hcb u]

/-- Every complex-balanced concentration vector `c` is a steady state
`M.massActionDrift c = 0`. -/
theorem IsComplexBalanced.massActionDrift_eq_zero {σ κ ρ R : Type*} [Fintype σ] [Fintype ρ]
    [DecidableEq κ] [CommRing R] {M : MassActionNetwork σ κ ρ R} {c : σ → R}
    (hcb : M.IsComplexBalanced c) : M.massActionDrift c = 0 := by
  refine funext fun i ↦ ?_
  rw [massActionDrift_apply, Pi.zero_apply]
  have hsum := sum_flux_mul_eq_of_isComplexBalanced hcb (fun u : κ ↦ (M.complexMatrix i u : R))
  have hsplit : (∑ j : ρ, M.stoichiometricMatrixRing R i j * M.massActionFlux c j) =
      (∑ j : ρ, M.massActionFlux c j * (M.complexMatrix i (M.targetComplex j) : R)) -
        ∑ j : ρ, M.massActionFlux c j * (M.complexMatrix i (M.sourceComplex j) : R) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [stoichiometricMatrixRing_apply, sub_mul, mul_comm (M.massActionFlux c j),
      mul_comm (M.massActionFlux c j)]
  rw [hsplit, hsum, sub_self]

/-- **Horn--Feinberg weak reversibility theorem (1972)**: if a mass-action network with strictly
positive rate constants admits a strictly positive complex-balanced concentration `cEq`, then
`M` is weakly reversible. -/
theorem IsComplexBalanced.isWeaklyReversible {σ κ ρ : Type*} [Fintype σ] [Fintype ρ]
    [DecidableEq κ] {M : MassActionNetwork σ κ ρ ℝ} (hr : M.HasPosRates) {cEq : σ → ℝ}
    (hcEq : cEq ∈ PaperLib.ODE.posOrthant σ) (hcb : M.IsComplexBalanced cEq) :
    M.IsWeaklyReversible := by
  classical
  rw [isWeaklyReversible_iff]
  intro j₀
  let A : Set κ := {v | M.DirReachable (M.targetComplex j₀) v}
  have hA_tgt : M.targetComplex j₀ ∈ A := DirReachable.refl _
  have hA_closed (j : ρ) (hj : M.sourceComplex j ∈ A) : M.targetComplex j ∈ A :=
    DirReachable.tail hj ((dirAdj_iff M _ _).mpr ⟨j, rfl, rfl⟩)
  let U : Finset κ := Finset.univ.image M.sourceComplex ∪ Finset.univ.image M.targetComplex
  let UA : Finset κ := U.filter (· ∈ A)
  have hcollapse (g : ρ → κ) (hg : ∀ j : ρ, g j ∈ U) :
      (∑ u ∈ UA, ∑ j : ρ, if g j = u then M.massActionFlux cEq j else 0) =
        ∑ j : ρ, if g j ∈ A then M.massActionFlux cEq j else 0 := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hgj : g j ∈ A
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hgj h, Finset.sum_eq_single (g j)]
      · simp
      · intro u _ hu; simp [hu.symm]
      · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨hg j, hgj⟩) hnot
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hgj]
      refine Finset.sum_eq_zero fun u hu ↦ ?_
      split_ifs with heq
      · exact absurd (heq ▸ (Finset.mem_filter.mp hu).2) hgj
      · rfl
  rw [isComplexBalanced_def] at hcb
  have hsum_eq :
      (∑ u ∈ UA, ∑ j : ρ, if M.sourceComplex j = u then M.massActionFlux cEq j else 0) =
        ∑ u ∈ UA, ∑ j : ρ, if M.targetComplex j = u then M.massActionFlux cEq j else 0 :=
    Finset.sum_congr rfl fun u _ ↦ hcb u
  rw [hcollapse M.sourceComplex fun j ↦ mem_union_left _ (mem_image_of_mem _ (mem_univ j)),
    hcollapse M.targetComplex fun j ↦ mem_union_right _ (mem_image_of_mem _ (mem_univ j))]
    at hsum_eq
  have hdiff_zero : (∑ j : ρ, if M.sourceComplex j ∉ A ∧ M.targetComplex j ∈ A
      then M.massActionFlux cEq j else 0) = 0 := by
    have hrewrite : (∑ j : ρ, if M.sourceComplex j ∉ A ∧ M.targetComplex j ∈ A
        then M.massActionFlux cEq j else 0) =
        (∑ j : ρ, if M.targetComplex j ∈ A then M.massActionFlux cEq j else 0) -
          ∑ j : ρ, if M.sourceComplex j ∈ A then M.massActionFlux cEq j else 0 := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hs : M.sourceComplex j ∈ A
      · simp [hs, hA_closed j hs]
      · by_cases ht : M.targetComplex j ∈ A <;> simp [hs, ht]
    rw [hrewrite, ← hsum_eq, sub_self]
  have hflux_pos (j : ρ) : 0 < M.massActionFlux cEq j :=
    mul_pos (hr j) (M.complexMonomial_pos hcEq _)
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ by
    split_ifs; exacts [(hflux_pos j).le, le_rfl]).mp hdiff_zero j₀ (mem_univ j₀)
  by_contra hnot
  rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hnot, hA_tgt⟩ h] at hall
  exact (hflux_pos j₀).ne' hall

private lemma massActionFlux_eq_mul_complexMonomial_div {σ κ ρ : Type*} [Fintype σ]
    (M : MassActionNetwork σ κ ρ ℝ) {cEq c : σ → ℝ} (hcEq : ∀ i, 0 < cEq i) (j : ρ) :
    M.massActionFlux c j =
      M.massActionFlux cEq j * M.complexMonomial (fun k ↦ c k / cEq k) (M.sourceComplex j) := by
  rw [massActionFlux_def, massActionFlux_def, complexMonomial_def, complexMonomial_def,
    complexMonomial_def, mul_assoc, ← Finset.prod_mul_distrib]
  exact congrArg _ (Finset.prod_congr rfl fun k _ ↦ by
    rw [div_pow, mul_div_cancel₀ _ (pow_pos (hcEq k) _).ne'])

private lemma log_complexMonomial_ratio {σ κ ρ : Type*} [Fintype σ]
    (M : MassActionNetwork σ κ ρ ℝ) {c cEq : σ → ℝ} (hc : ∀ i, 0 < c i)
    (hcEq : ∀ i, 0 < cEq i) (u : κ) :
    Real.log (M.complexMonomial (fun i ↦ c i / cEq i) u) =
      ∑ i : σ, (M.complexMatrix i u : ℝ) * Real.log (c i / cEq i) := by
  rw [complexMonomial_def, Real.log_prod]
  · exact Finset.sum_congr rfl fun i _ ↦ Real.log_pow _ _
  · exact fun i _ ↦ (pow_pos (div_pos (hc i) (hcEq i)) _).ne'

/-- **Horn--Jackson log-linear manifold sufficiency**: if `M` is complex-balanced at `cEq > 0`
and `c > 0` satisfies `posLog c - posLog cEq ∈ (stoichiometricSubspace ℝ)⊥`, then `M` is also
complex-balanced at `c`. -/
theorem isComplexBalanced_of_posLog_sub_mem_orthCompl {σ κ ρ : Type*} [Fintype σ] [Fintype ρ]
    [DecidableEq κ] (M : MassActionNetwork σ κ ρ ℝ) {cEq c : σ → ℝ}
    (hcEq : cEq ∈ PaperLib.ODE.posOrthant σ) (hc : c ∈ PaperLib.ODE.posOrthant σ)
    (hcb : M.IsComplexBalanced cEq)
    (hlog : PaperLib.ODE.posLog c - PaperLib.ODE.posLog cEq ∈
      PaperLib.ODE.orthCompl (M.stoichiometricSubspace ℝ)) :
    M.IsComplexBalanced c := by
  have hm_eq (j : ρ) : M.complexMonomial (fun k ↦ c k / cEq k) (M.sourceComplex j) =
      M.complexMonomial (fun k ↦ c k / cEq k) (M.targetComplex j) := by
    have hdot :=
      PaperLib.ODE.mem_orthCompl_iff.mp hlog _ (M.stoichiometricCol_mem_stoichiometricSubspace j)
    have hsum : (∑ i : σ, M.stoichiometricMatrixRing ℝ i j * Real.log (c i / cEq i)) = 0 := by
      refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hdot
      simp only [Pi.sub_apply, PaperLib.ODE.posLog_apply]
      rw [Real.log_div (hc i).ne' (hcEq i).ne']
    have hlog_eq : Real.log (M.complexMonomial (fun k ↦ c k / cEq k) (M.targetComplex j)) -
        Real.log (M.complexMonomial (fun k ↦ c k / cEq k) (M.sourceComplex j)) = 0 := by
      rw [M.log_complexMonomial_ratio hc hcEq (M.targetComplex j),
        M.log_complexMonomial_ratio hc hcEq (M.sourceComplex j), ← Finset.sum_sub_distrib]
      refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hsum
      rw [stoichiometricMatrixRing_apply]; ring
    exact Real.log_injOn_pos (M.complexMonomial_pos (fun i ↦ div_pos (hc i) (hcEq i)) _)
      (M.complexMonomial_pos (fun i ↦ div_pos (hc i) (hcEq i)) _) (sub_eq_zero.mp hlog_eq).symm
  rw [isComplexBalanced_def] at hcb ⊢
  intro u
  have hL : (∑ j : ρ, if M.sourceComplex j = u then M.massActionFlux c j else 0) =
      (∑ j : ρ, if M.sourceComplex j = u then M.massActionFlux cEq j else 0) *
        M.complexMonomial (fun k ↦ c k / cEq k) u := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hs <;> [rw [M.massActionFlux_eq_mul_complexMonomial_div hcEq j, hs]; simp]
  have hR : (∑ j : ρ, if M.targetComplex j = u then M.massActionFlux c j else 0) =
      (∑ j : ρ, if M.targetComplex j = u then M.massActionFlux cEq j else 0) *
        M.complexMonomial (fun k ↦ c k / cEq k) u := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with ht
    · rw [M.massActionFlux_eq_mul_complexMonomial_div hcEq j, hm_eq j, ht]
    · simp
  rw [hL, hR, hcb u]

private noncomputable def auxLogExponent {σ κ ρ : Type*} [Fintype σ]
    (M : MassActionNetwork σ κ ρ ℝ) (cEq c : σ → ℝ) (j : ρ) (lam : ℝ) : ℝ :=
  ∑ i : σ, Real.log (c i / cEq i) *
    (lam * (M.complexMatrix i (M.sourceComplex j) : ℝ) +
      (1 - lam) * (M.complexMatrix i (M.targetComplex j) : ℝ))

private noncomputable def auxLogSlope {σ κ ρ : Type*} [Fintype σ]
    (M : MassActionNetwork σ κ ρ ℝ) (cEq c : σ → ℝ) (j : ρ) : ℝ :=
  ∑ i : σ, Real.log (c i / cEq i) * (-M.stoichiometricMatrixRing ℝ i j)

private noncomputable def auxThetaDeriv {σ κ ρ : Type*} [Fintype σ] [Fintype ρ]
    (M : MassActionNetwork σ κ ρ ℝ) (cEq c : σ → ℝ) (lam : ℝ) : ℝ :=
  ∑ j : ρ, M.massActionFlux cEq j * M.auxLogSlope cEq c j *
    Real.exp (M.auxLogExponent cEq c j lam)

private noncomputable def auxThetaDeriv2 {σ κ ρ : Type*} [Fintype σ] [Fintype ρ]
    (M : MassActionNetwork σ κ ρ ℝ) (cEq c : σ → ℝ) (lam : ℝ) : ℝ :=
  ∑ j : ρ, M.massActionFlux cEq j * (M.auxLogSlope cEq c j) ^ 2 *
    Real.exp (M.auxLogExponent cEq c j lam)

private lemma hasDerivAt_auxLogExponent {σ κ ρ : Type*} [Fintype σ]
    (M : MassActionNetwork σ κ ρ ℝ) (cEq c : σ → ℝ) (j : ρ) (lam : ℝ) :
    HasDerivAt (M.auxLogExponent cEq c j) (M.auxLogSlope cEq c j) lam := by
  refine HasDerivAt.fun_sum fun i _ ↦ ?_
  have hlin : HasDerivAt (fun t : ℝ ↦ t * (M.complexMatrix i (M.sourceComplex j) : ℝ) +
      (1 - t) * (M.complexMatrix i (M.targetComplex j) : ℝ))
      (1 * (M.complexMatrix i (M.sourceComplex j) : ℝ) +
        (-1) * (M.complexMatrix i (M.targetComplex j) : ℝ)) lam := by
    simpa only [id_eq, zero_sub] using ((hasDerivAt_id lam).mul_const _).fun_add
      (((hasDerivAt_const lam (1 : ℝ)).fun_sub (hasDerivAt_id lam)).mul_const _)
  convert hlin.const_mul (Real.log (c i / cEq i)) using 1
  rw [stoichiometricMatrixRing_apply]; ring

private lemma hasDerivAt_hornJacksonAuxTheta_all {σ κ ρ : Type*} [Fintype σ] [Fintype ρ]
    (M : MassActionNetwork σ κ ρ ℝ) (cEq c : σ → ℝ) (lam : ℝ) :
    HasDerivAt (M.hornJacksonAuxTheta cEq c) (M.auxThetaDeriv cEq c lam) lam ∧
      HasDerivAt (M.auxThetaDeriv cEq c) (M.auxThetaDeriv2 cEq c lam) lam := by
  refine ⟨?_, ?_⟩
  · rw [show M.hornJacksonAuxTheta cEq c = fun t ↦ ∑ j : ρ, M.massActionFlux cEq j *
        Real.exp (M.auxLogExponent cEq c j t) from funext fun t ↦ M.hornJacksonAuxTheta_def _ _ t]
    refine (HasDerivAt.fun_sum fun j (_ : j ∈ (Finset.univ : Finset ρ)) ↦
      (M.hasDerivAt_auxLogExponent cEq c j lam).exp.const_mul
        (M.massActionFlux cEq j)).congr_deriv ?_
    simp only [auxThetaDeriv]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  · refine (HasDerivAt.fun_sum fun j (_ : j ∈ (Finset.univ : Finset ρ)) ↦
      (M.hasDerivAt_auxLogExponent cEq c j lam).exp.const_mul
        (M.massActionFlux cEq j * M.auxLogSlope cEq c j)).congr_deriv ?_
    simp only [auxThetaDeriv2]; exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma auxLogExponent_one {σ κ ρ : Type*} [Fintype σ]
    (M : MassActionNetwork σ κ ρ ℝ) {cEq c : σ → ℝ} (hc : c ∈ PaperLib.ODE.posOrthant σ)
    (hcEq : cEq ∈ PaperLib.ODE.posOrthant σ) (j : ρ) :
    Real.exp (M.auxLogExponent cEq c j 1) =
      M.complexMonomial (fun i ↦ c i / cEq i) (M.sourceComplex j) := by
  rw [show M.auxLogExponent cEq c j 1 = ∑ i : σ, (M.complexMatrix i (M.sourceComplex j) : ℝ) *
      Real.log (c i / cEq i) from Finset.sum_congr rfl fun i _ ↦ by ring,
    ← M.log_complexMonomial_ratio hc hcEq (M.sourceComplex j),
    Real.exp_log (M.complexMonomial_pos (fun i ↦ div_pos (hc i) (hcEq i)) _)]

private lemma auxLogExponent_zero {σ κ ρ : Type*} [Fintype σ]
    (M : MassActionNetwork σ κ ρ ℝ) {cEq c : σ → ℝ} (hc : c ∈ PaperLib.ODE.posOrthant σ)
    (hcEq : cEq ∈ PaperLib.ODE.posOrthant σ) (j : ρ) :
    Real.exp (M.auxLogExponent cEq c j 0) =
      M.complexMonomial (fun i ↦ c i / cEq i) (M.targetComplex j) := by
  rw [show M.auxLogExponent cEq c j 0 = ∑ i : σ, (M.complexMatrix i (M.targetComplex j) : ℝ) *
      Real.log (c i / cEq i) from Finset.sum_congr rfl fun i _ ↦ by ring,
    ← M.log_complexMonomial_ratio hc hcEq (M.targetComplex j),
    Real.exp_log (M.complexMonomial_pos (fun i ↦ div_pos (hc i) (hcEq i)) _)]

private lemma posLog_sub_mem_orthCompl_of_hornJacksonAuxTheta_deriv_eq_zero {σ κ ρ : Type*}
    [Fintype σ] [Fintype ρ] [DecidableEq κ] (M : MassActionNetwork σ κ ρ ℝ)
    (hr : M.HasPosRates) {cEq c : σ → ℝ} (hcEq : cEq ∈ PaperLib.ODE.posOrthant σ)
    (hcb : M.IsComplexBalanced cEq) (hc : c ∈ PaperLib.ODE.posOrthant σ)
    (hderiv1 : deriv (M.hornJacksonAuxTheta cEq c) 1 = 0) :
    PaperLib.ODE.posLog c - PaperLib.ODE.posLog cEq ∈
      PaperLib.ODE.orthCompl (M.stoichiometricSubspace ℝ) := by
  have h01 : M.hornJacksonAuxTheta cEq c 0 = M.hornJacksonAuxTheta cEq c 1 := by
    rw [M.hornJacksonAuxTheta_def, M.hornJacksonAuxTheta_def]
    simp_rw [show ∀ j lam, Real.exp (∑ i : σ, Real.log (c i / cEq i) *
        (lam * (M.complexMatrix i (M.sourceComplex j) : ℝ) +
          (1 - lam) * (M.complexMatrix i (M.targetComplex j) : ℝ))) =
        Real.exp (M.auxLogExponent cEq c j lam) from fun _ _ ↦ rfl]
    simp_rw [M.auxLogExponent_zero hc hcEq, M.auxLogExponent_one hc hcEq]
    exact (M.sum_flux_complexMonomial_eq_of_isComplexBalanced hcb _).symm
  obtain ⟨c₁, hc₁_mem, hc₁_deriv⟩ := exists_hasDerivAt_eq_zero zero_lt_one
    (continuous_iff_continuousAt.mpr fun t ↦
      (M.hasDerivAt_hornJacksonAuxTheta_all cEq c t).1.continuousAt).continuousOn h01
    fun t _ ↦ (M.hasDerivAt_hornJacksonAuxTheta_all cEq c t).1
  have hθ₁_1 : M.auxThetaDeriv cEq c 1 = 0 :=
    (M.hasDerivAt_hornJacksonAuxTheta_all cEq c 1).1.deriv.symm.trans hderiv1
  obtain ⟨c₂, _, hc₂_deriv⟩ := exists_hasDerivAt_eq_zero hc₁_mem.2
    (continuous_iff_continuousAt.mpr fun t ↦
      (M.hasDerivAt_hornJacksonAuxTheta_all cEq c t).2.continuousAt).continuousOn
    (hc₁_deriv.trans hθ₁_1.symm) fun t _ ↦ (M.hasDerivAt_hornJacksonAuxTheta_all cEq c t).2
  have hflux_pos (j : ρ) : 0 < M.massActionFlux cEq j :=
    mul_pos (hr j) (M.complexMonomial_pos hcEq _)
  have ha_zero (j : ρ) : M.auxLogSlope cEq c j = 0 := by
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_nonneg
      (mul_nonneg (hflux_pos j).le (sq_nonneg _)) (Real.exp_pos _).le).mp hc₂_deriv j (mem_univ j)
    have hre : (M.massActionFlux cEq j * Real.exp (M.auxLogExponent cEq c j c₂)) *
        (M.auxLogSlope cEq c j) ^ 2 = 0 := by linarith
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hre).resolve_left
      (mul_pos (hflux_pos j) (Real.exp_pos _)).ne')
  rw [PaperLib.ODE.mem_orthCompl_iff]
  intro w hw
  have hfi : M.IsStoichiometricFirstIntegral (PaperLib.ODE.posLog c - PaperLib.ODE.posLog cEq) :=
      fun j ↦ by
    calc (∑ i : σ, (PaperLib.ODE.posLog c - PaperLib.ODE.posLog cEq) i *
          M.stoichiometricMatrixRing ℝ i j)
      _ = -M.auxLogSlope cEq c j := by
          dsimp only [auxLogSlope]; rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [Pi.sub_apply, PaperLib.ODE.posLog_apply]
          rw [Real.log_div (hc i).ne' (hcEq i).ne']; ring
      _ = 0 := neg_eq_zero.mpr (ha_zero j)
  rw [dotProduct_comm]
  exact (M.isStoichiometricFirstIntegral_iff_forall_mem_stoichiometricSubspace _).mp hfi w hw

/-- **Horn--Jackson theorem (1972)**: if `M` has strictly positive rates and is complex-balanced
at `cEq > 0`, then every strictly positive steady state `c` (`M.massActionDrift c = 0`) satisfies
`posLog c - posLog cEq ∈ (stoichiometricSubspace ℝ)⊥`. -/
theorem posLog_sub_mem_orthCompl_of_steadyState {σ κ ρ : Type*} [Fintype σ] [Fintype ρ]
    [DecidableEq κ] (M : MassActionNetwork σ κ ρ ℝ) (hr : M.HasPosRates) {cEq : σ → ℝ}
    (hcEq : cEq ∈ PaperLib.ODE.posOrthant σ) (hcb : M.IsComplexBalanced cEq) {c : σ → ℝ}
    (hc : c ∈ PaperLib.ODE.posOrthant σ) (hst : M.massActionDrift c = 0) :
    PaperLib.ODE.posLog c - PaperLib.ODE.posLog cEq ∈
      PaperLib.ODE.orthCompl (M.stoichiometricSubspace ℝ) := by
  have hd1 := (M.hasDerivAt_hornJacksonAuxTheta_all cEq c 1).1.deriv
  have hst_sum : M.auxThetaDeriv cEq c 1 = 0 := by
    dsimp only [auxThetaDeriv, auxLogSlope]; simp_rw [M.auxLogExponent_one hc hcEq]
    calc (∑ j : ρ, M.massActionFlux cEq j *
          (∑ i : σ, Real.log (c i / cEq i) * (-M.stoichiometricMatrixRing ℝ i j)) *
          M.complexMonomial (fun i ↦ c i / cEq i) (M.sourceComplex j))
      _ = -∑ i : σ, Real.log (c i / cEq i) * M.massActionDrift c i := by
          simp_rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [massActionDrift_apply, Finset.mul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [M.massActionFlux_eq_mul_complexMonomial_div (c := c) hcEq j]; ring
      _ = 0 := by simp only [hst, Pi.zero_apply, mul_zero, Finset.sum_const_zero, neg_zero]
  exact M.posLog_sub_mem_orthCompl_of_hornJacksonAuxTheta_deriv_eq_zero hr hcEq hcb hc
    (hd1.trans hst_sum)

/-- Every strictly positive steady state of a network admitting a positive complex-balanced state
is itself complex-balanced. -/
theorem isComplexBalanced_of_steadyState {σ κ ρ : Type*} [Fintype σ] [Fintype ρ] [DecidableEq κ]
    (M : MassActionNetwork σ κ ρ ℝ) (hr : M.HasPosRates) {cEq : σ → ℝ}
    (hcEq : cEq ∈ PaperLib.ODE.posOrthant σ) (hcb : M.IsComplexBalanced cEq) {c : σ → ℝ}
    (hc : c ∈ PaperLib.ODE.posOrthant σ) (hst : M.massActionDrift c = 0) :
    M.IsComplexBalanced c :=
  M.isComplexBalanced_of_posLog_sub_mem_orthCompl hcEq hc hcb
    (M.posLog_sub_mem_orthCompl_of_steadyState hr hcEq hcb hc hst)

/-- Log-linear orthogonality uniqueness: if `c, cStar ∈ posOrthant σ` satisfy `c - cStar ∈ S`
and `posLog c - posLog cStar ∈ S⊥`, then `c = cStar`. -/
theorem eq_of_sub_mem_of_posLog_sub_mem_orthCompl {σ : Type*} [Fintype σ]
    (S : Submodule ℝ (σ → ℝ)) {c cStar : σ → ℝ} (hc : c ∈ PaperLib.ODE.posOrthant σ)
    (hcStar : cStar ∈ PaperLib.ODE.posOrthant σ) (hsub : c - cStar ∈ S)
    (hlog : PaperLib.ODE.posLog c - PaperLib.ODE.posLog cStar ∈ PaperLib.ODE.orthCompl S) :
    c = cStar := by
  have hdot : (c - cStar) ⬝ᵥ (PaperLib.ODE.posLog c - PaperLib.ODE.posLog cStar) = 0 :=
    PaperLib.ODE.mem_orthCompl_iff.mp hlog (c - cStar) hsub
  have hterm_nn : ∀ i ∈ (Finset.univ : Finset σ),
      0 ≤ (c - cStar) i * (PaperLib.ODE.posLog c - PaperLib.ODE.posLog cStar) i := fun i _ ↦ by
    simp only [Pi.sub_apply, PaperLib.ODE.posLog_apply]
    rcases le_total (c i) (cStar i) with hle | hge
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hle)
        (sub_nonpos.mpr (Real.log_le_log (hc i) hle))
    · exact mul_nonneg (sub_nonneg.mpr hge) (sub_nonneg.mpr (Real.log_le_log (hcStar i) hge))
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hdot
  refine funext fun i ↦ ?_
  have hi := hzero i (mem_univ i)
  simp only [Pi.sub_apply, PaperLib.ODE.posLog_apply, mul_eq_zero, sub_eq_zero] at hi
  exact hi.elim id (Real.log_injOn_pos (hc i) (hcStar i))

/-- Uniqueness of strictly positive complex-balanced equilibria within each stoichiometric
compatibility class. -/
theorem eq_of_isComplexBalanced_of_sub_mem_stoichiometricSubspace {σ κ ρ : Type*} [Fintype σ]
    [Fintype ρ] [DecidableEq κ] (M : MassActionNetwork σ κ ρ ℝ) (hr : M.HasPosRates)
    {c cStar : σ → ℝ} (hc : c ∈ PaperLib.ODE.posOrthant σ)
    (hcStar : cStar ∈ PaperLib.ODE.posOrthant σ)
    (hcb : M.IsComplexBalanced c) (hcbStar : M.IsComplexBalanced cStar)
    (hsub : c - cStar ∈ M.stoichiometricSubspace ℝ) : c = cStar :=
  eq_of_sub_mem_of_posLog_sub_mem_orthCompl (M.stoichiometricSubspace ℝ) hc hcStar hsub
    (M.posLog_sub_mem_orthCompl_of_steadyState hr hcStar hcbStar hc hcb.massActionDrift_eq_zero)

/-- Uniqueness of strictly positive steady states in each stoichiometric compatibility class for
any network admitting a positive complex-balanced equilibrium `cEq`. -/
theorem eq_of_steadyState_of_sub_mem_stoichiometricSubspace {σ κ ρ : Type*} [Fintype σ]
    [Fintype ρ] [DecidableEq κ] (M : MassActionNetwork σ κ ρ ℝ) (hr : M.HasPosRates)
    {cEq c cStar : σ → ℝ} (hcEq : cEq ∈ PaperLib.ODE.posOrthant σ) (hcb : M.IsComplexBalanced cEq)
    (hc : c ∈ PaperLib.ODE.posOrthant σ) (hcStar : cStar ∈ PaperLib.ODE.posOrthant σ)
    (hst : M.massActionDrift c = 0) (hstStar : M.massActionDrift cStar = 0)
    (hsub : c - cStar ∈ M.stoichiometricSubspace ℝ) : c = cStar :=
  M.eq_of_isComplexBalanced_of_sub_mem_stoichiometricSubspace hr hc hcStar
    (M.isComplexBalanced_of_steadyState hr hcEq hcb hc hst)
    (M.isComplexBalanced_of_steadyState hr hcEq hcb hcStar hstStar) hsub

end HornJackson

/-! ## Boundedness, Origin Exclusion, and Siegel--MacLean Convergence -/

section GlobalDynamics

private lemma continuous_boltzmannH {σ : Type*} [Fintype σ] {cEq : σ → ℝ}
    (hcEq : ∀ i, cEq i ≠ 0) : Continuous (fun c : σ → ℝ ↦ ODE.boltzmannH c cEq) := by
  have hfun : (fun c : σ → ℝ ↦ ODE.boltzmannH c cEq) =
      fun c ↦ ∑ i : σ, (cEq i * ((c i / cEq i) * Real.log (c i / cEq i)) - c i) := by
    ext c; rw [ODE.boltzmannH_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hci : c i = 0
    · simp [hci]
    · field_simp [hcEq i]
  rw [hfun]
  have _hterm (i : σ) :
      Continuous (fun c : σ → ℝ ↦ cEq i * ((c i / cEq i) * Real.log (c i / cEq i)) - c i) := by
    have hcoord : Continuous (fun c : σ → ℝ ↦ c i) := continuous_apply i
    exact (continuous_const.mul (Real.continuous_mul_log.comp (hcoord.div_const (cEq i)))).sub
      hcoord
  fun_prop

private lemma antitoneOn_boltzmannH_complexBalance {σ κ ρ : Type*} [Fintype σ] [Fintype ρ]
    [DecidableEq κ] (M : MassActionNetwork σ κ ρ ℝ) (hr : M.HasNonnegRates) {cEq : σ → ℝ}
    (hcEq : cEq ∈ PaperLib.ODE.posOrthant σ) (hcb : M.IsComplexBalanced cEq) {a : ℝ} {x : ℝ → σ → ℝ}
    (hx_cont : ContinuousOn x (Ici a))
    (hx_deriv : ∀ t ∈ Ioi a, HasDerivAt x (M.massActionDrift (x t)) t)
    (hxa : x a ∈ PaperLib.ODE.posOrthant σ) :
    AntitoneOn (fun t ↦ ODE.boltzmannH (x t) cEq) (Ici a) := by
  have hx_pos := M.pos_along_trajectory_on_Ici hr hx_cont hx_deriv hxa
  refine antitoneOn_of_deriv_nonpos (convex_Ici a)
    ((continuous_boltzmannH fun i ↦ (hcEq i).ne').comp_continuousOn hx_cont)
    (fun t ht ↦ by
      rw [interior_Ici] at ht
      exact (M.hasDerivAt_boltzmannH_complexBalance hcEq (hx_pos t ht.le)
        (hx_deriv t ht)).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ by
      rw [interior_Ici] at ht
      exact M.deriv_boltzmannH_complexBalance_nonpos hr hcEq hcb (hx_pos t ht.le) (hx_deriv t ht))

private lemma scalar_le_max_exp_two_mul_boltzmann_term {s y : ℝ} (hs : 0 ≤ s) (hy : 0 < y) :
    s ≤ max (Real.exp 2 * y) (s * (Real.log (s / y) - 1)) := by
  rcases le_or_gt s (Real.exp 2 * y) with hle | hgt
  · exact hle.trans (le_max_left _ _)
  · have hlog : 2 < Real.log (s / y) := by
      simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 2) ((lt_div_iff₀ hy).mpr hgt)
    exact (show s ≤ s * (Real.log (s / y) - 1) by nlinarith).trans (le_max_right _ _)

private lemma scalar_kl_term_ge_neg {s y : ℝ} (hs : 0 ≤ s) (hy : 0 < y) :
    -y ≤ s * (Real.log (s / y) - 1) := by
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · simp [hy.le]
  · have hlog := Real.log_le_sub_one_of_pos (div_pos hy hs_pos)
    rw [Real.log_div hy.ne' hs_pos.ne'] at hlog
    have hlog' : -(Real.log (s / y)) ≤ y / s - 1 := by
      rw [Real.log_div hs_pos.ne' hy.ne']; linarith
    have hmul := mul_le_mul_of_nonneg_left hlog' hs_pos.le
    have hcancel : s * (y / s - 1) = y - s := by
      rw [mul_sub, mul_div_cancel₀ _ hs_pos.ne', mul_one]
    linarith

/-- **Siegel--MacLean boundedness (2000, Lemma 3.5)**: if `M` has nonnegative rates and is
complex-balanced at `cEq > 0`, then every trajectory starting in `PaperLib.ODE.posOrthant σ` stays
bounded for `t ≥ a`. -/
theorem isBounded_of_isComplexBalanced {σ κ ρ : Type*} [Fintype σ] [Fintype ρ] [DecidableEq κ]
    (M : MassActionNetwork σ κ ρ ℝ) (hr : M.HasNonnegRates) {cEq : σ → ℝ}
    (hcEq : cEq ∈ PaperLib.ODE.posOrthant σ) (hcb : M.IsComplexBalanced cEq) {a : ℝ} {x : ℝ → σ → ℝ}
    (hx_cont : ContinuousOn x (Ici a))
    (hx_deriv : ∀ t ∈ Ioi a, HasDerivAt x (M.massActionDrift (x t)) t)
    (hxa : x a ∈ PaperLib.ODE.posOrthant σ) : Bornology.IsBounded (x '' Ici a) := by
  classical
  have hx_pos := M.pos_along_trajectory_on_Ici hr hx_cont hx_deriv hxa
  have hanti := M.antitoneOn_boltzmannH_complexBalance hr hcEq hcb hx_cont hx_deriv hxa
  have hsum_nn : 0 ≤ ∑ j : σ, Real.exp 2 * cEq j :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (Real.exp_pos 2).le (hcEq j).le
  rw [Metric.isBounded_iff_subset_closedBall (0 : σ → ℝ)]
  refine ⟨max 0 (ODE.boltzmannH (x a) cEq + ∑ j : σ, cEq j) + ∑ j : σ, Real.exp 2 * cEq j, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right,
    pi_norm_le_iff_of_nonneg (add_nonneg (le_max_left _ _) hsum_nn)]
  intro i
  rw [Real.norm_eq_abs, abs_of_pos (hx_pos t ht i)]
  have hterm_le : x t i * (Real.log (x t i / cEq i) - 1) ≤
      ODE.boltzmannH (x a) cEq + ∑ j : σ, cEq j := by
    have hH_le := hanti le_rfl ht ht
    have hrest : -∑ j ∈ Finset.univ.erase i, cEq j ≤
        ∑ j ∈ Finset.univ.erase i, x t j * (Real.log (x t j / cEq j) - 1) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun j _ ↦ scalar_kl_term_ge_neg (hx_pos t ht j).le (hcEq j)
    have hsplit : ODE.boltzmannH (x t) cEq = x t i * (Real.log (x t i / cEq i) - 1) +
        ∑ j ∈ Finset.univ.erase i, x t j * (Real.log (x t j / cEq j) - 1) := by
      rw [ODE.boltzmannH_def, ← Finset.add_sum_erase Finset.univ _ (mem_univ i)]
    have hsum_erase : ∑ j ∈ Finset.univ.erase i, cEq j ≤ ∑ j : σ, cEq j :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun j _ _ ↦ (hcEq j).le
    linarith
  have h1 : Real.exp 2 * cEq i ≤ ∑ j : σ, Real.exp 2 * cEq j :=
    Finset.single_le_sum (fun j _ ↦ mul_nonneg (Real.exp_pos 2).le (hcEq j).le) (mem_univ i)
  rcases le_max_iff.mp (scalar_le_max_exp_two_mul_boltzmann_term (hx_pos t ht i).le (hcEq i))
    with hleft | hright
  · linarith [le_max_left (0 : ℝ) (ODE.boltzmannH (x a) cEq + ∑ j : σ, cEq j)]
  · linarith [le_max_right (0 : ℝ) (ODE.boltzmannH (x a) cEq + ∑ j : σ, cEq j)]

/-- **Origin exclusion for complex-balanced trajectories**: for nonempty species `σ`, nonnegative
rates, and a positive complex-balanced state `cEq`, the origin `0 : σ → ℝ` cannot belong to the
ω-limit set of any positive trajectory. -/
theorem not_zero_mem_omegaLimitSet_of_isComplexBalanced {σ κ ρ : Type*} [Nonempty σ] [Fintype σ]
    [Fintype ρ] [DecidableEq κ] (M : MassActionNetwork σ κ ρ ℝ) (hr : M.HasNonnegRates)
    {cEq : σ → ℝ} (hcEq : cEq ∈ PaperLib.ODE.posOrthant σ) (hcb : M.IsComplexBalanced cEq) {a : ℝ}
    {x : ℝ → σ → ℝ} (hx_cont : ContinuousOn x (Ici a))
    (hx_deriv : ∀ t ∈ Ioi a, HasDerivAt x (M.massActionDrift (x t)) t)
    (hxa : x a ∈ PaperLib.ODE.posOrthant σ) : (0 : σ → ℝ) ∉ ODE.omegaLimitSet x := by
  intro hmem
  have hx_pos := M.pos_along_trajectory_on_Ici hr hx_cont hx_deriv hxa
  have hanti := M.antitoneOn_boltzmannH_complexBalance hr hcEq hcb hx_cont hx_deriv hxa
  obtain ⟨t_seq, ht_ge, ht_lim, hx_lim⟩ := (ODE.mem_omegaLimitSet_iff_exists_seq_ge a).mp hmem
  obtain ⟨k₀, hk₀⟩ := (Filter.eventually_all.mpr fun i : σ ↦
    ((continuous_apply i).continuousAt.tendsto.comp hx_lim).eventually
      (Iio_mem_nhds (hcEq i))).exists
  have hH0_neg : ODE.boltzmannH (x (t_seq k₀)) cEq < 0 := by
    rw [ODE.boltzmannH_def]
    refine Finset.sum_neg (fun i _ ↦ ?_) Finset.univ_nonempty
    have hxi_pos := hx_pos (t_seq k₀) (ht_ge k₀) i
    have hlog := Real.log_neg (div_pos hxi_pos (hcEq i)) ((div_lt_one (hcEq i)).mpr (hk₀ i))
    exact mul_neg_of_pos_of_neg hxi_pos (by linarith)
  have hH_le := (ht_lim.eventually (eventually_ge_atTop (t_seq k₀))).mono fun k hk ↦
    hanti (ht_ge k₀) (ht_ge k) hk
  have hH_lim : Tendsto (fun k ↦ ODE.boltzmannH (x (t_seq k)) cEq) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ODE.boltzmannH_zero_left] using
      (continuous_boltzmannH fun i ↦ (hcEq i).ne').continuousAt.tendsto.comp hx_lim
  linarith [le_of_tendsto hH_lim hH_le]

private lemma tendsto_boltzmannH_of_isComplexBalanced {σ κ ρ : Type*} [Fintype σ] [Fintype ρ]
    [DecidableEq κ] (M : MassActionNetwork σ κ ρ ℝ) (hr : M.HasNonnegRates) {cEq : σ → ℝ}
    (hcEq : cEq ∈ PaperLib.ODE.posOrthant σ) (hcb : M.IsComplexBalanced cEq) {a : ℝ} {x : ℝ → σ → ℝ}
    (hx_cont : ContinuousOn x (Ici a))
    (hx_deriv : ∀ t ∈ Ioi a, HasDerivAt x (M.massActionDrift (x t)) t)
    (hxa : x a ∈ PaperLib.ODE.posOrthant σ) :
    ∃ L : ℝ, Tendsto (fun t ↦ ODE.boltzmannH (x t) cEq) atTop (𝓝 L) := by
  have hx_pos := M.pos_along_trajectory_on_Ici hr hx_cont hx_deriv hxa
  have hanti := M.antitoneOn_boltzmannH_complexBalance hr hcEq hcb hx_cont hx_deriv hxa
  let H : ℝ → ℝ := fun t ↦ ODE.boltzmannH (x t) cEq
  have hbdd : BddBelow (H '' Ici a) := ⟨-∑ i : σ, cEq i, by
    rintro _ ⟨t, ht, rfl⟩; exact ODE.boltzmannH_ge_neg_sum (fun i ↦ (hx_pos t ht i).le) hcEq⟩
  have hne : (H '' Ici a).Nonempty := ⟨H a, a, le_rfl, rfl⟩
  refine ⟨sInf (H '' Ici a), tendsto_order.mpr ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩⟩
  · exact (eventually_ge_atTop a).mono fun t ht ↦ hb.trans_le (csInf_le hbdd ⟨t, ht, rfl⟩)
  · obtain ⟨_, ⟨t₁, ht₁, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hne hb
    exact (eventually_ge_atTop t₁).mono fun t ht ↦ (hanti ht₁ (ht₁.trans ht) ht).trans_lt hlt

private noncomputable def clampPi {σ : Type*} {R : ℝ} (hR0 : 0 ≤ R) (v : σ → ℝ) : σ → ℝ :=
  fun i ↦ (Set.projIcc 0 R hR0 (v i) : ℝ)

private lemma clampPi_eq_self {σ : Type*} {R : ℝ} (hR0 : 0 ≤ R) {v : σ → ℝ}
    (hv : ∀ i : σ, 0 ≤ v i ∧ v i ≤ R) : clampPi hR0 v = v :=
  funext fun i ↦ congrArg Subtype.val (Set.projIcc_of_mem hR0 (hv i))

private noncomputable def clampedDrift {σ κ ρ : Type*} [Fintype σ] [Fintype ρ]
    (M : MassActionNetwork σ κ ρ ℝ) {R : ℝ} (hR0 : 0 ≤ R) (v : σ → ℝ) : σ → ℝ :=
  M.massActionDrift (clampPi hR0 v)

private lemma lipschitzWith_clampedDrift {σ κ ρ : Type*} [Fintype σ] [Fintype ρ]
    (M : MassActionNetwork σ κ ρ ℝ) {R : ℝ} (hR0 : 0 ≤ R) :
    ∃ L : ℝ≥0, LipschitzWith L (M.clampedDrift hR0) := by
  obtain ⟨L₀, hL₀⟩ := M.exists_lipschitzOnWith_massActionDrift_of_isCompact
    (isCompact_closedBall (0 : σ → ℝ) R)
  refine ⟨L₀, LipschitzWith.of_dist_le_mul fun v₁ v₂ ↦ ?_⟩
  have hball (v : σ → ℝ) : clampPi hR0 v ∈ Metric.closedBall (0 : σ → ℝ) R := by
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hR0]
    intro i; have hmem := (Set.projIcc 0 R hR0 (v i)).2
    change |(Set.projIcc 0 R hR0 (v i) : ℝ)| ≤ R
    rw [abs_of_nonneg hmem.1]; exact hmem.2
  refine (hL₀.dist_le_mul _ (hball v₁) _ (hball v₂)).trans (mul_le_mul_of_nonneg_left ?_ L₀.2)
  rw [dist_pi_le_iff dist_nonneg]
  exact fun i ↦ ((LipschitzWith.projIcc hR0).dist_le_mul (v₁ i) (v₂ i)).trans
    (by simpa only [NNReal.coe_one, one_mul] using dist_le_pi_dist v₁ v₂ i)

private lemma gronwall_dist_shifted_sol {σ κ ρ : Type*} [Fintype σ] [Fintype ρ]
    (M : MassActionNetwork σ κ ρ ℝ) {a R : ℝ} (hR0 : 0 ≤ R) {L : ℝ≥0}
    (hv_lip : LipschitzWith L (M.clampedDrift hR0))
    {x y : ℝ → σ → ℝ} (hx_cont : ContinuousOn x (Ici a))
    (hx_deriv : ∀ t ∈ Ioi a, HasDerivAt x (M.massActionDrift (x t)) t)
    (hx_box : ∀ t ≥ a, ∀ i : σ, 0 ≤ x t i ∧ x t i ≤ R)
    {δ : ℝ} (hy_cont : ContinuousOn y (Icc 0 δ))
    (hy_deriv : ∀ u ∈ Ioo 0 δ, HasDerivAt y (M.clampedDrift hR0 (y u)) u)
    {p : σ → ℝ} (hy_0 : y 0 = p) {tk s : ℝ} (htk : a ≤ tk) (hs : s ∈ Icc 0 δ) :
    dist (x (tk + s)) (y s) ≤ ‖x tk - p‖ * Real.exp ((L : ℝ) * δ) := by
  let xk : ℝ → σ → ℝ := fun u ↦ x (tk + u)
  have hxk_cont : ContinuousOn xk (Icc 0 δ) := hx_cont.comp
    (continuous_const.add continuous_id).continuousOn fun u hu ↦ le_add_of_le_of_nonneg htk hu.1
  have hxk_deriv : ∀ u ∈ Ioo 0 δ, HasDerivAt xk (M.clampedDrift hR0 (xk u)) u := fun u hu ↦ by
    have har : a < tk + u := by linarith [htk, show (0 : ℝ) < u from hu.1]
    have hdx : HasDerivAt xk ((1 : ℝ) • M.massActionDrift (x (tk + u))) u :=
      (hx_deriv (tk + u) har).scomp u (by simpa using (hasDerivAt_id u).const_add tk)
    rw [one_smul] at hdx
    have hv_eq : M.clampedDrift hR0 (xk u) = M.massActionDrift (x (tk + u)) := by
      rw [clampedDrift, clampPi_eq_self hR0 (hx_box (tk + u) har.le)]
    exact hv_eq ▸ hdx
  have hgr := ODE.norm_sol_sub_le_of_perturbed (v₁ := fun _ ↦ M.clampedDrift hR0)
    (v₂ := fun _ ↦ M.clampedDrift hR0) (s := fun _ ↦ Set.univ) (a := 0) (b := δ) (L := L)
    (δ := 0) hxk_cont hxk_deriv (fun _ _ ↦ mem_univ _) hy_cont hy_deriv (fun _ _ ↦ mem_univ _)
    (fun _ _ z₁ _ z₂ _ ↦ hv_lip.norm_sub_le z₁ z₂) (fun _ _ ↦ by simp) s hs
  rw [gronwallBound_ε0, sub_zero] at hgr; rw [dist_eq_norm]
  refine hgr.trans ?_
  rw [show xk 0 - y 0 = x tk - p by simp [xk, hy_0]]
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 L.2)) (norm_nonneg _)

private lemma exists_local_clamped_pos_sol {σ κ ρ : Type*} [Nonempty σ] [Fintype σ] [Fintype ρ]
    (M : MassActionNetwork σ κ ρ ℝ) {R : ℝ} (hR0 : 0 ≤ R) {L : ℝ≥0}
    (hv_lip : LipschitzWith L (M.clampedDrift hR0))
    {p : σ → ℝ} (hp_pos : p ∈ PaperLib.ODE.posOrthant σ) (hp_lt : ∀ i : σ, p i < R) :
    ∃ (δ : ℝ) (y : ℝ → σ → ℝ), 0 < δ ∧ ContinuousOn y (Icc 0 δ) ∧ y 0 = p ∧
      (∀ s ∈ Icc 0 δ, y s ∈ PaperLib.ODE.posOrthant σ) ∧
      (∀ s ∈ Ioo 0 δ, HasDerivAt y (M.clampedDrift hR0 (y s)) s) ∧
      (∀ s ∈ Ioo 0 δ, HasDerivAt y (M.massActionDrift (y s)) s) := by
  obtain ⟨y, hy_cont, hy_0, _, hy_deriv, -, -⟩ :=
    ODE.existsUnique_sol_on_Icc_of_lipschitz (v := fun _ ↦ M.clampedDrift hR0) zero_le_one
      (fun _ ↦ continuousOn_const) (fun _ _ ↦ hv_lip) p
  let ε : ℝ := (Finset.univ : Finset σ).inf' Finset.univ_nonempty fun i ↦ min (p i) (R - p i)
  have hε_pos : 0 < ε := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦
    lt_min (hp_pos i) (sub_pos.mpr (hp_lt i))
  have hε_le (i : σ) : ε ≤ p i ∧ ε ≤ R - p i :=
    let h := Finset.inf'_le (f := fun j ↦ min (p j) (R - p j)) (mem_univ i)
    ⟨h.trans (min_le_left _ _), h.trans (min_le_right _ _)⟩
  obtain ⟨r, hr_pos, hr_sub⟩ :=
    Metric.continuousOn_iff.mp hy_cont 0 ⟨le_rfl, zero_le_one⟩ ε hε_pos
  let δ : ℝ := min (r / 2) 1
  have hδ_pos : 0 < δ := lt_min (half_pos hr_pos) zero_lt_one
  have hδ_le_one : δ ≤ 1 := min_le_right _ _
  have hy_coord (s : ℝ) (hs : s ∈ Icc 0 δ) (i : σ) : |(y s - p) i| < ε := by
    have hlt := hr_sub s ⟨hs.1, hs.2.trans hδ_le_one⟩ (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
      exact hs.2.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hr_pos)))
    have hnorm : |(y s - p) i| ≤ ‖y s - p‖ := by
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm (y s - p) i
    exact hnorm.trans_lt (by simpa only [dist_eq_norm, hy_0] using hlt)
  have hy_pos : ∀ s ∈ Icc 0 δ, y s ∈ PaperLib.ODE.posOrthant σ := fun s hs i ↦ by
    linarith [(abs_lt.mp (hy_coord s hs i)).1, (hε_le i).1,
      show y s i - p i = (y s - p) i from rfl]
  have hy_box : ∀ s ∈ Icc 0 δ, ∀ i : σ, 0 ≤ y s i ∧ y s i ≤ R := fun s hs i ↦
    ⟨(hy_pos s hs i).le, by
      linarith [(abs_lt.mp (hy_coord s hs i)).2, (hε_le i).2,
        show y s i - p i = (y s - p) i from rfl]⟩
  refine ⟨δ, y, hδ_pos, hy_cont.mono (Icc_subset_Icc_right hδ_le_one), hy_0, hy_pos,
    fun s hs ↦ hy_deriv s ⟨hs.1, hs.2.trans_le hδ_le_one⟩, fun s hs ↦ ?_⟩
  have hd := hy_deriv s ⟨hs.1, hs.2.trans_le hδ_le_one⟩
  have hclamp : M.clampedDrift hR0 (y s) = M.massActionDrift (y s) := by
    rw [clampedDrift, clampPi_eq_self hR0 (hy_box s (Ioo_subset_Icc_self hs))]
  rwa [hclamp] at hd

private lemma exists_local_pos_omegaLimitSet_curve {σ κ ρ : Type*} [Nonempty σ] [Fintype σ]
    [Fintype ρ] (M : MassActionNetwork σ κ ρ ℝ) {a R : ℝ} (hR0 : 0 ≤ R) {x : ℝ → σ → ℝ}
    (hx_cont : ContinuousOn x (Ici a))
    (hx_deriv : ∀ t ∈ Ioi a, HasDerivAt x (M.massActionDrift (x t)) t)
    (hx_box : ∀ t ≥ a, ∀ i : σ, 0 ≤ x t i ∧ x t i ≤ R)
    {p : σ → ℝ} (hp_mem : p ∈ ODE.omegaLimitSet x) (hp_pos : p ∈ PaperLib.ODE.posOrthant σ)
    (hp_lt : ∀ i : σ, p i < R) :
    ∃ (δ : ℝ) (y : ℝ → σ → ℝ), 0 < δ ∧ ContinuousOn y (Icc 0 δ) ∧ y 0 = p ∧
      (∀ s ∈ Icc 0 δ, y s ∈ PaperLib.ODE.posOrthant σ) ∧
      (∀ s ∈ Ioo 0 δ, HasDerivAt y (M.massActionDrift (y s)) s) ∧
      (∀ s ∈ Icc 0 δ, y s ∈ ODE.omegaLimitSet x) := by
  obtain ⟨L, hv_lip⟩ := M.lipschitzWith_clampedDrift hR0
  obtain ⟨δ, y, hδ_pos, hy_cont, hy_0, hy_pos, hy_clamp_deriv, hy_deriv⟩ :=
    M.exists_local_clamped_pos_sol hR0 hv_lip hp_pos hp_lt
  obtain ⟨t_seq, ht_ge, ht_lim, hx_lim⟩ := (ODE.mem_omegaLimitSet_iff_exists_seq_ge a).mp hp_mem
  refine ⟨δ, y, hδ_pos, hy_cont, hy_0, hy_pos, hy_deriv, fun s hs ↦ ?_⟩
  have h_lim_k : Tendsto (fun k ↦ ‖x (t_seq k) - p‖ * Real.exp ((L : ℝ) * δ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, sub_self, norm_zero, zero_mul] using
      (hx_lim.sub (tendsto_const_nhds (x := p))).norm.mul_const (Real.exp ((L : ℝ) * δ))
  exact (ODE.mem_omegaLimitSet_iff_exists_seq).mpr
    ⟨fun k ↦ t_seq k + s, tendsto_atTop_mono (fun k ↦ le_add_of_nonneg_right hs.1) ht_lim,
      tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ ↦ dist_nonneg)
        (fun k ↦ M.gronwall_dist_shifted_sol hR0 hv_lip hx_cont hx_deriv hx_box hy_cont
          hy_clamp_deriv hy_0 (ht_ge k) hs) h_lim_k)⟩

/-- **Siegel--MacLean convergence theorem (2000, Theorem 3.2)**: if `M` has strictly positive
rates and admits a positive complex-balanced equilibrium `cEq`, then any positive ω-limit point
`p ∈ ODE.omegaLimitSet x ∩ PaperLib.ODE.posOrthant σ` of a positive trajectory `x` is
complex-balanced and is the full limit `x t → p` as `t → ∞`. -/
theorem tendsto_of_mem_omegaLimitSet_posOrthant_of_isComplexBalanced {σ κ ρ : Type*} [Fintype σ]
    [Fintype ρ] [DecidableEq κ] (M : MassActionNetwork σ κ ρ ℝ) (hr : M.HasPosRates)
    {cEq : σ → ℝ} (hcEq : cEq ∈ PaperLib.ODE.posOrthant σ) (hcb : M.IsComplexBalanced cEq) {a : ℝ}
    {x : ℝ → σ → ℝ} (hx_cont : ContinuousOn x (Ici a))
    (hx_deriv : ∀ t ∈ Ioi a, HasDerivAt x (M.massActionDrift (x t)) t)
    (hxa : x a ∈ PaperLib.ODE.posOrthant σ) {p : σ → ℝ} (hp_mem : p ∈ ODE.omegaLimitSet x)
    (hp_pos : p ∈ PaperLib.ODE.posOrthant σ) : M.IsComplexBalanced p ∧ Tendsto x atTop (𝓝 p) := by
  classical
  by_cases hσ : Nonempty σ
  · have hx_pos := M.pos_along_trajectory_on_Ici hr.hasNonnegRates hx_cont hx_deriv hxa
    have hbdd := M.isBounded_of_isComplexBalanced hr.hasNonnegRates hcEq hcb hx_cont hx_deriv hxa
    obtain ⟨R₀, hR₀⟩ := hbdd.subset_closedBall (0 : σ → ℝ)
    let R : ℝ := max R₀ (‖p‖ + 1) + 1
    have hR0 : (0 : ℝ) ≤ R := by linarith [norm_nonneg p, le_max_right R₀ (‖p‖ + 1)]
    have hp_lt_R (i : σ) : p i < R := by
      have h1 : p i ≤ ‖p‖ := (le_abs_self (p i)).trans
        (by simpa [Real.norm_eq_abs] using norm_le_pi_norm p i)
      linarith [le_max_right R₀ (‖p‖ + 1)]
    have hx_box (t : ℝ) (ht : t ≥ a) (i : σ) : 0 ≤ x t i ∧ x t i ≤ R := by
      have hmem := hR₀ (mem_image_of_mem x ht)
      rw [Metric.mem_closedBall, dist_zero_right] at hmem
      have hnorm : |x t i| ≤ ‖x t‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm (x t) i
      exact ⟨(hx_pos t ht i).le,
        ((le_abs_self _).trans (hnorm.trans hmem)).trans (by linarith [le_max_left R₀ (‖p‖ + 1)])⟩
    obtain ⟨δ, y, hδ_pos, hy_cont, hy_0, hy_pos, hy_deriv, hy_omega⟩ :=
      M.exists_local_pos_omegaLimitSet_curve hR0 hx_cont hx_deriv hx_box hp_mem hp_pos hp_lt_R
    obtain ⟨L_H, hH_lim⟩ :=
      M.tendsto_boltzmannH_of_isComplexBalanced hr.hasNonnegRates hcEq hcb hx_cont hx_deriv hxa
    have hy_H_const (s : ℝ) (hs : s ∈ Icc 0 δ) : ODE.boltzmannH (y s) cEq = L_H := by
      obtain ⟨u_seq, _, hu_lim, hxu_lim⟩ :=
        (ODE.mem_omegaLimitSet_iff_exists_seq_ge a).mp (hy_omega s hs)
      exact tendsto_nhds_unique
        ((continuous_boltzmannH fun i ↦ (hcEq i).ne').continuousAt.tendsto.comp hxu_lim)
        (hH_lim.comp hu_lim)
    have hy_cb_Ioo (s : ℝ) (hs : s ∈ Ioo 0 δ) : M.IsComplexBalanced (y s) := by
      have hd_zero : deriv (fun r ↦ ODE.boltzmannH (y r) cEq) s = 0 := by
        rw [Filter.EventuallyEq.deriv_eq (Filter.eventuallyEq_of_mem (Icc_mem_nhds hs.1 hs.2)
          hy_H_const), deriv_const]
      have hd_theta := M.hasDerivAt_boltzmannH_complexBalance hcEq
        (hy_pos s (Ioo_subset_Icc_self hs)) (hy_deriv s hs)
      exact M.isComplexBalanced_of_posLog_sub_mem_orthCompl hcEq
        (hy_pos s (Ioo_subset_Icc_self hs)) hcb
        (M.posLog_sub_mem_orthCompl_of_hornJacksonAuxTheta_deriv_eq_zero hr hcEq hcb
          (hy_pos s (Ioo_subset_Icc_self hs)) (by linarith [hd_theta.deriv, hd_zero]))
    have hy_eq_p (s : ℝ) (hs : s ∈ Icc 0 δ) : y s = p := funext fun i ↦ by
      have hci_deriv : ∀ r ∈ interior (Icc 0 δ),
          HasDerivWithinAt (fun u ↦ y u i) 0 (interior (Icc 0 δ)) r := fun r hr_mem ↦ by
        rw [interior_Icc] at hr_mem
        have hd0 : HasDerivAt y 0 r := by
          simpa only [(hy_cb_Ioo r hr_mem).massActionDrift_eq_zero] using hy_deriv r hr_mem
        exact (hasDerivAt_pi.mp hd0 i).hasDerivWithinAt
      have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 δ)
        ((continuous_apply i).comp_continuousOn hy_cont) hci_deriv fun _ _ ↦ le_rfl
      have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 δ)
        ((continuous_apply i).comp_continuousOn hy_cont) hci_deriv fun _ _ ↦ le_rfl
      exact (le_antisymm (hanti ⟨le_rfl, hδ_pos.le⟩ hs hs.1)
        (hmono ⟨le_rfl, hδ_pos.le⟩ hs hs.1)).trans (congrFun hy_0 i)
    have hp_cb : M.IsComplexBalanced p := by
      have hs_mem : δ / 2 ∈ Ioo 0 δ := ⟨half_pos hδ_pos, half_lt_self hδ_pos⟩
      simpa only [hy_eq_p (δ / 2) (Ioo_subset_Icc_self hs_mem)] using hy_cb_Ioo (δ / 2) hs_mem
    refine ⟨hp_cb, ?_⟩
    obtain ⟨t_seq, _, ht_lim, hx_lim⟩ := (ODE.mem_omegaLimitSet_iff_exists_seq_ge a).mp hp_mem
    obtain ⟨Lp, hLp⟩ := M.tendsto_boltzmannH_of_isComplexBalanced hr.hasNonnegRates hp_pos hp_cb
      hx_cont hx_deriv hxa
    have hLp_eq : Lp = -∑ i : σ, p i := by
      have h1 := (continuous_boltzmannH fun i ↦ (hp_pos i).ne').continuousAt.tendsto.comp hx_lim
      rw [tendsto_nhds_unique (hLp.comp ht_lim) h1, ODE.boltzmannH_self hp_pos]
    have hΩ_sub : ODE.omegaLimitSet x = {p} := by
      ext q
      refine ⟨fun hq ↦ ?_, fun hq ↦ (mem_singleton_iff.mp hq) ▸ hp_mem⟩
      obtain ⟨q_seq, hq_ge, hq_lim, hxq_lim⟩ := (ODE.mem_omegaLimitSet_iff_exists_seq_ge a).mp hq
      have hq_nn (i : σ) : 0 ≤ q i :=
        ge_of_tendsto ((continuous_apply i).continuousAt.tendsto.comp hxq_lim)
          (Eventually.of_forall fun k ↦ (hx_pos (q_seq k) (hq_ge k) i).le)
      have h1 := (continuous_boltzmannH fun i ↦ (hp_pos i).ne').continuousAt.tendsto.comp hxq_lim
      exact mem_singleton_iff.mpr ((ODE.boltzmannH_eq_neg_sum_iff hq_nn hp_pos).mp
        (tendsto_nhds_unique h1 (hLp_eq ▸ hLp.comp hq_lim)))
    have hinfDist := ODE.tendsto_infDist_omegaLimitSet_zero_of_isBounded hbdd
    rw [hΩ_sub] at hinfDist; simp_rw [Metric.infDist_singleton] at hinfDist
    exact tendsto_iff_dist_tendsto_zero.mpr hinfDist
  · rw [not_nonempty_iff] at hσ
    exact ⟨Subsingleton.elim p cEq ▸ hcb, by
      rw [show x = fun _ ↦ p from funext fun t ↦ Subsingleton.elim (x t) p]
      exact tendsto_const_nhds⟩

/-- **Global asymptotic stability within a stoichiometric compatibility class**: if `M` has
strictly positive rates, `cEq > 0` is complex-balanced, and
`cEq - x a ∈ M.stoichiometricSubspace ℝ`, then every positive ω-limit point
`p ∈ ODE.omegaLimitSet x ∩ PaperLib.ODE.posOrthant σ` equals `cEq` and `x t → cEq` as `t → ∞`. -/
theorem tendsto_eq_of_mem_omegaLimitSet_posOrthant_of_isComplexBalanced {σ κ ρ : Type*}
    [Fintype σ] [Fintype ρ] [DecidableEq κ] (M : MassActionNetwork σ κ ρ ℝ) (hr : M.HasPosRates)
    {cEq : σ → ℝ} (hcEq : cEq ∈ PaperLib.ODE.posOrthant σ) (hcb : M.IsComplexBalanced cEq) {a : ℝ}
    {x : ℝ → σ → ℝ} (hx_cont : ContinuousOn x (Ici a))
    (hx_deriv : ∀ t ∈ Ioi a, HasDerivAt x (M.massActionDrift (x t)) t)
    (hxa : x a ∈ PaperLib.ODE.posOrthant σ) (hcompat : cEq - x a ∈ M.stoichiometricSubspace ℝ)
    {p : σ → ℝ} (hp_mem : p ∈ ODE.omegaLimitSet x) (hp_pos : p ∈ PaperLib.ODE.posOrthant σ) :
    p = cEq ∧ Tendsto x atTop (𝓝 cEq) := by
  obtain ⟨hp_cb, hp_lim⟩ :=
    M.tendsto_of_mem_omegaLimitSet_posOrthant_of_isComplexBalanced hr hcEq hcb hx_cont hx_deriv
      hxa hp_mem hp_pos
  have hp_xa := M.mem_stoichiometricSubspace_sub_omegaLimitSet hx_cont hx_deriv hp_mem
  have hp_cEq : p - cEq ∈ M.stoichiometricSubspace ℝ := by
    rw [show p - cEq = (p - x a) - (cEq - x a) by abel]
    exact (M.stoichiometricSubspace ℝ).sub_mem hp_xa hcompat
  have heq_p :=
    M.eq_of_isComplexBalanced_of_sub_mem_stoichiometricSubspace hr hp_pos hcEq hp_cb hcb hp_cEq
  exact ⟨heq_p, heq_p ▸ hp_lim⟩

end GlobalDynamics

/-! ## Concrete Weak Reversibility, Uniqueness, and Sharpness Witnesses -/

section Witnesses

/-- Positive witness: `ODE.reversibleAssociationNetwork kf kr` is weakly reversible for arbitrary
rate parameters. -/
theorem reversibleAssociationNetwork_isWeaklyReversible {R : Type*} (kf kr : R) :
    (ODE.reversibleAssociationNetwork kf kr).IsWeaklyReversible := by
  rw [isWeaklyReversible_iff]; intro j; fin_cases j
  · exact DirReachable.step ((dirAdj_iff _ _ _).mpr ⟨1, rfl, rfl⟩)
  · exact DirReachable.step ((dirAdj_iff _ _ _).mpr ⟨0, rfl, rfl⟩)

/-- Uniqueness witness: on `ODE.reversibleAssociationNetwork (2 : ℝ) 1`, `(1, 2, 4)` is the unique
strictly positive steady state in its stoichiometric compatibility class. -/
theorem reversibleAssociationNetwork_unique_steadyState {c : Fin 3 → ℝ}
    (hc : c ∈ PaperLib.ODE.posOrthant (Fin 3))
    (hst : (ODE.reversibleAssociationNetwork (2 : ℝ) 1).massActionDrift c = 0)
    (hsub : c - (![1, 2, 4] : Fin 3 → ℝ) ∈
      (ODE.reversibleAssociationNetwork (2 : ℝ) 1).stoichiometricSubspace ℝ) :
    c = ![1, 2, 4] := by
  let M := ODE.reversibleAssociationNetwork (2 : ℝ) 1
  have hr : M.HasPosRates := fun j ↦ by
    fin_cases j
    · exact zero_lt_two
    · exact zero_lt_one
  have hcEq : (![1, 2, 4] : Fin 3 → ℝ) ∈ PaperLib.ODE.posOrthant (Fin 3) := fun i ↦ by
    fin_cases i <;> norm_num
  have hcb := M.isDetailedBalanced_implies_isComplexBalanced
    ODE.reversibleAssociationNetwork_isDetailedBalanced
  exact M.eq_of_steadyState_of_sub_mem_stoichiometricSubspace hr hcEq hcb hc hcEq hst
    hcb.massActionDrift_eq_zero hsub

/-- Negative witness: `ODE.decayNetwork k` (`X₀ → X₁`) is not weakly reversible. -/
theorem not_isWeaklyReversible_decayNetwork {R : Type*} (k : R) :
    ¬ (ODE.decayNetwork k).IsWeaklyReversible := by
  intro h; rw [isWeaklyReversible_iff] at h
  have h10 : Relation.ReflTransGen (ODE.decayNetwork k).DirAdj 1 0 := h 0
  have hfix : ∀ v : Fin 2, Relation.ReflTransGen (ODE.decayNetwork k).DirAdj 1 v → v = 1 := by
    intro v hv
    induction hv with
    | refl => rfl
    | @tail b c _ hbc ih =>
      subst ih; rw [dirAdj_iff] at hbc; obtain ⟨_, hsrc, _⟩ := hbc
      change (0 : Fin 2) = 1 at hsrc
      exact absurd hsrc (by decide)
  exact absurd (hfix 0 h10) (by decide)

/-- Sharpness witness for Horn--Feinberg weak reversibility: for any `k > 0`, `ODE.decayNetwork k`
admits no strictly positive complex-balanced concentration vector. -/
theorem not_isComplexBalanced_decayNetwork {k : ℝ} (hk : 0 < k) {c : Fin 2 → ℝ}
    (hc : c ∈ PaperLib.ODE.posOrthant (Fin 2)) : ¬ (ODE.decayNetwork k).IsComplexBalanced c :=
  fun hcb ↦ not_isWeaklyReversible_decayNetwork k (hcb.isWeaklyReversible (fun _ ↦ hk) hc)

end Witnesses

end ODE.MassActionNetwork
