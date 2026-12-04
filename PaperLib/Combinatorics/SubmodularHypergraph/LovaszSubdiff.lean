/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SubmodularHypergraph.Connectivity
public import PaperLib.Optimization.VariationalAnalysis.HilbertClarke

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lovász Extension Subdifferentials, Symmetric Homogeneity, and Order Compatibility

This module develops the convex subdifferential calculus of the Lovász extension on finite ground
sets, its symmetry and sign-scaling laws for normalized symmetric submodular functions, strict
coordinate-order compatibility (`CoordStrictCompatible`), hyperedge base-polytope support locality,
and discrete Choquet chain-prefix telescoping identities:

1. **Convex subdifferentials and base-polyhedron argmax duality**: `lovaszSubdiff`, equivalence
   with `basePolyhedron F` support maximization (`mem_lovaszSubdiff_iff_mem_basePolyhedron`),
   greedy subgradient membership (`greedyVec_mem_lovaszSubdiff`), support-function supremum formula
   (`lovaszExtension_eq_sSup_basePolyhedron`), global Lipschitz continuity, and bridge to
   `VariationalAnalysis.clarkeGradSubdiff` on `EuclideanSpace ℝ V`.
2. **Symmetric submodular calculus**: automatic nonnegativity
   (`nonneg_of_isSymmSubmodular_of_map_empty`), evenness
   (`lovaszExtension_neg_of_isSymmSubmodular`),
   absolute scalar homogeneity (`lovaszExtension_smul_abs`), set-valued sign scaling
   (`realSignSet`, `lovaszSubdiff_smul_of_ne_zero`, `signSet_smul_lovaszSubdiff_subset`,
   `lovaszSubdiff_zero_eq_basePolyhedron`), and constant-vector orthogonality
   (`sum_eq_zero_of_mem_lovaszSubdiff`).
3. **Strict coordinate-order compatibility**: `CoordStrictCompatible` (`x ⇀ x'`), preservation of
   antitone enumerations, subgradient inclusion (`lovaszSubdiff_subset_of_coordStrictCompatible`),
   and inner-product evaluation (`sum_mul_eq_lovaszExtension_of_coordStrictCompatible`).
4. **Hyperedge Lovász extensions and discrete Choquet telescoping**: `edgeLovasz`, `edgeSubdiff`,
   `edgeBasePolytope`, support vanishing outside `e`, coordinate locality on `e`, homogeneous
   oscillation formula (`edgeLovasz_of_isHomogeneous`), and chain-prefix telescoping
   (`lovaszExtension_eq_sum_chainPrefix`).

## Main declarations

* `SubmodularHypergraph.lovaszSubdiff`,
  `SubmodularHypergraph.mem_lovaszSubdiff_iff_mem_basePolyhedron`,
  `SubmodularHypergraph.greedyVec_mem_lovaszSubdiff`,
  `SubmodularHypergraph.lovaszExtension_eq_sSup_basePolyhedron`,
  `SubmodularHypergraph.clarkeGradSubdiff_lovaszExtension_eq`.
* `SubmodularHypergraph.realSignSet`,
  `SubmodularHypergraph.nonneg_of_isSymmSubmodular_of_map_empty`,
  `SubmodularHypergraph.lovaszExtension_neg_of_isSymmSubmodular`,
  `SubmodularHypergraph.lovaszExtension_smul_abs`,
  `SubmodularHypergraph.lovaszSubdiff_smul_of_ne_zero`,
  `SubmodularHypergraph.signSet_smul_lovaszSubdiff_subset`,
  `SubmodularHypergraph.sum_eq_zero_of_mem_lovaszSubdiff`.
* `SubmodularHypergraph.CoordStrictCompatible`,
  `SubmodularHypergraph.lovaszSubdiff_subset_of_coordStrictCompatible`,
  `SubmodularHypergraph.sum_mul_eq_lovaszExtension_of_coordStrictCompatible`.
* `SubmodularHypergraph.edgeLovasz`, `SubmodularHypergraph.edgeSubdiff`,
  `SubmodularHypergraph.edgeBasePolytope`,
  `SubmodularHypergraph.apply_eq_zero_of_mem_edgeBasePolytope`,
  `SubmodularHypergraph.edgeLovasz_congr_on_edge`,
  `SubmodularHypergraph.edgeLovasz_of_isHomogeneous`,
  `SubmodularHypergraph.lovaszExtension_eq_sum_chainPrefix`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators Finset InnerProductSpace

namespace SubmodularHypergraph

/-! ### Convex subdifferential of the Lovász extension and base-polyhedron duality -/

section LovaszSubdiff

/-- The convex subdifferential of `lovaszExtension F` at `x : V → ℝ`, consisting of all vectors
`y : V → ℝ` such that `∑ v, y v * (x' v - x v) ≤ lovaszExtension F x' - lovaszExtension F x` for
every `x' : V → ℝ`. -/
def lovaszSubdiff {V : Type*} [Fintype V] (F : Finset V → ℝ) (x : V → ℝ) : Set (V → ℝ) :=
  {y | ∀ x' : V → ℝ, ∑ v : V, y v * (x' v - x v) ≤ lovaszExtension F x' - lovaszExtension F x}

/-- Definitional formula for `SubmodularHypergraph.lovaszSubdiff`. -/
theorem lovaszSubdiff_def {V : Type*} [Fintype V] (F : Finset V → ℝ) (x : V → ℝ) :
    lovaszSubdiff F x =
      {y | ∀ x' : V → ℝ,
        ∑ v : V, y v * (x' v - x v) ≤ lovaszExtension F x' - lovaszExtension F x} := rfl

/-- Membership characterization for `SubmodularHypergraph.lovaszSubdiff`. -/
@[simp]
theorem mem_lovaszSubdiff_iff {V : Type*} [Fintype V] {F : Finset V → ℝ} {x y : V → ℝ} :
    y ∈ lovaszSubdiff F x ↔
      ∀ x' : V → ℝ, ∑ v : V, y v * (x' v - x v) ≤ lovaszExtension F x' - lovaszExtension F x :=
  Iff.rfl

/-- Convexity of `lovaszSubdiff F x`. -/
theorem convex_lovaszSubdiff {V : Type*} [Fintype V] (F : Finset V → ℝ) (x : V → ℝ) :
    Convex ℝ (lovaszSubdiff F x) := by
  intro y₁ hy₁ y₂ hy₂ a b ha hb hab x'
  have h1 := mul_le_mul_of_nonneg_left (hy₁ x') ha
  have h2 := mul_le_mul_of_nonneg_left (hy₂ x') hb
  have hlhs : ∑ v : V, (a • y₁ + b • y₂) v * (x' v - x v) =
      a * (∑ v : V, y₁ v * (x' v - x v)) + b * (∑ v : V, y₂ v * (x' v - x v)) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
      Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ by ring
  have habD : a * (lovaszExtension F x' - lovaszExtension F x) +
      b * (lovaszExtension F x' - lovaszExtension F x) =
      lovaszExtension F x' - lovaszExtension F x := by
    rw [← add_mul, hab, one_mul]
  linarith

/-- **Euler homogeneity identity for subgradients**: every `y ∈ lovaszSubdiff F x` satisfies
`∑ v : V, x v * y v = lovaszExtension F x`. -/
theorem sum_mul_eq_lovaszExtension_of_mem_lovaszSubdiff {V : Type*} [Fintype V]
    {F : Finset V → ℝ} {x y : V → ℝ} (hy : y ∈ lovaszSubdiff F x) :
    ∑ v : V, x v * y v = lovaszExtension F x := by
  have h0 := hy 0
  rw [lovaszExtension_zero, zero_sub] at h0
  have h0' : -(∑ v : V, x v * y v) ≤ -lovaszExtension F x := by
    refine (le_of_eq ?_).trans h0
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun v _ ↦ by simp [mul_comm]
  have h2 := hy ((2 : ℝ) • x)
  rw [lovaszExtension_smul_nonneg F zero_le_two x] at h2
  have h2' : ∑ v : V, x v * y v ≤ lovaszExtension F x := by
    have hsum : ∑ v : V, y v * (((2 : ℝ) • x) v - x v) = ∑ v : V, x v * y v :=
      Finset.sum_congr rfl fun v _ ↦ by simp [Pi.smul_apply, smul_eq_mul]; ring
    linarith
  linarith

/-- **Base-polyhedron characterization of `lovaszSubdiff`**: for a submodular set function `F`
with `F ∅ = 0`, `y ∈ lovaszSubdiff F x` if and only if `y ∈ basePolyhedron F` and
`∑ v, x v * y v = lovaszExtension F x`. -/
theorem mem_lovaszSubdiff_iff_mem_basePolyhedron {V : Type*} [Fintype V] [DecidableEq V]
    {F : Finset V → ℝ} (h0 : F ∅ = 0) (hsub : TauCeti.IsSubmodular F) {x y : V → ℝ} :
    y ∈ lovaszSubdiff F x ↔ y ∈ basePolyhedron F ∧ ∑ v : V, x v * y v = lovaszExtension F x := by
  constructor
  · intro hy
    have heq := sum_mul_eq_lovaszExtension_of_mem_lovaszSubdiff hy
    refine ⟨mem_basePolyhedron_iff.mpr ⟨mem_extendedPolymatroid_iff.mpr fun S ↦ ?_, ?_⟩, heq⟩
    · let ind : V → ℝ := fun v ↦ if v ∈ S then 1 else 0
      have hstep := hy (x + ind)
      have hsubadd := (isSubmodular_iff_lovaszExtension_subadditive h0).mp hsub x ind
      have hind := lovaszExtension_indicator_of_map_empty h0 S
      have hlhs : ∑ v : V, y v * ((x + ind) v - x v) = ∑ v ∈ S, y v := by
        simp only [Pi.add_apply, add_sub_cancel_left, ind, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_mem, Finset.univ_inter]
      linarith
    · have hp := hy (fun v ↦ x v + 1)
      have hm := hy (fun v ↦ x v + (-1))
      rw [lovaszExtension_add_const F x 1, h0, sub_zero, one_mul] at hp
      rw [lovaszExtension_add_const F x (-1), h0, sub_zero, neg_one_mul] at hm
      have hp' : ∑ v : V, y v ≤ F Finset.univ := by
        have hs : ∑ v : V, y v * (x v + 1 - x v) = ∑ v : V, y v := by simp
        linarith
      have hm' : -(∑ v : V, y v) ≤ -F Finset.univ := by
        have hs : ∑ v : V, y v * (x v + -1 - x v) = -(∑ v : V, y v) := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun v _ ↦ by ring
        linarith
      linarith
  · rintro ⟨hyB, heq⟩ x'
    have hle := sum_mul_le_lovaszExtension_of_mem_basePolyhedron h0 x' hyB
    have hdiff : ∑ v : V, y v * (x' v - x v) = ∑ v : V, x' v * y v - ∑ v : V, x v * y v := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun v _ ↦ by ring
    linarith

/-- Every antitone enumeration `σ` of `x` yields `greedyVec F σ ∈ lovaszSubdiff F x`. -/
theorem greedyVec_mem_lovaszSubdiff {V : Type*} [Fintype V] [DecidableEq V]
    {F : Finset V → ℝ} (h0 : F ∅ = 0) (hsub : TauCeti.IsSubmodular F) {x : V → ℝ} {n : ℕ}
    {σ : Fin n ≃ V} (hσ : Antitone (x ∘ σ)) :
    greedyVec F σ ∈ lovaszSubdiff F x := by
  rw [mem_lovaszSubdiff_iff_mem_basePolyhedron h0 hsub]
  exact ⟨greedyVec_mem_basePolyhedron h0 hsub σ, (lovaszExtension_eq_sum_greedyVec F hσ).symm⟩

/-- `lovaszSubdiff F x` is nonempty whenever `F ∅ = 0` and `F` is submodular. -/
theorem nonempty_lovaszSubdiff {V : Type*} [Fintype V] [DecidableEq V]
    {F : Finset V → ℝ} (h0 : F ∅ = 0) (hsub : TauCeti.IsSubmodular F) (x : V → ℝ) :
    (lovaszSubdiff F x).Nonempty :=
  let ⟨σ, hσ⟩ := exists_equiv_antitone x
  ⟨greedyVec F σ, greedyVec_mem_lovaszSubdiff h0 hsub hσ⟩

/-- `basePolyhedron F` is compact in `V → ℝ` on every finite ground set `V`. -/
theorem isCompact_basePolyhedron {V : Type*} [Fintype V] (F : Finset V → ℝ) :
    IsCompact (basePolyhedron F) := by
  classical
  let M : ℝ := ∑ v : V, (|F {v}| + |F Finset.univ| + |F (Finset.univ \ {v})|)
  have hclosed : IsClosed (basePolyhedron F) := by
    simp only [basePolyhedron_def, extendedPolymatroid_def]
    have hcsum : ∀ S : Finset V, Continuous (fun y : V → ℝ ↦ ∑ v ∈ S, y v) := by
      intro S
      induction S using Finset.cons_induction with
      | empty => simpa using continuous_const
      | cons a S ha ih =>
        have hfn : (fun y : V → ℝ ↦ ∑ v ∈ Finset.cons a S ha, y v) =
            fun y ↦ y a + ∑ v ∈ S, y v := funext fun _ ↦ Finset.sum_cons ha
        rw [hfn]
        exact (continuous_apply a).add ih
    have h1 : IsClosed {y : V → ℝ | ∀ S : Finset V, ∑ v ∈ S, y v ≤ F S} := by
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun S ↦ isClosed_le (hcsum S) continuous_const
    have h2 : IsClosed {y : V → ℝ | ∑ v : V, y v = F Finset.univ} :=
      isClosed_eq (hcsum Finset.univ) continuous_const
    exact h1.inter h2
  refine Metric.isCompact_iff_isClosed_bounded.mpr ⟨hclosed, ?_⟩
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨M, fun y hy ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right,
    pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun v _ ↦ by positivity)]
  intro v
  obtain ⟨hyE, hyU⟩ := mem_basePolyhedron_iff.mp hy
  have hle1 : y v ≤ F {v} := apply_le_singleton_of_mem_extendedPolymatroid hyE v
  have hle2 : ∑ u ∈ Finset.univ \ {v}, y u ≤ F (Finset.univ \ {v}) := hyE (Finset.univ \ {v})
  have hsplit : y v + ∑ u ∈ Finset.univ \ {v}, y u = ∑ u : V, y u := by
    rw [Finset.sdiff_singleton_eq_erase, Finset.add_sum_erase _ _ (Finset.mem_univ v)]
  have habs : |y v| ≤ |F {v}| + |F Finset.univ| + |F (Finset.univ \ {v})| := by
    rw [abs_le]
    constructor
    · linarith [neg_abs_le (F Finset.univ), le_abs_self (F (Finset.univ \ {v})),
        abs_nonneg (F {v})]
    · linarith [le_abs_self (F {v}), abs_nonneg (F Finset.univ),
        abs_nonneg (F (Finset.univ \ {v}))]
  exact habs.trans (Finset.single_le_sum
    (f := fun i : V ↦ |F {i}| + |F Finset.univ| + |F (Finset.univ \ {i})|)
    (fun _ _ ↦ by positivity) (Finset.mem_univ v))

/-- Support-function duality formula `lovaszExtension F x = sSup {⟨y, x⟩ | y ∈ basePolyhedron F}`
for normalized submodular set functions. -/
theorem lovaszExtension_eq_sSup_basePolyhedron {V : Type*} [Fintype V] [DecidableEq V]
    {F : Finset V → ℝ} (h0 : F ∅ = 0) (hsub : TauCeti.IsSubmodular F) (x : V → ℝ) :
    lovaszExtension F x = sSup ((fun y : V → ℝ ↦ ∑ v : V, x v * y v) '' basePolyhedron F) := by
  obtain ⟨σ, hσ⟩ := exists_equiv_antitone x
  have hmem : greedyVec F σ ∈ basePolyhedron F := greedyVec_mem_basePolyhedron h0 hsub σ
  have hbdd : BddAbove ((fun y : V → ℝ ↦ ∑ v : V, x v * y v) '' basePolyhedron F) := by
    refine ⟨lovaszExtension F x, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact sum_mul_le_lovaszExtension_of_mem_basePolyhedron h0 x hy
  apply le_antisymm
  · rw [lovaszExtension_eq_sum_greedyVec F hσ]
    exact le_csSup hbdd ⟨greedyVec F σ, hmem, rfl⟩
  · refine csSup_le ⟨_, greedyVec F σ, hmem, rfl⟩ ?_
    rintro _ ⟨y, hy, rfl⟩
    exact sum_mul_le_lovaszExtension_of_mem_basePolyhedron h0 x hy

/-- Global Lipschitz continuity of `lovaszExtension F` on `V → ℝ` when `F ∅ = 0` and `F` is
submodular. -/
theorem exists_lipschitzWith_lovaszExtension {V : Type*} [Fintype V] [DecidableEq V]
    {F : Finset V → ℝ} (h0 : F ∅ = 0) (hsub : TauCeti.IsSubmodular F) :
    ∃ K : NNReal, LipschitzWith K (lovaszExtension F) := by
  classical
  let K : NNReal :=
    Finset.univ.sup fun σ : Fin (Fintype.card V) ≃ V ↦ ∑ v : V, ‖greedyVec F σ v‖₊
  refine ⟨K, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  have hbound : ∀ a b : V → ℝ, lovaszExtension F a - lovaszExtension F b ≤ K * dist a b := by
    intro a b
    obtain ⟨σ, hσ⟩ := exists_equiv_antitone a
    have hsubg := greedyVec_mem_lovaszSubdiff h0 hsub hσ b
    have hdiff : lovaszExtension F a - lovaszExtension F b ≤
        ∑ v : V, greedyVec F σ v * (a v - b v) := by
      have hs : ∑ v : V, greedyVec F σ v * (b v - a v) =
          -(∑ v : V, greedyVec F σ v * (a v - b v)) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun v _ ↦ by ring
      linarith
    have hsum : ∑ v : V, greedyVec F σ v * (a v - b v) ≤
        (∑ v : V, ‖greedyVec F σ v‖) * dist a b := by
      calc ∑ v : V, greedyVec F σ v * (a v - b v)
        _ ≤ ∑ v : V, |greedyVec F σ v * (a v - b v)| :=
          Finset.sum_le_sum fun v _ ↦ le_abs_self _
        _ = ∑ v : V, ‖greedyVec F σ v‖ * dist (a v) (b v) :=
          Finset.sum_congr rfl fun v _ ↦ by rw [abs_mul, Real.norm_eq_abs, Real.dist_eq]
        _ ≤ ∑ v : V, ‖greedyVec F σ v‖ * dist a b :=
          Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left (dist_le_pi_dist a b v)
            (norm_nonneg _)
        _ = (∑ v : V, ‖greedyVec F σ v‖) * dist a b := (Finset.sum_mul _ _ _).symm
    have hK : (∑ v : V, ‖greedyVec F σ v‖) ≤ K := by
      have hsup : (∑ v : V, ‖greedyVec F σ v‖₊) ≤ K :=
        Finset.le_sup (f := fun τ : Fin (Fintype.card V) ≃ V ↦ ∑ v : V, ‖greedyVec F τ v‖₊)
          (Finset.mem_univ σ)
      have hcoe := NNReal.coe_le_coe.mpr hsup
      rwa [NNReal.coe_sum] at hcoe
    exact hdiff.trans (hsum.trans (mul_le_mul_of_nonneg_right hK dist_nonneg))
  rw [Real.dist_eq, abs_sub_le_iff]
  exact ⟨hbound x y, (hbound y x).trans_eq (by rw [dist_comm])⟩

/-- Bridge between `VariationalAnalysis.clarkeGradSubdiff` on `EuclideanSpace ℝ V` and
`lovaszSubdiff F` for normalized submodular functions. -/
theorem clarkeGradSubdiff_lovaszExtension_eq {V : Type*} [Fintype V] [DecidableEq V]
    {F : Finset V → ℝ} (h0 : F ∅ = 0) (hsub : TauCeti.IsSubmodular F)
    (x : EuclideanSpace ℝ V) :
    VariationalAnalysis.clarkeGradSubdiff
        (fun z : EuclideanSpace ℝ V ↦ lovaszExtension F z.ofLp) x =
      {g : EuclideanSpace ℝ V | g.ofLp ∈ lovaszSubdiff F x.ofLp} := by
  let fEuc : EuclideanSpace ℝ V → ℝ := fun z ↦ lovaszExtension F z.ofLp
  have hconv : ConvexOn ℝ Set.univ fEuc := by
    refine ⟨convex_univ, fun u _ w _ a b ha hb _ ↦ ?_⟩
    have hadd := (isSubmodular_iff_lovaszExtension_subadditive h0).mp hsub (a • u.ofLp) (b • w.ofLp)
    have h1 := lovaszExtension_smul_nonneg F ha u.ofLp
    have h2 := lovaszExtension_smul_nonneg F hb w.ofLp
    change lovaszExtension F (a • u.ofLp + b • w.ofLp) ≤
      a * lovaszExtension F u.ofLp + b * lovaszExtension F w.ofLp
    linarith
  obtain ⟨K, hlip⟩ := exists_lipschitzWith_lovaszExtension h0 hsub
  have hcont : Continuous fEuc := hlip.continuous.comp (PiLp.continuous_ofLp 2 _)
  rw [VariationalAnalysis.clarkeGradSubdiff_eq_convexGradSubdiff_of_convexOn hconv
    hcont.continuousAt]
  ext g
  simp only [Set.mem_ofPred_eq, fEuc, mem_lovaszSubdiff_iff]
  constructor
  · intro hg x'
    have h := hg (WithLp.toLp 2 x')
    have hin : ⟪g, WithLp.toLp 2 x' - x⟫_ℝ = ∑ v : V, g.ofLp v * (x' v - x.ofLp v) := by
      rw [PiLp.inner_apply]
      exact Finset.sum_congr rfl fun v _ ↦ by simp [mul_comm]
    linarith
  · intro hg y
    have h := hg y.ofLp
    have hin : ⟪g, y - x⟫_ℝ = ∑ v : V, g.ofLp v * (y.ofLp v - x.ofLp v) := by
      rw [PiLp.inner_apply]
      exact Finset.sum_congr rfl fun v _ ↦ by simp [mul_comm]
    linarith

end LovaszSubdiff

/-! ### Symmetric submodular Lovász extensions and sign scaling -/

section SymmetricLovasz

/-- Set-valued real sign correspondence `sgn(c)`: `{1}` for `c > 0`, `{-1}` for `c < 0`, and
`[-1, 1]` for `c = 0`. -/
def realSignSet (c : ℝ) : Set ℝ :=
  if 0 < c then {1} else if c < 0 then {-1} else Set.Icc (-1) 1

/-- Definitional formula for `SubmodularHypergraph.realSignSet`. -/
theorem realSignSet_def (c : ℝ) :
    realSignSet c = if 0 < c then {1} else if c < 0 then {-1} else Set.Icc (-1) 1 := rfl

/-- Evaluation of `realSignSet c` for `c > 0`. -/
theorem realSignSet_of_pos {c : ℝ} (hc : 0 < c) : realSignSet c = {1} := by
  simp [realSignSet_def, hc]

/-- Evaluation of `realSignSet c` for `c < 0`. -/
theorem realSignSet_of_neg {c : ℝ} (hc : c < 0) : realSignSet c = {-1} := by
  have hnp : ¬ 0 < c := not_lt_of_gt hc
  simp [realSignSet_def, hnp, hc]

/-- Evaluation of `realSignSet 0`. -/
@[simp]
theorem realSignSet_zero : realSignSet 0 = Set.Icc (-1) 1 := by simp [realSignSet_def]

/-- Every element `s ∈ realSignSet c` satisfies `|s| ≤ 1` and `s * c = |c|`. -/
theorem abs_le_one_and_mul_eq_abs_of_mem_realSignSet {c s : ℝ} (hs : s ∈ realSignSet c) :
    |s| ≤ 1 ∧ s * c = |c| := by
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · rw [realSignSet_of_neg hc, Set.mem_singleton_iff] at hs
    subst hs; simp [abs_of_neg hc]
  · rw [realSignSet_zero, Set.mem_Icc] at hs
    exact ⟨abs_le.mpr hs, by simp⟩
  · rw [realSignSet_of_pos hc, Set.mem_singleton_iff] at hs
    subst hs; simp [abs_of_pos hc]

/-- Every symmetric submodular function `F` with `F ∅ = 0` vanishes on `Finset.univ` and is
pointwise nonnegative (`0 ≤ F S` for all `S`). -/
theorem nonneg_of_isSymmSubmodular_of_map_empty {V : Type*} [Fintype V] [DecidableEq V]
    {F : Finset V → ℝ} (h0 : F ∅ = 0) (hsym : TauCeti.IsSymmSubmodular F) (S : Finset V) :
    0 ≤ F S := by
  have huniv : F Finset.univ = 0 := by rw [← Finset.compl_empty, hsym.symm, h0]
  have hsub := hsym.submodular.apply S Sᶜ
  change F (S ∪ Sᶜ) + F (S ∩ Sᶜ) ≤ F S + F Sᶜ at hsub
  rw [Finset.union_compl, Finset.inter_compl, huniv, h0, hsym.symm S] at hsub
  linarith

/-- For symmetric submodular `F` with `F ∅ = 0`, `(0 : V → ℝ) ∈ basePolyhedron F`. -/
theorem zero_mem_basePolyhedron_of_isSymmSubmodular {V : Type*} [Fintype V] [DecidableEq V]
    {F : Finset V → ℝ} (h0 : F ∅ = 0) (hsym : TauCeti.IsSymmSubmodular F) :
    (0 : V → ℝ) ∈ basePolyhedron F := by
  have huniv : F Finset.univ = 0 := by rw [← Finset.compl_empty, hsym.symm, h0]
  exact mem_basePolyhedron_iff.mpr ⟨mem_extendedPolymatroid_iff.mpr fun S ↦ by
    simpa using nonneg_of_isSymmSubmodular_of_map_empty h0 hsym S, by simp [huniv]⟩

/-- For a symmetric submodular function `F` with `F ∅ = 0`, `lovaszExtension F` is everywhere
nonnegative. -/
theorem lovaszExtension_nonneg_of_isSymmSubmodular {V : Type*} [Fintype V] [DecidableEq V]
    {F : Finset V → ℝ} (h0 : F ∅ = 0) (hsym : TauCeti.IsSymmSubmodular F) (x : V → ℝ) :
    0 ≤ lovaszExtension F x := by
  simpa using sum_mul_le_lovaszExtension_of_mem_basePolyhedron h0 x
    (zero_mem_basePolyhedron_of_isSymmSubmodular h0 hsym)

/-- **Evenness of the Lovász extension**: if `F` is symmetric (`F Sᶜ = F S`), then
`lovaszExtension F (-x) = lovaszExtension F x`. -/
theorem lovaszExtension_neg_of_isSymmSubmodular {V : Type*} [Fintype V] [DecidableEq V]
    {F : Finset V → ℝ} (hsym : TauCeti.IsSymmSubmodular F) (x : V → ℝ) :
    lovaszExtension F (-x) = lovaszExtension F x := by
  let n := Fintype.card V
  obtain ⟨σ, hσ⟩ := exists_equiv_antitone x
  let τ : Fin n ≃ V := Fin.revPerm.trans σ
  have hτ : Antitone ((-x) ∘ τ) := fun i j hij ↦
    neg_le_neg (hσ (Fin.rev_le_rev.mpr hij))
  rw [lovaszExtension_eq_sum_greedyVec F hτ, lovaszExtension_eq_sum_greedyVec F hσ,
    ← σ.sum_comp, ← σ.sum_comp]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hp1 : chainPrefix τ k.rev.succ = (chainPrefix σ k.castSucc)ᶜ := by
    ext w
    rw [mem_chainPrefix_iff, Finset.mem_compl, mem_chainPrefix_iff]
    have htw : τ.symm w = (σ.symm w).rev := by simp [τ]
    rw [htw, Fin.val_succ, Fin.val_castSucc, Fin.val_rev, Fin.val_rev]
    have hklt : k.val < n := k.isLt
    have hwlt : (σ.symm w).val < n := (σ.symm w).isLt
    omega
  have hp2 : chainPrefix τ k.rev.castSucc = (chainPrefix σ k.succ)ᶜ := by
    ext w
    rw [mem_chainPrefix_iff, Finset.mem_compl, mem_chainPrefix_iff]
    have htw : τ.symm w = (σ.symm w).rev := by simp [τ]
    rw [htw, Fin.val_succ, Fin.val_castSucc, Fin.val_rev, Fin.val_rev]
    have hklt : k.val < n := k.isLt
    have hwlt : (σ.symm w).val < n := (σ.symm w).isLt
    omega
  have hg : greedyVec F τ (σ k) = -greedyVec F σ (σ k) := by
    have hτk : σ k = τ k.rev := by simp [τ]
    conv_lhs => rw [hτk]
    rw [greedyVec_sigma, greedyVec_sigma, hp1, hp2, hsym.symm, hsym.symm]
    ring
  simp only [Pi.neg_apply, hg, neg_mul_neg]

/-- **Absolute scalar homogeneity**: for symmetric submodular `F` and any `c : ℝ`,
`lovaszExtension F (c • x) = |c| * lovaszExtension F x`. -/
theorem lovaszExtension_smul_abs {V : Type*} [Fintype V] [DecidableEq V]
    {F : Finset V → ℝ} (hsym : TauCeti.IsSymmSubmodular F) (c : ℝ) (x : V → ℝ) :
    lovaszExtension F (c • x) = |c| * lovaszExtension F x := by
  rcases le_or_gt 0 c with hc | hc
  · rw [abs_of_nonneg hc, lovaszExtension_smul_nonneg F hc x]
  · have hneg : c • x = -((-c) • x) := by ext v; simp [Pi.smul_apply]
    rw [hneg, lovaszExtension_neg_of_isSymmSubmodular hsym,
      lovaszExtension_smul_nonneg F (neg_nonneg.mpr hc.le) x, abs_of_neg hc]

/-- Symmetry of `basePolyhedron F` under negation when `F ∅ = 0` and `F` is symmetric submodular. -/
theorem neg_mem_basePolyhedron_of_isSymmSubmodular {V : Type*} [Fintype V] [DecidableEq V]
    {F : Finset V → ℝ} (h0 : F ∅ = 0) (hsym : TauCeti.IsSymmSubmodular F) {y : V → ℝ}
    (hy : y ∈ basePolyhedron F) : -y ∈ basePolyhedron F := by
  have huniv : F Finset.univ = 0 := by rw [← Finset.compl_empty, hsym.symm, h0]
  obtain ⟨hyE, hyU⟩ := mem_basePolyhedron_iff.mp hy
  refine mem_basePolyhedron_iff.mpr ⟨mem_extendedPolymatroid_iff.mpr fun S ↦ ?_, ?_⟩
  · have hsplit := Finset.sum_add_sum_compl S y
    have hSc : ∑ v ∈ Sᶜ, y v ≤ F Sᶜ := hyE Sᶜ
    rw [hyU, huniv] at hsplit
    rw [hsym.symm S] at hSc
    have hneg : ∑ v ∈ S, (-y) v = -(∑ v ∈ S, y v) := by simp [Finset.sum_neg_distrib]
    linarith
  · simp [Finset.sum_neg_distrib, hyU, huniv]

/-- At the origin `x = 0`, `lovaszSubdiff F 0 = basePolyhedron F` when `F ∅ = 0` and `F` is
submodular. -/
theorem lovaszSubdiff_zero_eq_basePolyhedron {V : Type*} [Fintype V] [DecidableEq V]
    {F : Finset V → ℝ} (h0 : F ∅ = 0) (hsub : TauCeti.IsSubmodular F) :
    lovaszSubdiff F 0 = basePolyhedron F := by
  ext y
  rw [mem_lovaszSubdiff_iff_mem_basePolyhedron h0 hsub]
  simp [lovaszExtension_zero]

/-- Inclusion `realSignSet c • lovaszSubdiff F x ⊆ lovaszSubdiff F (c • x)` for ALL `c : ℝ`
(including `c = 0`) when `F ∅ = 0` and `F` is symmetric submodular. -/
theorem signSet_smul_lovaszSubdiff_subset {V : Type*} [Fintype V] [DecidableEq V]
    {F : Finset V → ℝ} (h0 : F ∅ = 0) (hsym : TauCeti.IsSymmSubmodular F) (c : ℝ) (x : V → ℝ) :
    {z | ∃ a ∈ realSignSet c, ∃ y ∈ lovaszSubdiff F x, z = a • y} ⊆
      lovaszSubdiff F (c • x) := by
  rintro _ ⟨a, ha, y, hy, rfl⟩
  obtain ⟨hyB, hyval⟩ := (mem_lovaszSubdiff_iff_mem_basePolyhedron h0 hsym.submodular).mp hy
  obtain ⟨ha_le, hac⟩ := abs_le_one_and_mul_eq_abs_of_mem_realSignSet ha
  rw [mem_lovaszSubdiff_iff_mem_basePolyhedron h0 hsym.submodular]
  refine ⟨?_, ?_⟩
  · have hnyB := neg_mem_basePolyhedron_of_isSymmSubmodular h0 hsym hyB
    have hconv := convex_basePolyhedron (R := ℝ) F hyB hnyB
      (a := (1 + a) / 2) (b := (1 - a) / 2)
      (by linarith [(abs_le.mp ha_le).1]) (by linarith [(abs_le.mp ha_le).2]) (by ring)
    have hcomb : ((1 + a) / 2) • y + ((1 - a) / 2) • (-y) = a • y := by
      ext v; simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rwa [hcomb] at hconv
  · rw [lovaszExtension_smul_abs hsym c x, ← hac, ← hyval, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ by simp [Pi.smul_apply, smul_eq_mul]; ring

/-- **Exact nonzero sign-scaling rule**: for `c ≠ 0` and symmetric submodular `F` with `F ∅ = 0`,
`lovaszSubdiff F (c • x) = {z | ∃ a ∈ realSignSet c, ∃ y ∈ lovaszSubdiff F x, z = a • y}`. -/
theorem lovaszSubdiff_smul_of_ne_zero {V : Type*} [Fintype V] [DecidableEq V]
    {F : Finset V → ℝ} (h0 : F ∅ = 0) (hsym : TauCeti.IsSymmSubmodular F) {c : ℝ} (hc : c ≠ 0)
    (x : V → ℝ) :
    lovaszSubdiff F (c • x) =
      {z | ∃ a ∈ realSignSet c, ∃ y ∈ lovaszSubdiff F x, z = a • y} := by
  apply Set.Subset.antisymm _ (signSet_smul_lovaszSubdiff_subset h0 hsym c x)
  intro z hz
  rcases lt_or_gt_of_ne hc with hneg | hpos
  · refine ⟨-1, by simp [realSignSet_of_neg hneg], -z, ?_, by simp⟩
    have hsub := signSet_smul_lovaszSubdiff_subset h0 hsym c⁻¹ (c • x)
    have hcinv : c⁻¹ < 0 := inv_lt_zero.mpr hneg
    have hmem : (-1 : ℝ) • z ∈ lovaszSubdiff F (c⁻¹ • (c • x)) :=
      hsub ⟨-1, by simp [realSignSet_of_neg hcinv], z, hz, rfl⟩
    simpa [inv_smul_smul₀ hc] using hmem
  · refine ⟨1, by simp [realSignSet_of_pos hpos], z, ?_, by simp⟩
    have hsub := signSet_smul_lovaszSubdiff_subset h0 hsym c⁻¹ (c • x)
    have hcinv : 0 < c⁻¹ := inv_pos.mpr hpos
    have hmem : (1 : ℝ) • z ∈ lovaszSubdiff F (c⁻¹ • (c • x)) :=
      hsub ⟨1, by simp [realSignSet_of_pos hcinv], z, hz, rfl⟩
    simpa [inv_smul_smul₀ hc] using hmem

/-- **Orthogonality to constants**: for symmetric submodular `F` with `F ∅ = 0` and any
`y ∈ lovaszSubdiff F x`, `∑ v : V, y v = 0`. -/
theorem sum_eq_zero_of_mem_lovaszSubdiff {V : Type*} [Fintype V] [DecidableEq V]
    {F : Finset V → ℝ} (h0 : F ∅ = 0) (hsym : TauCeti.IsSymmSubmodular F) {x y : V → ℝ}
    (hy : y ∈ lovaszSubdiff F x) : ∑ v : V, y v = 0 := by
  have huniv : F Finset.univ = 0 := by rw [← Finset.compl_empty, hsym.symm, h0]
  have hyB := ((mem_lovaszSubdiff_iff_mem_basePolyhedron h0 hsym.submodular).mp hy).1
  exact (mem_basePolyhedron_iff.mp hyB).2.trans huniv

/-- Constant-shift invariance `lovaszExtension F (x + c • 1) = lovaszExtension F x` for symmetric
submodular `F` with `F ∅ = 0`. -/
theorem lovaszExtension_add_const_of_isSymmSubmodular {V : Type*} [Fintype V] [DecidableEq V]
    {F : Finset V → ℝ} (h0 : F ∅ = 0) (hsym : TauCeti.IsSymmSubmodular F) (x : V → ℝ) (c : ℝ) :
    lovaszExtension F (fun v ↦ x v + c) = lovaszExtension F x := by
  have huniv : F Finset.univ = 0 := by rw [← Finset.compl_empty, hsym.symm, h0]
  rw [lovaszExtension_add_const, huniv, h0, sub_zero, mul_zero, add_zero]

end SymmetricLovasz

/-! ### Strict coordinate-order compatibility (`x ⇀ x'`) -/

section OrderCompatibility

/-- Strict coordinate-order compatibility `x ⇀ x'`: every strict coordinate inequality `x v < x u`
is preserved as `x' v < x' u`. -/
def CoordStrictCompatible {V : Type*} (x x' : V → ℝ) : Prop :=
  ∀ u v : V, x v < x u → x' v < x' u

/-- Definitional formula for `SubmodularHypergraph.CoordStrictCompatible`. -/
theorem coordStrictCompatible_def {V : Type*} (x x' : V → ℝ) :
    CoordStrictCompatible x x' = (∀ u v : V, x v < x u → x' v < x' u) := rfl

/-- Any antitone enumeration `σ` of `x'` is also an antitone enumeration of `x` whenever
`CoordStrictCompatible x x'`. -/
theorem antitone_of_coordStrictCompatible {V : Type*} {n : ℕ} {σ : Fin n ≃ V} {x x' : V → ℝ}
    (hcompat : CoordStrictCompatible x x') (hσ' : Antitone (x' ∘ σ)) :
    Antitone (x ∘ σ) := by
  intro i j hij
  by_contra hlt
  have hstrict : x' (σ i) < x' (σ j) := hcompat (σ j) (σ i) (not_le.mp hlt)
  exact not_le_of_gt hstrict (hσ' hij)

/-- **Order-compatibility subgradient inclusion**: if `F ∅ = 0`, `F` is submodular, and
`CoordStrictCompatible x x'`, then `lovaszSubdiff F x' ⊆ lovaszSubdiff F x`. -/
theorem lovaszSubdiff_subset_of_coordStrictCompatible {V : Type*} [Fintype V] [DecidableEq V]
    {F : Finset V → ℝ} (h0 : F ∅ = 0) (hsub : TauCeti.IsSubmodular F) {x x' : V → ℝ}
    (hcompat : CoordStrictCompatible x x') :
    lovaszSubdiff F x' ⊆ lovaszSubdiff F x := by
  intro y' hy'
  obtain ⟨hy'B, hy'val⟩ := (mem_lovaszSubdiff_iff_mem_basePolyhedron h0 hsub).mp hy'
  rw [mem_lovaszSubdiff_iff_mem_basePolyhedron h0 hsub]
  refine ⟨hy'B, ?_⟩
  obtain ⟨σ, hσ'⟩ := exists_equiv_antitone x'
  have hσ := antitone_of_coordStrictCompatible hcompat hσ'
  rw [lovaszExtension_eq_sum_greedyVec F hσ]
  rcases Nat.eq_zero_or_pos (Fintype.card V) with hcard0 | hcard_pos
  · have : IsEmpty V := Fintype.card_eq_zero_iff.mp hcard0
    simp
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hcard_pos.ne'
    let σ' : Fin (m + 1) ≃ V := (finCongr hm.symm).trans σ
    have hσ'x' : Antitone (x' ∘ σ') := fun i j hij ↦ hσ' (by simpa [σ'] using hij)
    have hσ'x : Antitone (x ∘ σ') := fun i j hij ↦ hσ (by simpa [σ'] using hij)
    rw [lovaszExtension_eq_sum_greedyVec F hσ'x'] at hy'val
    have hsum1 := sum_mul_eq_sum_sub_mul_chainPrefix σ' x' y'
    have hsum2 := sum_mul_eq_sum_sub_mul_chainPrefix σ' x' (greedyVec F σ')
    have huniv_eq : ∑ e : V, y' e = ∑ e : V, greedyVec F σ' e :=
      (mem_basePolyhedron_iff.mp hy'B).2.trans (sum_greedyVec_univ_of_map_empty h0 σ').symm
    have hterm_le : ∀ j : Fin m,
        (x' (σ' j.castSucc) - x' (σ' j.succ)) * ∑ e ∈ chainPrefix σ' j.castSucc.succ, y' e ≤
        (x' (σ' j.castSucc) - x' (σ' j.succ)) *
          ∑ e ∈ chainPrefix σ' j.castSucc.succ, greedyVec F σ' e := by
      intro j
      have hd : 0 ≤ x' (σ' j.castSucc) - x' (σ' j.succ) :=
        sub_nonneg.mpr (hσ'x' j.castSucc_le_succ)
      have hS : ∑ e ∈ chainPrefix σ' j.castSucc.succ, y' e ≤
          ∑ e ∈ chainPrefix σ' j.castSucc.succ, greedyVec F σ' e := by
        rw [sum_greedyVec_chainPrefix_of_map_empty h0]
        exact (mem_basePolyhedron_iff.mp hy'B).1 (chainPrefix σ' j.castSucc.succ)
      exact mul_le_mul_of_nonneg_left hS hd
    have hterm_eq : ∀ j : Fin m,
        (x' (σ' j.castSucc) - x' (σ' j.succ)) * ∑ e ∈ chainPrefix σ' j.castSucc.succ, y' e =
        (x' (σ' j.castSucc) - x' (σ' j.succ)) *
          ∑ e ∈ chainPrefix σ' j.castSucc.succ, greedyVec F σ' e := by
      intro j
      by_contra hne
      have hlt : (x' (σ' j.castSucc) - x' (σ' j.succ)) *
          ∑ e ∈ chainPrefix σ' j.castSucc.succ, y' e <
          (x' (σ' j.castSucc) - x' (σ' j.succ)) *
          ∑ e ∈ chainPrefix σ' j.castSucc.succ, greedyVec F σ' e :=
        lt_of_le_of_ne (hterm_le j) hne
      have hsum_lt := Finset.sum_lt_sum (fun i _ ↦ hterm_le i) ⟨j, Finset.mem_univ j, hlt⟩
      rw [huniv_eq] at hsum1
      linarith
    have hx_sum1 := sum_mul_eq_sum_sub_mul_chainPrefix σ' x y'
    have hx_sum2 := sum_mul_eq_sum_sub_mul_chainPrefix σ' x (greedyVec F σ')
    have hgx_eq : ∑ v : V, x v * greedyVec F σ' v = ∑ v : V, x v * greedyVec F σ v :=
      sum_mul_greedyVec_eq_of_antitone F hσ'x hσ
    rw [← hgx_eq, hx_sum1, hx_sum2, huniv_eq]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hdx : x (σ' j.castSucc) - x (σ' j.succ) = 0
    · simp [hdx]
    · have hgt : x (σ' j.succ) < x (σ' j.castSucc) :=
        lt_of_le_of_ne (hσ'x j.castSucc_le_succ) (sub_ne_zero.mp hdx).symm
      have hgt' : 0 < x' (σ' j.castSucc) - x' (σ' j.succ) :=
        sub_pos.mpr (hcompat _ _ hgt)
      have hjeq := mul_left_cancel₀ hgt'.ne' (hterm_eq j)
      rw [hjeq]

/-- If `CoordStrictCompatible x x'` and `y' ∈ lovaszSubdiff F x'`, then
`∑ v, x v * y' v = lovaszExtension F x`. -/
theorem sum_mul_eq_lovaszExtension_of_coordStrictCompatible {V : Type*} [Fintype V] [DecidableEq V]
    {F : Finset V → ℝ} (h0 : F ∅ = 0) (hsub : TauCeti.IsSubmodular F) {x x' y' : V → ℝ}
    (hcompat : CoordStrictCompatible x x') (hy' : y' ∈ lovaszSubdiff F x') :
    ∑ v : V, x v * y' v = lovaszExtension F x :=
  sum_mul_eq_lovaszExtension_of_mem_lovaszSubdiff
    (lovaszSubdiff_subset_of_coordStrictCompatible h0 hsub hcompat hy')

end OrderCompatibility

/-! ### Hyperedge Lovász extensions, support confinement, and discrete Choquet telescoping -/

section EdgeLovaszAndChoquet

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SubmodularHypergraph V)

/-- Lovász extension `f_e(x)` of the hyperedge cut function `G.edgeCut e`. -/
def edgeLovasz (e : Finset V) (x : V → ℝ) : ℝ := lovaszExtension (G.edgeCut e) x

/-- Definitional formula for `SubmodularHypergraph.edgeLovasz`. -/
theorem edgeLovasz_def (e : Finset V) (x : V → ℝ) :
    G.edgeLovasz e x = lovaszExtension (G.edgeCut e) x := rfl

/-- Convex subdifferential `∇f_e(x)` of `G.edgeLovasz e` at `x`. -/
def edgeSubdiff (e : Finset V) (x : V → ℝ) : Set (V → ℝ) := lovaszSubdiff (G.edgeCut e) x

/-- Definitional formula for `SubmodularHypergraph.edgeSubdiff`. -/
theorem edgeSubdiff_def (e : Finset V) (x : V → ℝ) :
    G.edgeSubdiff e x = lovaszSubdiff (G.edgeCut e) x := rfl

/-- Base polytope `B_e = basePolyhedron (G.edgeCut e)` of hyperedge `e`. -/
def edgeBasePolytope (e : Finset V) : Set (V → ℝ) := basePolyhedron (G.edgeCut e)

/-- Definitional formula for `SubmodularHypergraph.edgeBasePolytope`. -/
theorem edgeBasePolytope_def (e : Finset V) :
    G.edgeBasePolytope e = basePolyhedron (G.edgeCut e) := rfl

/-- Every vector `y ∈ G.edgeBasePolytope e` vanishes at all vertices `v ∉ e`. -/
theorem apply_eq_zero_of_mem_edgeBasePolytope {e : Finset V} {y : V → ℝ}
    (hy : y ∈ G.edgeBasePolytope e) {v : V} (hv : v ∉ e) : y v = 0 := by
  obtain ⟨hyE, hyU⟩ := mem_basePolyhedron_iff.mp hy
  have h1 : y v ≤ 0 := by
    have hle := apply_le_singleton_of_mem_extendedPolymatroid hyE v
    have hdisj : Disjoint ({v} : Finset V) e := Finset.disjoint_singleton_left.mpr hv
    rwa [G.edgeCut_eq_zero_of_disjoint hdisj] at hle
  have h2 : ∑ u ∈ ({v} : Finset V)ᶜ, y u ≤ 0 := by
    have hle := hyE ({v} : Finset V)ᶜ
    have hdisj : Disjoint ({v} : Finset V) e := Finset.disjoint_singleton_left.mpr hv
    rwa [G.edgeCut_compl, G.edgeCut_eq_zero_of_disjoint hdisj] at hle
  have hsplit := Finset.sum_add_sum_compl ({v} : Finset V) y
  rw [Finset.sum_singleton, hyU, G.edgeCut_univ] at hsplit
  linarith

/-- Every subgradient `y ∈ G.edgeSubdiff e x` vanishes at all vertices `v ∉ e`. -/
theorem apply_eq_zero_of_mem_edgeSubdiff {e : Finset V} {x y : V → ℝ}
    (hy : y ∈ G.edgeSubdiff e x) {v : V} (hv : v ∉ e) : y v = 0 :=
  G.apply_eq_zero_of_mem_edgeBasePolytope
    (((mem_lovaszSubdiff_iff_mem_basePolyhedron (G.edgeCut_empty e)
      (G.isSubmodular_edgeCut e)).mp hy).1) hv

/-- Coordinate locality: `G.edgeLovasz e x` depends only on the coordinates `{x v | v ∈ e}`. -/
theorem edgeLovasz_congr_on_edge {e : Finset V} {x x' : V → ℝ}
    (h : ∀ v ∈ e, x v = x' v) : G.edgeLovasz e x = G.edgeLovasz e x' := by
  rw [edgeLovasz_def, edgeLovasz_def,
    lovaszExtension_eq_sSup_basePolyhedron (G.edgeCut_empty e) (G.isSubmodular_edgeCut e) x,
    lovaszExtension_eq_sSup_basePolyhedron (G.edgeCut_empty e) (G.isSubmodular_edgeCut e) x']
  congr 1; ext val
  simp only [Set.mem_image]
  refine exists_congr fun y ↦ and_congr_right fun hy ↦ ?_
  have hsum : ∀ z : V → ℝ, ∑ v : V, z v * y v = ∑ v ∈ e, z v * y v := fun z ↦ by
    rw [← Finset.sum_subset (Finset.subset_univ e)]
    intro v _ hve; rw [G.apply_eq_zero_of_mem_edgeBasePolytope hy hve, mul_zero]
  rw [hsum x, hsum x', Finset.sum_congr rfl fun v hv ↦ by rw [h v hv]]

/-- Nonnegativity `0 ≤ G.edgeLovasz e x`. -/
theorem edgeLovasz_nonneg (e : Finset V) (x : V → ℝ) : 0 ≤ G.edgeLovasz e x :=
  lovaszExtension_nonneg_of_isSymmSubmodular (G.edgeCut_empty e) (G.isSymmSubmodular_edgeCut e) x

/-- Evenness `G.edgeLovasz e (-x) = G.edgeLovasz e x`. -/
@[simp]
theorem edgeLovasz_neg (e : Finset V) (x : V → ℝ) :
    G.edgeLovasz e (-x) = G.edgeLovasz e x :=
  lovaszExtension_neg_of_isSymmSubmodular (G.isSymmSubmodular_edgeCut e) x

/-- Absolute homogeneity `G.edgeLovasz e (c • x) = |c| * G.edgeLovasz e x`. -/
theorem edgeLovasz_smul (e : Finset V) (c : ℝ) (x : V → ℝ) :
    G.edgeLovasz e (c • x) = |c| * G.edgeLovasz e x :=
  lovaszExtension_smul_abs (G.isSymmSubmodular_edgeCut e) c x

/-- Constant-shift invariance `G.edgeLovasz e (x + const c) = G.edgeLovasz e x`. -/
theorem edgeLovasz_add_const (e : Finset V) (x : V → ℝ) (c : ℝ) :
    G.edgeLovasz e (fun v ↦ x v + c) = G.edgeLovasz e x :=
  lovaszExtension_add_const_of_isSymmSubmodular (G.edgeCut_empty e)
    (G.isSymmSubmodular_edgeCut e) x c

/-- Indicator evaluation `G.edgeLovasz e (1_S) = G.edgeCut e S`. -/
theorem edgeLovasz_indicator (e S : Finset V) :
    G.edgeLovasz e (fun v ↦ if v ∈ S then 1 else 0) = G.edgeCut e S :=
  lovaszExtension_indicator_of_map_empty (G.edgeCut_empty e) S

/-- **Discrete Choquet / chain-prefix telescoping formula**: for any normalized set function `F`
(`F ∅ = 0`) and antitone enumeration `σ : Fin (m + 1) ≃ V` of `x`,
`lovaszExtension F x = ∑_{j} (x(σ j) - x(σ(j+1))) * F(chainPrefix σ (j+1)) + x(σ_last) * F univ`.
-/
theorem lovaszExtension_eq_sum_chainPrefix {W : Type*} [Fintype W] {F : Finset W → ℝ}
    (h0 : F ∅ = 0) {m : ℕ} (σ : Fin (m + 1) ≃ W) {x : W → ℝ} (hσ : Antitone (x ∘ σ)) :
    lovaszExtension F x =
      (∑ j : Fin m,
        (x (σ j.castSucc) - x (σ j.succ)) * F (chainPrefix σ j.castSucc.succ)) +
        x (σ (Fin.last m)) * F Finset.univ := by
  classical
  rw [lovaszExtension_eq_sum_greedyVec F hσ, sum_mul_eq_sum_sub_mul_chainPrefix σ x (greedyVec F σ),
    sum_greedyVec_univ_of_map_empty h0 σ]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [sum_greedyVec_chainPrefix_of_map_empty h0 σ j.castSucc.succ]

private theorem fin_sum_castSucc_sub_succ :
    ∀ (m : ℕ) (g : Fin (m + 1) → ℝ),
      (∑ j : Fin m, (g j.castSucc - g j.succ)) = g 0 - g (Fin.last m)
  | 0, g => by simp [Fin.last]
  | m + 1, g => by
    rw [Fin.sum_univ_castSucc]
    let g' : Fin (m + 1) → ℝ := fun k ↦ g k.castSucc
    have hsum : (∑ i : Fin m, (g i.castSucc.castSucc - g i.castSucc.succ)) =
        ∑ i : Fin m, (g' i.castSucc - g' i.succ) := rfl
    rw [hsum, fin_sum_castSucc_sub_succ m g']
    have h0 : g' 0 = g 0 := rfl
    have hl1 : g' (Fin.last m) = g (Fin.last m).castSucc := rfl
    have hl2 : (Fin.last m).succ = Fin.last (m + 1) := rfl
    rw [h0, hl1, hl2]
    ring

/-- **Homogeneous hyperedge oscillation formula**: when `G.IsHomogeneous` and `he : e ∈ G.edges`,
`G.edgeLovasz e x = max_{u ∈ e} x u - min_{v ∈ e} x v`. -/
theorem edgeLovasz_of_isHomogeneous (hhom : G.IsHomogeneous) {e : Finset V} (he : e ∈ G.edges)
    (x : V → ℝ) :
    G.edgeLovasz e x =
      e.sup' (G.nonempty_of_mem_edges he) x - e.inf' (G.nonempty_of_mem_edges he) x := by
  have hne := G.nonempty_of_mem_edges he
  obtain ⟨u_max, hu_max_mem, hu_max⟩ := Finset.exists_mem_eq_sup' hne x
  obtain ⟨v_min, hv_min_mem, hv_min⟩ := Finset.exists_mem_eq_inf' hne x
  rw [hu_max, hv_min]
  rcases Nat.eq_zero_or_pos (Fintype.card V) with hcard0 | hcard_pos
  · obtain ⟨w₀, _⟩ := hne
    exact absurd (Fintype.card_pos_iff.mpr ⟨w₀⟩) (by omega)
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hcard_pos.ne'
  obtain ⟨σ₀, hσ₀⟩ := exists_equiv_antitone x
  let σ : Fin (m + 1) ≃ V := (finCongr hm.symm).trans σ₀
  have hσ : Antitone (x ∘ σ) := fun i j hij ↦ hσ₀ (by simpa [σ] using hij)
  rw [edgeLovasz_def, lovaszExtension_eq_sum_chainPrefix (G.edgeCut_empty e) σ hσ,
    G.edgeCut_univ, mul_zero, add_zero]
  apply le_antisymm
  · have hval_le : ∀ j : Fin m,
        (x (σ j.castSucc) - x (σ j.succ)) * G.edgeCut e (chainPrefix σ j.castSucc.succ) ≤
        (min (max (x (σ j.castSucc)) (x v_min)) (x u_max) -
          min (max (x (σ j.succ)) (x v_min)) (x u_max)) := by
      intro j
      let S := chainPrefix σ j.castSucc.succ
      have hjle : j.castSucc ≤ j.succ := Fin.castSucc_le_succ j
      have hx_ord : x (σ j.succ) ≤ x (σ j.castSucc) := hσ hjle
      have hd : 0 ≤ x (σ j.castSucc) - x (σ j.succ) := sub_nonneg.mpr hx_ord
      by_cases hcut : (S ∩ e).Nonempty ∧ (e \ S).Nonempty
      · obtain ⟨w₁, hw₁⟩ := hcut.1
        obtain ⟨w₂, hw₂⟩ := hcut.2
        have hw₁S : σ.symm w₁ ≤ j.castSucc := by
          have hmem := mem_chainPrefix_iff.mp (Finset.mem_inter.mp hw₁).1
          rw [Fin.le_def, Fin.val_castSucc]
          have hlt : (σ.symm w₁).val < j.val + 1 := by simpa [Fin.lt_def] using hmem
          omega
        have hw₂S : j.succ ≤ σ.symm w₂ := by
          have hnot := mt mem_chainPrefix_iff.mpr (Finset.mem_sdiff.mp hw₂).2
          rw [Fin.le_def, Fin.val_succ]
          have hge : ¬ (σ.symm w₂).val < j.val + 1 := by simpa [Fin.lt_def] using hnot
          omega
        have hle_max : x (σ j.castSucc) ≤ x u_max := by
          have h1 : x (σ j.castSucc) ≤ x (σ (σ.symm w₁)) := hσ hw₁S
          rw [Equiv.apply_symm_apply] at h1
          have hsup := Finset.le_sup' x (Finset.mem_inter.mp hw₁).2
          rw [hu_max] at hsup
          exact h1.trans hsup
        have hge_min : x v_min ≤ x (σ j.succ) := by
          have h2 : x (σ (σ.symm w₂)) ≤ x (σ j.succ) := hσ hw₂S
          rw [Equiv.apply_symm_apply] at h2
          have hinf := Finset.inf'_le x (Finset.mem_sdiff.mp hw₂).1
          rw [hv_min] at hinf
          exact hinf.trans h2
        have hclamp1 : min (max (x (σ j.castSucc)) (x v_min)) (x u_max) = x (σ j.castSucc) := by
          rw [max_eq_left (hge_min.trans hx_ord), min_eq_left hle_max]
        have hclamp2 : min (max (x (σ j.succ)) (x v_min)) (x u_max) = x (σ j.succ) := by
          rw [max_eq_left hge_min, min_eq_left (hx_ord.trans hle_max)]
        rw [hclamp1, hclamp2]
        exact mul_le_of_le_one_right hd (G.edgeCut_le_one e S)
      · rw [not_and_or, Finset.not_nonempty_iff_eq_empty,
          Finset.not_nonempty_iff_eq_empty] at hcut
        have h0 : G.edgeCut e S = 0 := by
          rcases hcut with h1 | h2
          · exact G.edgeCut_eq_zero_of_disjoint (Finset.disjoint_iff_inter_eq_empty.mpr h1)
          · exact G.edgeCut_eq_zero_of_subset (Finset.sdiff_eq_empty_iff_subset.mp h2)
        rw [h0, mul_zero, sub_nonneg]
        exact min_le_min_right _ (max_le_max_right _ hx_ord)
    calc ∑ j : Fin m,
          (x (σ j.castSucc) - x (σ j.succ)) * G.edgeCut e (chainPrefix σ j.castSucc.succ)
      _ ≤ ∑ j : Fin m,
          (min (max (x (σ j.castSucc)) (x v_min)) (x u_max) -
            min (max (x (σ j.succ)) (x v_min)) (x u_max)) := Finset.sum_le_sum fun j _ ↦ hval_le j
      _ = min (max (x (σ 0)) (x v_min)) (x u_max) -
          min (max (x (σ (Fin.last m))) (x v_min)) (x u_max) :=
        fin_sum_castSucc_sub_succ m fun i ↦ min (max (x (σ i)) (x v_min)) (x u_max)
      _ ≤ x u_max - x v_min := by
        have h1 : min (max (x (σ 0)) (x v_min)) (x u_max) ≤ x u_max := min_le_right _ _
        have hmin_le_max : x v_min ≤ x u_max := by
          have ha := Finset.inf'_le x hu_max_mem
          have hb := Finset.le_sup' x hu_max_mem
          rw [hv_min] at ha; rw [hu_max] at hb
          exact ha.trans hb
        have h2 : x v_min ≤ min (max (x (σ (Fin.last m))) (x v_min)) (x u_max) :=
          le_min (le_max_right _ _) hmin_le_max
        linarith
  · by_cases huv : x u_max = x v_min
    · have hsum0 : 0 ≤ ∑ j : Fin m,
          (x (σ j.castSucc) - x (σ j.succ)) * G.edgeCut e (chainPrefix σ j.castSucc.succ) :=
        Finset.sum_nonneg fun j _ ↦
          mul_nonneg (sub_nonneg.mpr (hσ (Fin.castSucc_le_succ j)))
            (G.edgeCut_nonneg e (chainPrefix σ j.castSucc.succ))
      linarith
    · let y : V → ℝ := fun v ↦
        (if v = u_max then (1 : ℝ) else 0) - (if v = v_min then (1 : ℝ) else 0)
      have hyB : y ∈ basePolyhedron (G.edgeCut e) := by
        refine mem_basePolyhedron_iff.mpr ⟨mem_extendedPolymatroid_iff.mpr fun S ↦ ?_, ?_⟩
        · have hyS : ∑ v ∈ S, y v =
              (if u_max ∈ S then (1 : ℝ) else 0) - (if v_min ∈ S then (1 : ℝ) else 0) := by
            simp [y, Finset.sum_sub_distrib]
          rw [hyS]
          by_cases huS : u_max ∈ S
          · by_cases hvS : v_min ∈ S
            · simp [huS, hvS, G.edgeCut_nonneg e S]
            · have h1 : (S ∩ e).Nonempty := ⟨u_max, Finset.mem_inter.mpr ⟨huS, hu_max_mem⟩⟩
              have h2 : (e \ S).Nonempty := ⟨v_min, Finset.mem_sdiff.mpr ⟨hv_min_mem, hvS⟩⟩
              rw [hhom e he S h1 h2]; simp [huS, hvS]
          · by_cases hvS : v_min ∈ S
            · simp only [huS, hvS, ↓reduceIte]; linarith [G.edgeCut_nonneg e S]
            · simp [huS, hvS, G.edgeCut_nonneg e S]
        · simp [y, Finset.sum_sub_distrib, G.edgeCut_univ]
      have hle := sum_mul_le_lovaszExtension_of_mem_basePolyhedron (G.edgeCut_empty e) x hyB
      have hlhs : ∑ v : V, x v * y v = x u_max - x v_min := by
        have hmul : ∀ v : V, x v * y v =
            (if v = u_max then x u_max else 0) - (if v = v_min then x v_min else 0) := by
          intro v
          by_cases h1 : v = u_max
          · subst h1
            by_cases h2 : v = v_min
            · subst h2; simp [y]
            · simp [y, h2]
          · by_cases h2 : v = v_min
            · subst h2; simp [y, h1]
            · simp [y, h1, h2]
        simp [hmul, Finset.sum_sub_distrib]
      rw [lovaszExtension_eq_sum_chainPrefix (G.edgeCut_empty e) σ hσ, G.edgeCut_univ,
        mul_zero, add_zero] at hle
      linarith

end EdgeLovaszAndChoquet

end SubmodularHypergraph

end
