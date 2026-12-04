/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.TrafficNetwork.ConcaveFlux
public import Mathlib.Data.Matrix.Mul

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Directed Road Networks, CGP Distribution Matrices, and Junction Riemann Solver

This module formalizes finite directed road networks (`RoadNetwork`), strictly positive
column-stochastic distribution matrices (`IsCGPDistributionMatrix`), the Coclite–Garavello–Piccoli
non-degeneracy span condition (`IsCGPNonDegenerateMatrix`), and the flux-maximizing CGP junction
Riemann solver (`cgpJunctionFlux`, `cgpRiemannSolverIn`, `cgpRiemannSolverOut`), including its
existence, uniqueness (Theorem 3.2 of Coclite–Garavello–Piccoli 2005), and idempotency. All
declarations are proved in Lean under standard Lean axioms.

## Main declarations

- `TrafficNetwork.RoadNetwork`, `TrafficNetwork.singleJunctionNetwork`
- `TrafficNetwork.IsCGPDistributionMatrix`,
  `TrafficNetwork.IsCGPNonDegenerateMatrix`,
  `TrafficNetwork.IsCGPDistributionMatrix.le_out_of_nonDegenerate`,
  `TrafficNetwork.isCGPNonDegenerateMatrix_two_iff`
- `TrafficNetwork.totalFlux`, `TrafficNetwork.cgpFeasibleSet`,
  `TrafficNetwork.existsUnique_isMaxOn_totalFlux_cgpFeasibleSet`
- `TrafficNetwork.cgpJunctionFlux`,
  `TrafficNetwork.cgpRiemannSolverIn`,
  `TrafficNetwork.cgpRiemannSolverOut`,
  `TrafficNetwork.cgpJunctionFlux_fixed_of_riemannSolver`
-/

@[expose] public section

noncomputable section

namespace TrafficNetwork

open Filter MeasureTheory Set Topology
open scoped BigOperators NNReal Matrix

/-- A finite directed road network with `nRoads` segments `[a i, b i]` (`a i < b i`) and
`nJunc` junctions equipped with incoming/outgoing incidence equivalences. -/
structure RoadNetwork (nRoads nJunc : ℕ) where
  /-- Left endpoint of each road segment. -/
  a : Fin nRoads → ℝ
  /-- Right endpoint of each road segment. -/
  b : Fin nRoads → ℝ
  /-- Strictly positive road lengths. -/
  a_lt_b : ∀ i, a i < b i
  /-- Optional junction at left endpoint `a i`. -/
  srcJunc : Fin nRoads → Option (Fin nJunc)
  /-- Optional junction at right endpoint `b i`. -/
  dstJunc : Fin nRoads → Option (Fin nJunc)
  /-- Incoming degree at junction `J`. -/
  inDeg : Fin nJunc → ℕ
  /-- Outgoing degree at junction `J`. -/
  outDeg : Fin nJunc → ℕ
  /-- Bijection indexing roads entering `J`. -/
  inRoadEquiv : ∀ J : Fin nJunc, Fin (inDeg J) ≃ {i : Fin nRoads // dstJunc i = some J}
  /-- Bijection indexing roads leaving `J`. -/
  outRoadEquiv : ∀ J : Fin nJunc, Fin (outDeg J) ≃ {i : Fin nRoads // srcJunc i = some J}

namespace RoadNetwork

variable {nRoads nJunc : ℕ} (G : RoadNetwork nRoads nJunc)

/-- The `k`-th incoming road entering junction `J`. -/
def inRoad (J : Fin nJunc) (k : Fin (G.inDeg J)) : Fin nRoads := (G.inRoadEquiv J k).1

/-- The `l`-th outgoing road leaving junction `J`. -/
def outRoad (J : Fin nJunc) (l : Fin (G.outDeg J)) : Fin nRoads := (G.outRoadEquiv J l).1

/-- Evaluation of `inRoad`. -/
@[grind =]
theorem inRoad_apply (J : Fin nJunc) (k : Fin (G.inDeg J)) :
    G.inRoad J k = (G.inRoadEquiv J k).1 := rfl

/-- Evaluation of `outRoad`. -/
@[grind =]
theorem outRoad_apply (J : Fin nJunc) (l : Fin (G.outDeg J)) :
    G.outRoad J l = (G.outRoadEquiv J l).1 := rfl

/-- `dstJunc (G.inRoad J k) = some J`. -/
@[simp]
theorem dstJunc_inRoad (J : Fin nJunc) (k : Fin (G.inDeg J)) :
    G.dstJunc (G.inRoad J k) = some J := (G.inRoadEquiv J k).2

/-- `srcJunc (G.outRoad J l) = some J`. -/
@[simp]
theorem srcJunc_outRoad (J : Fin nJunc) (l : Fin (G.outDeg J)) :
    G.srcJunc (G.outRoad J l) = some J := (G.outRoadEquiv J l).2

/-- Incoming road indexing is injective. -/
theorem inRoad_injective (J : Fin nJunc) : Function.Injective (G.inRoad J) :=
  Subtype.val_injective.comp (G.inRoadEquiv J).injective

/-- Outgoing road indexing is injective. -/
theorem outRoad_injective (J : Fin nJunc) : Function.Injective (G.outRoad J) :=
  Subtype.val_injective.comp (G.outRoadEquiv J).injective

end RoadNetwork

/-- Canonical single-junction network with `n` incoming roads on `[-1, 0]` and `m` outgoing roads
on `[0, 1]`. -/
def singleJunctionNetwork (n m : ℕ) : RoadNetwork (n + m) 1 where
  a i := if i.1 < n then -1 else 0
  b i := if i.1 < n then 0 else 1
  a_lt_b i := by split_ifs <;> norm_num
  srcJunc i := if i.1 < n then none else some 0
  dstJunc i := if i.1 < n then some 0 else none
  inDeg _ := n
  outDeg _ := m
  inRoadEquiv J :=
    { toFun k := ⟨Fin.castAdd m k, by
        have hJ : J = 0 := Subsingleton.elim J 0; subst hJ; simp [k.isLt]⟩
      invFun i := ⟨i.1.1, by
        by_contra h
        have h' := i.2
        simp only [h, ↓reduceIte] at h'
        exact absurd h' (by simp)⟩
      left_inv k := by ext; rfl
      right_inv i := by ext; rfl }
  outRoadEquiv J :=
    { toFun l := ⟨Fin.natAdd n l, by
        have hJ : J = 0 := Subsingleton.elim J 0; subst hJ; simp⟩
      invFun i := ⟨i.1.1 - n, by
        have hge : n ≤ i.1.1 := by
          by_contra hlt
          have h' := i.2
          simp only [not_le.mp hlt, ↓reduceIte] at h'
          exact absurd h' (by simp)
        omega⟩
      left_inv l := by ext; simp
      right_inv i := by
        ext
        have hge : n ≤ i.1.1 := by
          by_contra hlt
          have h' := i.2
          simp only [not_le.mp hlt, ↓reduceIte] at h'
          exact absurd h' (by simp)
        simp [Nat.add_sub_of_le hge] }

/-- Strictly positive column-stochastic traffic distribution matrix. -/
def IsCGPDistributionMatrix {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  (∀ j i, 0 < A j i) ∧ ∀ i, ∑ j : Fin m, A j i = 1

/-- Definitional characterization of `IsCGPDistributionMatrix`. -/
@[grind =]
theorem isCGPDistributionMatrix_iff {n m : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} :
    IsCGPDistributionMatrix A ↔ (∀ j i, 0 < A j i) ∧ ∀ i, ∑ j : Fin m, A j i = 1 :=
  Iff.rfl

namespace IsCGPDistributionMatrix

variable {n m : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}

/-- Every entry is strictly positive. -/
theorem pos (hA : IsCGPDistributionMatrix A) (j : Fin m) (i : Fin n) : 0 < A j i := hA.1 j i

/-- Every column sums to `1`. -/
theorem col_sum (hA : IsCGPDistributionMatrix A) (i : Fin n) : ∑ j : Fin m, A j i = 1 := hA.2 i

/-- Every entry is at most `1`. -/
theorem le_one (hA : IsCGPDistributionMatrix A) (j : Fin m) (i : Fin n) : A j i ≤ 1 := by
  calc A j i
      ≤ ∑ j' : Fin m, A j' i :=
        Finset.single_le_sum (fun j' _ ↦ (hA.pos j' i).le) (Finset.mem_univ j)
    _ = 1 := hA.col_sum i

/-- When `2 ≤ m`, every entry lies strictly in `(0, 1)`. -/
theorem lt_one_of_two_le (hA : IsCGPDistributionMatrix A) (hm : 2 ≤ m) (j : Fin m) (i : Fin n) :
    A j i < 1 := by
  have hother : ∃ j' : Fin m, j' ≠ j := by
    by_cases h0 : j.1 = 0
    · refine ⟨⟨1, by omega⟩, fun heq ↦ ?_⟩
      have hv : (1 : ℕ) = j.1 := congrArg Fin.val heq
      omega
    · refine ⟨⟨0, by omega⟩, fun heq ↦ ?_⟩
      have hv : (0 : ℕ) = j.1 := congrArg Fin.val heq
      omega
  obtain ⟨j', hj'⟩ := hother
  have hsplit : ∑ k : Fin m, A k i = A j i + ∑ k ∈ Finset.univ.erase j, A k i :=
    (Finset.add_sum_erase Finset.univ (fun k ↦ A k i) (Finset.mem_univ j)).symm
  have hpos_rest : 0 < ∑ k ∈ Finset.univ.erase j, A k i :=
    lt_of_lt_of_le (hA.pos j' i) (Finset.single_le_sum (fun k _ ↦ (hA.pos k i).le)
      (Finset.mem_erase.mpr ⟨hj', Finset.mem_univ _⟩))
  linarith [hA.col_sum i]

/-- Kirchhoff flux conservation: `∑ j, (A *ᵥ γ) j = ∑ i, γ i`. -/
theorem mulVec_sum_eq (hA : IsCGPDistributionMatrix A) (γ : Fin n → ℝ) :
    ∑ j : Fin m, (A.mulVec γ) j = ∑ i : Fin n, γ i := by
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_mul, hA.col_sum i, one_mul]

/-- Matrix-vector multiplication preserves nonnegativity. -/
theorem mulVec_nonneg (hA : IsCGPDistributionMatrix A) {γ : Fin n → ℝ} (hγ : ∀ i, 0 ≤ γ i)
    (j : Fin m) : 0 ≤ (A.mulVec γ) j := by
  change 0 ≤ ∑ i : Fin n, A j i * γ i
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hA.pos j i).le (hγ i)

end IsCGPDistributionMatrix

/-- The Coclite–Garavello–Piccoli non-degeneracy span condition (P). -/
def IsCGPNonDegenerateMatrix {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∀ v : Fin (n - 1) → (Fin n → ℝ),
    (∀ r, (∃ j : Fin m, v r = A j) ∨ (∃ i : Fin n, v r = Pi.single i (1 : ℝ))) →
    (fun _ : Fin n ↦ (1 : ℝ)) ∉ Submodule.span ℝ (Set.range v)

/-- Definitional characterization of `IsCGPNonDegenerateMatrix`. -/
@[grind =]
theorem isCGPNonDegenerateMatrix_iff {n m : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} :
    IsCGPNonDegenerateMatrix A ↔
      ∀ v : Fin (n - 1) → (Fin n → ℝ),
        (∀ r, (∃ j : Fin m, v r = A j) ∨ (∃ i : Fin n, v r = Pi.single i (1 : ℝ))) →
        (fun _ : Fin n ↦ (1 : ℝ)) ∉ Submodule.span ℝ (Set.range v) :=
  Iff.rfl

/-- Every matrix with `n = 1` automatically satisfies `IsCGPNonDegenerateMatrix`. -/
theorem isCGPNonDegenerateMatrix_one {m : ℕ} (A : Matrix (Fin m) (Fin 1) ℝ) :
    IsCGPNonDegenerateMatrix A := by
  intro v _ hmem
  have hempty : IsEmpty (Fin (1 - 1)) := ⟨fun r ↦ Nat.not_lt_zero r.1 r.2⟩
  rw [Set.range_eq_empty v, Submodule.span_empty, Submodule.mem_bot] at hmem
  have h0 := congrFun hmem 0
  norm_num at h0

/-- Under `1 ≤ n`, `IsCGPDistributionMatrix A` and `IsCGPNonDegenerateMatrix A` force `n ≤ m`. -/
theorem IsCGPDistributionMatrix.le_out_of_nonDegenerate {n m : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hn : 1 ≤ n) (hA : IsCGPDistributionMatrix A) (hP : IsCGPNonDegenerateMatrix A) :
    n ≤ m := by
  by_contra hlt
  have hmn : m ≤ n - 1 := by omega
  have hm_pos : 0 < m := by
    by_contra hm0
    have hm_eq : m = 0 := by omega
    subst hm_eq
    have h0 := hA.col_sum ⟨0, hn⟩
    rw [Fin.sum_univ_zero] at h0
    norm_num at h0
  let v : Fin (n - 1) → (Fin n → ℝ) := fun r ↦
    if h : r.1 < m then A ⟨r.1, h⟩ else A ⟨0, hm_pos⟩
  refine hP v (fun r ↦ Or.inl (by dsimp only [v]; split_ifs with h <;> exact ⟨_, rfl⟩)) ?_
  have hsum : (fun _ : Fin n ↦ (1 : ℝ)) = ∑ j : Fin m, (fun i ↦ A j i) := by
    ext i
    rw [Finset.sum_apply]
    exact (hA.col_sum i).symm
  rw [hsum]
  refine Submodule.sum_mem _ fun j _ ↦ Submodule.subset_span ?_
  refine ⟨⟨j.1, lt_of_lt_of_le j.isLt hmn⟩, ?_⟩
  dsimp only [v]
  split_ifs with h
  · rfl
  · exact absurd j.isLt h

/-- Exact characterization of `IsCGPNonDegenerateMatrix` for `2 × 2` CGP distribution matrices. -/
theorem isCGPNonDegenerateMatrix_two_iff {α β : ℝ}
    (hA : IsCGPDistributionMatrix (Matrix.of ![![α, β], ![1 - α, 1 - β]])) :
    IsCGPNonDegenerateMatrix (Matrix.of ![![α, β], ![1 - α, 1 - β]]) ↔ α ≠ β := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![α, β], ![1 - α, 1 - β]]
  change IsCGPNonDegenerateMatrix A ↔ α ≠ β
  constructor
  · intro hP hab
    refine hP (fun _ ↦ A 0) (fun _ ↦ Or.inl ⟨0, rfl⟩) ?_
    have hα_pos : 0 < α := hA.pos 0 0
    have hmem : α⁻¹ • A 0 ∈ Submodule.span ℝ (Set.range fun _ : Fin (2 - 1) ↦ A 0) :=
      Submodule.smul_mem _ α⁻¹ (Submodule.subset_span ⟨0, rfl⟩)
    have heq : α⁻¹ • A 0 = (fun _ : Fin 2 ↦ (1 : ℝ)) := by
      ext i; fin_cases i
      · simp [A, inv_mul_cancel₀ hα_pos.ne']
      · simp [A, ← hab, inv_mul_cancel₀ hα_pos.ne']
    rwa [heq] at hmem
  · intro hne v hv hmem
    have hrange : Set.range v = {v 0} := by
      ext x; simp only [Set.mem_range, Set.mem_singleton_iff]
      exact ⟨fun ⟨r, hr⟩ ↦ by rw [Fin.fin_one_eq_zero r] at hr; exact hr.symm,
        fun h ↦ ⟨0, h.symm⟩⟩
    rw [hrange, Submodule.mem_span_singleton] at hmem
    obtain ⟨c, hc⟩ := hmem
    rcases hv 0 with ⟨j, hj⟩ | ⟨i, hi⟩
    · rw [hj] at hc
      have h0 := congrFun hc 0
      have h1 := congrFun hc 1
      fin_cases j
      · simp only [Pi.smul_apply, smul_eq_mul, A, Matrix.of_apply] at h0 h1
        have hc0 : c ≠ 0 := fun hc0 ↦ by rw [hc0, zero_mul] at h0; norm_num at h0
        exact hne (mul_left_cancel₀ hc0 (h0.trans h1.symm))
      · simp only [Pi.smul_apply, smul_eq_mul, A, Matrix.of_apply] at h0 h1
        have hc0 : c ≠ 0 := fun hc0 ↦ by rw [hc0, zero_mul] at h0; norm_num at h0
        have heq1 : 1 - α = 1 - β := mul_left_cancel₀ hc0 (h0.trans h1.symm)
        exact hne (by linarith)
    · rw [hi] at hc
      have h0 := congrFun hc 0
      have h1 := congrFun hc 1
      fin_cases i <;> simp at h0 h1

/-- Total incoming flux `∑ i, γ i`. -/
def totalFlux {n : ℕ} (γ : Fin n → ℝ) : ℝ := ∑ i : Fin n, γ i

/-- Evaluation formula for `totalFlux`. -/
@[simp, grind =]
theorem totalFlux_apply {n : ℕ} (γ : Fin n → ℝ) : totalFlux γ = ∑ i : Fin n, γ i := rfl

/-- The CGP feasible incoming-flux polytope `{γ : 0 ≤ γ ≤ cIn, A *ᵥ γ ≤ cOut}`. -/
def cgpFeasibleSet {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (cIn : Fin n → ℝ) (cOut : Fin m → ℝ) : Set (Fin n → ℝ) :=
  {γ | (∀ i, 0 ≤ γ i ∧ γ i ≤ cIn i) ∧ ∀ j, (A.mulVec γ) j ≤ cOut j}

/-- Membership characterization of `cgpFeasibleSet`. -/
@[simp, grind =]
theorem mem_cgpFeasibleSet {n m : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {cIn : Fin n → ℝ} {cOut : Fin m → ℝ} {γ : Fin n → ℝ} :
    γ ∈ cgpFeasibleSet A cIn cOut ↔
      (∀ i, 0 ≤ γ i ∧ γ i ≤ cIn i) ∧ ∀ j, (A.mulVec γ) j ≤ cOut j :=
  Iff.rfl

/-- `0 ∈ cgpFeasibleSet A cIn cOut` for nonnegative capacities. -/
theorem zero_mem_cgpFeasibleSet {n m : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {cIn : Fin n → ℝ} {cOut : Fin m → ℝ} (hIn : ∀ i, 0 ≤ cIn i) (hOut : ∀ j, 0 ≤ cOut j) :
    (0 : Fin n → ℝ) ∈ cgpFeasibleSet A cIn cOut :=
  ⟨fun i ↦ ⟨le_rfl, hIn i⟩, fun j ↦ by simpa using hOut j⟩

/-- `cgpFeasibleSet A cIn cOut` is compact. -/
theorem isCompact_cgpFeasibleSet {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (cIn : Fin n → ℝ) (cOut : Fin m → ℝ) : IsCompact (cgpFeasibleSet A cIn cOut) := by
  have hbox : IsCompact (Set.pi Set.univ fun i : Fin n ↦ Icc (0 : ℝ) (cIn i)) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hclosed : IsClosed (cgpFeasibleSet A cIn cOut) := by
    have h1 : IsClosed {γ : Fin n → ℝ | ∀ i, 0 ≤ γ i ∧ γ i ≤ cIn i} := by
      have : {γ : Fin n → ℝ | ∀ i, 0 ≤ γ i ∧ γ i ≤ cIn i} =
          ⋂ i : Fin n, {γ | 0 ≤ γ i} ∩ {γ | γ i ≤ cIn i} := by ext; simp
      rw [this]
      exact isClosed_iInter fun i ↦ (isClosed_le continuous_const (continuous_apply i)).inter
        (isClosed_le (continuous_apply i) continuous_const)
    have h2 : IsClosed {γ : Fin n → ℝ | ∀ j, (A.mulVec γ) j ≤ cOut j} := by
      have : {γ : Fin n → ℝ | ∀ j, (A.mulVec γ) j ≤ cOut j} =
          ⋂ j : Fin m, {γ | (A.mulVec γ) j ≤ cOut j} := by ext; simp
      rw [this]
      refine isClosed_iInter fun j ↦ isClosed_le ?_ continuous_const
      simp only [Matrix.mulVec, dotProduct]; fun_prop
    exact h1.inter h2
  exact hbox.of_isClosed_subset hclosed fun _ hγ i _ ↦ hγ.1 i

/-- Existence of a maximizer of `totalFlux` on `cgpFeasibleSet A cIn cOut`. -/
theorem exists_isMaxOn_totalFlux_cgpFeasibleSet {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {cIn : Fin n → ℝ} {cOut : Fin m → ℝ} (hIn : ∀ i, 0 ≤ cIn i) (hOut : ∀ j, 0 ≤ cOut j) :
    ∃ γ ∈ cgpFeasibleSet A cIn cOut, IsMaxOn totalFlux (cgpFeasibleSet A cIn cOut) γ := by
  have hcont : Continuous (fun γ : Fin n → ℝ ↦ ∑ i : Fin n, γ i) := by fun_prop
  exact (isCompact_cgpFeasibleSet A cIn cOut).exists_isMaxOn
    ⟨0, zero_mem_cgpFeasibleSet hIn hOut⟩ hcont.continuousOn

/-- Helper: in `ℝ^n`, any proper subspace containing `(1, ..., 1)` and spanned by `G` has a
spanning family of size `n - 1` drawn from `G`. -/
private lemma exists_span_fin_sub_one_of_lt_finrank {n : ℕ} {G : Set (Fin n → ℝ)}
    (hdim : Module.finrank ℝ (Submodule.span ℝ G) < n)
    (hmem : (fun _ : Fin n ↦ (1 : ℝ)) ∈ Submodule.span ℝ G) (hn : 1 ≤ n) :
    ∃ v : Fin (n - 1) → (Fin n → ℝ),
      (∀ r, v r ∈ G) ∧ (fun _ : Fin n ↦ (1 : ℝ)) ∈ Submodule.span ℝ (Set.range v) := by
  obtain ⟨b, hbG, hspan, hli⟩ := exists_linearIndependent ℝ G
  have hb_fin : Finite b := hli.finite
  let hb_fintype : Fintype b := Fintype.ofFinite b
  have hli_S : LinearIndependent ℝ
      (fun x : b ↦ (⟨x.1, Submodule.subset_span (hbG x.2)⟩ : Submodule.span ℝ G)) :=
    LinearIndependent.of_comp (Submodule.subtype (Submodule.span ℝ G)) hli
  have hcard : Fintype.card b ≤ n - 1 := by
    have := hli_S.fintype_card_le_finrank
    omega
  have hb_ne : Nonempty b := by
    by_contra hempty
    rw [not_nonempty_iff] at hempty
    have hb_eq : b = ∅ := Set.eq_empty_of_isEmpty b
    rw [hb_eq, Submodule.span_empty] at hspan
    rw [← hspan, Submodule.mem_bot] at hmem
    have h0 := congrFun hmem ⟨0, hn⟩
    norm_num at h0
  let x₀ : b := Classical.arbitrary b
  let e : Fin (Fintype.card b) ≃ b := (Fintype.equivFin b).symm
  let v : Fin (n - 1) → (Fin n → ℝ) := fun r ↦
    if h : r.1 < Fintype.card b then (e ⟨r.1, h⟩).1 else x₀.1
  refine ⟨v, fun r ↦ ?_, ?_⟩
  · dsimp only [v]
    split_ifs with h
    · exact hbG (e ⟨r.1, h⟩).2
    · exact hbG x₀.2
  · rw [← hspan] at hmem
    refine Submodule.span_mono ?_ hmem
    intro y hy
    let idx := (Fintype.equivFin b) ⟨y, hy⟩
    refine ⟨⟨idx.1, lt_of_lt_of_le idx.isLt hcard⟩, ?_⟩
    simp only [v, idx.isLt, ↓reduceDIte, e]
    exact congrArg Subtype.val ((Fintype.equivFin b).symm_apply_apply ⟨y, hy⟩)

/-- **Coclite–Garavello–Piccoli Theorem 3.2 (proved in Lean under standard Lean axioms)**: under
`1 ≤ n` and `IsCGPNonDegenerateMatrix A`, maximizing `totalFlux` over `cgpFeasibleSet A cIn cOut`
admits a unique maximizer for all nonnegative capacities `cIn, cOut`. -/
theorem existsUnique_isMaxOn_totalFlux_cgpFeasibleSet {n m : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hn : 1 ≤ n) (hP : IsCGPNonDegenerateMatrix A)
    {cIn : Fin n → ℝ} {cOut : Fin m → ℝ} (hIn : ∀ i, 0 ≤ cIn i) (hOut : ∀ j, 0 ≤ cOut j) :
    ∃! γ, γ ∈ cgpFeasibleSet A cIn cOut ∧ IsMaxOn totalFlux (cgpFeasibleSet A cIn cOut) γ := by
  obtain ⟨γ₀, hγ₀_mem, hγ₀_max⟩ := exists_isMaxOn_totalFlux_cgpFeasibleSet A hIn hOut
  refine ⟨γ₀, ⟨hγ₀_mem, hγ₀_max⟩, ?_⟩
  rintro γ₁ ⟨hγ₁_mem, hγ₁_max⟩
  by_contra hne
  let γm : Fin n → ℝ := fun i ↦ (γ₀ i + γ₁ i) / 2
  let w : Fin n → ℝ := fun i ↦ γ₁ i - γ₀ i
  have hw_ne : w ≠ 0 := fun h0 ↦ hne (funext fun i ↦ sub_eq_zero.mp (congrFun h0 i))
  have hγm_mem : γm ∈ cgpFeasibleSet A cIn cOut := by
    refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · have h0 := hγ₀_mem.1 i; have h1 := hγ₁_mem.1 i
      dsimp only [γm]
      exact ⟨by linarith [h0.1, h1.1], by linarith [h0.2, h1.2]⟩
    · have hmul : (A.mulVec γm) j = ((A.mulVec γ₀) j + (A.mulVec γ₁) j) / 2 := by
        simp only [Matrix.mulVec, dotProduct, γm, ← Finset.sum_add_distrib, Finset.sum_div]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hmul]; linarith [hγ₀_mem.2 j, hγ₁_mem.2 j]
  have htot_eq : totalFlux γ₀ = totalFlux γ₁ := le_antisymm (hγ₁_max hγ₀_mem) (hγ₀_max hγ₁_mem)
  have hγm_max : IsMaxOn totalFlux (cgpFeasibleSet A cIn cOut) γm := by
    intro γ hγ
    have h1 : totalFlux γm = (totalFlux γ₀ + totalFlux γ₁) / 2 := by
      simp only [totalFlux_apply, γm, ← Finset.sum_add_distrib, Finset.sum_div]
    rw [h1, ← htot_eq, add_self_div_two]; exact hγ₀_max hγ
  let Iact : Set (Fin n) := {i | γm i = 0 ∨ γm i = cIn i}
  let Jact : Set (Fin m) := {j | (A.mulVec γm) j = cOut j}
  let G : Set (Fin n → ℝ) := (fun i ↦ Pi.single i (1 : ℝ)) '' Iact ∪ (fun j ↦ A j) '' Jact
  let S : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ G
  let toE : (Fin n → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm.toLinearEquiv
  let SE : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := S.map (toE : (Fin n → ℝ) →ₗ[ℝ] _)
  have hw_orth : toE w ∈ SEᗮ := by
    rw [Submodule.mem_orthogonal]
    rintro _ ⟨u, hu, rfl⟩
    have hdot : dotProduct u w = 0 := by
      refine Submodule.span_induction ?_ (by simp) (fun x y _ _ hx hy ↦ by simp [hx, hy])
        (fun a x _ hx ↦ by simp [hx]) hu
      rintro g (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩)
      · have hpi : dotProduct (Pi.single i (1 : ℝ)) w = w i := by simp
        rw [hpi]
        dsimp only [w]
        rcases hi with h0 | hc
        · have hγ0 : γ₀ i = 0 := by
            dsimp only [γm] at h0; linarith [(hγ₀_mem.1 i).1, (hγ₁_mem.1 i).1]
          have hγ1 : γ₁ i = 0 := by
            dsimp only [γm] at h0; linarith [(hγ₀_mem.1 i).1, (hγ₁_mem.1 i).1]
          simp [hγ0, hγ1]
        · have hγ0 : γ₀ i = cIn i := by
            dsimp only [γm] at hc; linarith [(hγ₀_mem.1 i).2, (hγ₁_mem.1 i).2]
          have hγ1 : γ₁ i = cIn i := by
            dsimp only [γm] at hc; linarith [(hγ₀_mem.1 i).2, (hγ₁_mem.1 i).2]
          simp [hγ0, hγ1]
      · have hm : (A.mulVec γm) j = ((A.mulVec γ₀) j + (A.mulVec γ₁) j) / 2 := by
          simp only [Matrix.mulVec, dotProduct, γm, ← Finset.sum_add_distrib, Finset.sum_div]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        have hj' : (A.mulVec γm) j = cOut j := hj
        have h0 : (A.mulVec γ₀) j = cOut j := by linarith [hγ₀_mem.2 j, hγ₁_mem.2 j, hm, hj']
        have h1 : (A.mulVec γ₁) j = cOut j := by linarith [hγ₀_mem.2 j, hγ₁_mem.2 j, hm, hj']
        have hsub : dotProduct (A j) w = (A.mulVec γ₁) j - (A.mulVec γ₀) j := by
          simp only [Matrix.mulVec, dotProduct, w, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        linarith
    simpa [toE, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using hdot
  have hSE_ne_top : SE ≠ ⊤ := fun htop ↦ hw_ne <| toE.injective <| by
    have : toE w ∈ (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin n)))ᗮ := htop ▸ hw_orth
    simpa using this
  have hS_lt : Module.finrank ℝ S < n := by
    have hlt := Submodule.finrank_lt hSE_ne_top
    have hrankE : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by simp
    have hrankS : Module.finrank ℝ SE = Module.finrank ℝ S :=
      LinearEquiv.finrank_eq (toE.submoduleMap S).symm
    omega
  have hone_mem : (fun _ : Fin n ↦ (1 : ℝ)) ∈ S := by
    have honeE : toE (fun _ : Fin n ↦ (1 : ℝ)) ∈ SEᗮᗮ := by
      rw [Submodule.mem_orthogonal]
      intro dE hdE
      let d : Fin n → ℝ := toE.symm dE
      have hd_I : ∀ i ∈ Iact, d i = 0 := fun i hi ↦ by
        have h0 := (Submodule.mem_orthogonal SE dE).mp hdE _
          (Submodule.mem_map_of_mem (Submodule.subset_span (Or.inl ⟨i, hi, rfl⟩)))
        simpa [d, toE, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using h0
      have hd_J : ∀ j ∈ Jact, (A.mulVec d) j = 0 := fun j hj ↦ by
        have h0 := (Submodule.mem_orthogonal SE dE).mp hdE _
          (Submodule.mem_map_of_mem (Submodule.subset_span (Or.inr ⟨j, hj, rfl⟩)))
        have h0' : (A j) ⬝ᵥ d = 0 := by
          have h1 : dE.ofLp ⬝ᵥ A j = 0 := by
            simpa [toE, EuclideanSpace.inner_eq_star_dotProduct] using h0
          change (A j) ⬝ᵥ (EuclideanSpace.equiv (Fin n) ℝ) dE = 0
          rw [dotProduct_comm]
          exact h1
        simpa [Matrix.mulVec] using h0'
      let M : ℝ := 1 + (∑ i : Fin n, |d i|) + ∑ j : Fin m, |(A.mulVec d) j|
      have hM_pos : 0 < M := by
        have h1 : 0 ≤ ∑ i : Fin n, |d i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        have h2 : 0 ≤ ∑ j : Fin m, |(A.mulVec d) j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        linarith
      let gapI : Fin n → ℝ := fun i ↦ if i ∈ Iact then 1 else min (γm i) (cIn i - γm i)
      let gapJ : Fin m → ℝ := fun j ↦ if j ∈ Jact then 1 else cOut j - (A.mulVec γm) j
      have hgapI_pos : ∀ i, 0 < gapI i := fun i ↦ by
        dsimp only [gapI]; split_ifs with hi
        · exact zero_lt_one
        · exact lt_min (lt_of_le_of_ne (hγm_mem.1 i).1 fun h ↦ hi (Or.inl h.symm))
            (sub_pos.mpr (lt_of_le_of_ne (hγm_mem.1 i).2 fun h ↦ hi (Or.inr h)))
      have hgapJ_pos : ∀ j, 0 < gapJ j := fun j ↦ by
        dsimp only [gapJ]; split_ifs with hj
        · exact zero_lt_one
        · exact sub_pos.mpr (lt_of_le_of_ne (hγm_mem.2 j) hj)
      let δI : ℝ := Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ gapI
      let δ : ℝ := if hm : 0 < m then
          min δI (Finset.univ.inf' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ gapJ) else δI
      have hδI_pos : 0 < δI := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hgapI_pos i
      have hδ_pos : 0 < δ := by
        dsimp only [δ]; split_ifs with hm
        · exact lt_min hδI_pos ((Finset.lt_inf'_iff _).mpr fun j _ ↦ hgapJ_pos j)
        · exact hδI_pos
      let ε : ℝ := δ / M
      have hε_pos : 0 < ε := div_pos hδ_pos hM_pos
      have hbound_I : ∀ i ∉ Iact, ε * |d i| ≤ min (γm i) (cIn i - γm i) := fun i hi ↦ by
        have hle_d : |d i| ≤ M := by
          have h1 : |d i| ≤ ∑ k : Fin n, |d k| :=
            Finset.single_le_sum (fun k _ ↦ abs_nonneg (d k)) (Finset.mem_univ i)
          have h2 : 0 ≤ ∑ j : Fin m, |(A.mulVec d) j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
          linarith
        have hδ_le : δ ≤ min (γm i) (cIn i - γm i) := by
          have h1 : δ ≤ δI := by dsimp only [δ]; split_ifs <;> [exact min_le_left _ _; exact le_rfl]
          simpa [gapI, hi] using h1.trans (Finset.inf'_le _ (Finset.mem_univ i))
        calc ε * |d i| ≤ (δ / M) * M := mul_le_mul_of_nonneg_left hle_d hε_pos.le
          _ = δ := div_mul_cancel₀ _ hM_pos.ne'
          _ ≤ min (γm i) (cIn i - γm i) := hδ_le
      have hbound_J : ∀ j ∉ Jact, ε * |(A.mulVec d) j| ≤ cOut j - (A.mulVec γm) j := fun j hj ↦ by
        have hle_Ad : |(A.mulVec d) j| ≤ M := by
          have h1 : 0 ≤ ∑ i : Fin n, |d i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
          have h2 : |(A.mulVec d) j| ≤ ∑ k : Fin m, |(A.mulVec d) k| :=
            Finset.single_le_sum (fun k _ ↦ abs_nonneg ((A.mulVec d) k)) (Finset.mem_univ j)
          linarith
        have hδ_le : δ ≤ cOut j - (A.mulVec γm) j := by
          have hm : 0 < m := Fin.pos j
          have h1 : δ ≤ Finset.univ.inf' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ gapJ := by
            dsimp only [δ]; split_ifs; exact min_le_right _ _
          simpa [gapJ, hj] using h1.trans (Finset.inf'_le _ (Finset.mem_univ j))
        calc ε * |(A.mulVec d) j| ≤ (δ / M) * M := mul_le_mul_of_nonneg_left hle_Ad hε_pos.le
          _ = δ := div_mul_cancel₀ _ hM_pos.ne'
          _ ≤ cOut j - (A.mulVec γm) j := hδ_le
      have hplus : γm + ε • d ∈ cgpFeasibleSet A cIn cOut := by
        refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
        · by_cases hi : i ∈ Iact
          · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hd_I i hi, mul_zero, add_zero]
            exact hγm_mem.1 i
          · have habs : |ε * d i| ≤ min (γm i) (cIn i - γm i) := by
              rw [abs_mul, abs_of_pos hε_pos]; exact hbound_I i hi
            obtain ⟨hlo, hhi⟩ := abs_le.mp habs
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            exact ⟨by linarith [hlo, min_le_left (γm i) (cIn i - γm i)],
              by linarith [hhi, min_le_right (γm i) (cIn i - γm i)]⟩
        · have hmul : (A.mulVec (γm + ε • d)) j = (A.mulVec γm) j + ε * (A.mulVec d) j := by
            rw [Matrix.mulVec_add, Matrix.mulVec_smul]; rfl
          rw [hmul]
          by_cases hj : j ∈ Jact
          · rw [hd_J j hj, mul_zero, add_zero]; exact hγm_mem.2 j
          · have habs : |ε * (A.mulVec d) j| ≤ cOut j - (A.mulVec γm) j := by
              rw [abs_mul, abs_of_pos hε_pos]; exact hbound_J j hj
            linarith [(abs_le.mp habs).2]
      have hminus : γm - ε • d ∈ cgpFeasibleSet A cIn cOut := by
        refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
        · by_cases hi : i ∈ Iact
          · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hd_I i hi, mul_zero, sub_zero]
            exact hγm_mem.1 i
          · have habs : |ε * d i| ≤ min (γm i) (cIn i - γm i) := by
              rw [abs_mul, abs_of_pos hε_pos]; exact hbound_I i hi
            obtain ⟨hlo, hhi⟩ := abs_le.mp habs
            simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
            exact ⟨by linarith [hhi, min_le_left (γm i) (cIn i - γm i)],
              by linarith [hlo, min_le_right (γm i) (cIn i - γm i)]⟩
        · have hmul : (A.mulVec (γm - ε • d)) j = (A.mulVec γm) j - ε * (A.mulVec d) j := by
            rw [Matrix.mulVec_sub, Matrix.mulVec_smul]; rfl
          rw [hmul]
          by_cases hj : j ∈ Jact
          · rw [hd_J j hj, mul_zero, sub_zero]; exact hγm_mem.2 j
          · have habs : |ε * (A.mulVec d) j| ≤ cOut j - (A.mulVec γm) j := by
              rw [abs_mul, abs_of_pos hε_pos]; exact hbound_J j hj
            linarith [(abs_le.mp habs).1]
      have h1 : totalFlux (γm + ε • d) ≤ totalFlux γm := hγm_max hplus
      have h2 : totalFlux (γm - ε • d) ≤ totalFlux γm := hγm_max hminus
      have hsum_add : totalFlux (γm + ε • d) = totalFlux γm + ε * totalFlux d := by
        simp only [totalFlux_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Finset.sum_add_distrib, ← Finset.mul_sum]
      have hsum_sub : totalFlux (γm - ε • d) = totalFlux γm - ε * totalFlux d := by
        simp only [totalFlux_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          Finset.sum_sub_distrib, ← Finset.mul_sum]
      have htd0 : totalFlux d = 0 := by nlinarith
      simpa [d, toE, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, totalFlux_apply] using
        htd0
    rw [Submodule.orthogonal_orthogonal] at honeE
    obtain ⟨u, hu, hu_eq⟩ := honeE
    rwa [← toE.injective hu_eq]
  obtain ⟨v, hvG, hone_v⟩ := exists_span_fin_sub_one_of_lt_finrank hS_lt hone_mem hn
  refine hP v (fun r ↦ ?_) hone_v
  rcases hvG r with ⟨i, _, hi⟩ | ⟨j, _, hj⟩
  · exact Or.inr ⟨i, hi.symm⟩
  · exact Or.inl ⟨j, hj.symm⟩

/-- The canonical CGP junction flux maximizer `cgpJunctionFlux A cIn cOut : Fin n → ℝ`. -/
def cgpJunctionFlux {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (cIn : Fin n → ℝ) (cOut : Fin m → ℝ) : Fin n → ℝ :=
  Classical.epsilon fun γ ↦
    γ ∈ cgpFeasibleSet A cIn cOut ∧ IsMaxOn totalFlux (cgpFeasibleSet A cIn cOut) γ

/-- Definitional unfolding of `cgpJunctionFlux`. -/
theorem cgpJunctionFlux_def {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (cIn : Fin n → ℝ) (cOut : Fin m → ℝ) :
    cgpJunctionFlux A cIn cOut =
      Classical.epsilon fun γ ↦
        γ ∈ cgpFeasibleSet A cIn cOut ∧ IsMaxOn totalFlux (cgpFeasibleSet A cIn cOut) γ := rfl

/-- `cgpJunctionFlux A cIn cOut` is feasible and maximizes `totalFlux`. -/
theorem cgpJunctionFlux_spec {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {cIn : Fin n → ℝ} {cOut : Fin m → ℝ} (hIn : ∀ i, 0 ≤ cIn i) (hOut : ∀ j, 0 ≤ cOut j) :
    cgpJunctionFlux A cIn cOut ∈ cgpFeasibleSet A cIn cOut ∧
      IsMaxOn totalFlux (cgpFeasibleSet A cIn cOut) (cgpJunctionFlux A cIn cOut) :=
  Classical.epsilon_spec (exists_isMaxOn_totalFlux_cgpFeasibleSet A hIn hOut)

/-- Under `1 ≤ n` and `IsCGPNonDegenerateMatrix A`, any feasible maximizer equals
`cgpJunctionFlux A cIn cOut`. -/
theorem eq_cgpJunctionFlux_of_isMaxOn {n m : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hn : 1 ≤ n) (hP : IsCGPNonDegenerateMatrix A) {cIn : Fin n → ℝ} {cOut : Fin m → ℝ}
    (hIn : ∀ i, 0 ≤ cIn i) (hOut : ∀ j, 0 ≤ cOut j) {γ : Fin n → ℝ}
    (hmem : γ ∈ cgpFeasibleSet A cIn cOut)
    (hmax : IsMaxOn totalFlux (cgpFeasibleSet A cIn cOut) γ) :
    γ = cgpJunctionFlux A cIn cOut := by
  obtain ⟨_, _, huniq⟩ := existsUnique_isMaxOn_totalFlux_cgpFeasibleSet hn hP hIn hOut
  exact (huniq γ ⟨hmem, hmax⟩).trans (huniq _ (cgpJunctionFlux_spec A hIn hOut)).symm

/-- When all incoming capacities vanish, `cgpJunctionFlux A 0 cOut = 0`. -/
theorem cgpJunctionFlux_zero_in {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {cOut : Fin m → ℝ} (hOut : ∀ j, 0 ≤ cOut j) :
    cgpJunctionFlux A 0 cOut = 0 := by
  have hmem := (cgpJunctionFlux_spec A (fun _ ↦ le_rfl) hOut).1
  ext i; exact le_antisymm (hmem.1 i).2 (hmem.1 i).1

/-- For `n = 1`, `cgpJunctionFlux A cIn cOut = cIn` whenever `(A *ᵥ cIn) j ≤ cOut j`. -/
theorem cgpJunctionFlux_one_eq_in {m : ℕ} {A : Matrix (Fin m) (Fin 1) ℝ}
    {cIn : Fin 1 → ℝ} {cOut : Fin m → ℝ}
    (hIn : 0 ≤ cIn 0) (hOut : ∀ j, 0 ≤ cOut j) (hfeas : ∀ j, A j 0 * cIn 0 ≤ cOut j) :
    cgpJunctionFlux A cIn cOut = cIn := by
  refine (eq_cgpJunctionFlux_of_isMaxOn le_rfl (isCGPNonDegenerateMatrix_one A)
    (fun i ↦ by fin_cases i; exact hIn) hOut ?_ ?_).symm
  · refine ⟨fun i ↦ by fin_cases i; exact ⟨hIn, le_rfl⟩, fun j ↦ ?_⟩
    simpa [Matrix.mulVec, dotProduct] using hfeas j
  · intro γ hγ; simp only [totalFlux_apply, Fin.sum_univ_one]; exact (hγ.1 0).2

/-- For a 1-in, 1-out junction with `A = !![1]`, `cgpJunctionFlux` is `min (cIn 0) (cOut 0)`. -/
theorem cgpJunctionFlux_one_one {cIn cOut : Fin 1 → ℝ} (hIn : 0 ≤ cIn 0) (hOut : 0 ≤ cOut 0) :
    cgpJunctionFlux (Matrix.of ![![(1 : ℝ)]]) cIn cOut = fun _ ↦ min (cIn 0) (cOut 0) := by
  refine (eq_cgpJunctionFlux_of_isMaxOn le_rfl (isCGPNonDegenerateMatrix_one _)
    (fun i ↦ by fin_cases i; exact hIn) (fun j ↦ by fin_cases j; exact hOut) ?_ ?_).symm
  · refine ⟨fun i ↦ by fin_cases i; exact ⟨le_min hIn hOut, min_le_left _ _⟩, fun j ↦ ?_⟩
    fin_cases j; simp [Matrix.mulVec, dotProduct]
  · intro γ hγ; simp only [totalFlux_apply, Fin.sum_univ_one]
    exact le_min (hγ.1 0).2 (by simpa [Matrix.mulVec, dotProduct] using hγ.2 0)

/-- Incoming states produced by the CGP junction Riemann solver. -/
def cgpRiemannSolverIn {n m : ℕ} (f : ℝ → ℝ) (ρmax : ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (ρIn : Fin n → ℝ) (ρOut : Fin m → ℝ) : Fin n → ℝ :=
  let γ := cgpJunctionFlux A (fun k ↦ incomingFluxCap f ρmax (ρIn k))
    (fun l ↦ outgoingFluxCap f ρmax (ρOut l))
  fun k ↦ incomingRiemannState f ρmax (ρIn k) (γ k)

/-- Outgoing states produced by the CGP junction Riemann solver. -/
def cgpRiemannSolverOut {n m : ℕ} (f : ℝ → ℝ) (ρmax : ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (ρIn : Fin n → ℝ) (ρOut : Fin m → ℝ) : Fin m → ℝ :=
  let γ := cgpJunctionFlux A (fun k ↦ incomingFluxCap f ρmax (ρIn k))
    (fun l ↦ outgoingFluxCap f ρmax (ρOut l))
  fun l ↦ outgoingRiemannState f ρmax (ρOut l) ((A.mulVec γ) l)

/-- Consistency (idempotency) of the CGP junction Riemann solver. -/
theorem cgpJunctionFlux_fixed_of_riemannSolver {n m : ℕ} {ρmax : ℝ} {f : ℝ → ℝ}
    (hf : IsConcaveTrafficFlux ρmax f) {A : Matrix (Fin m) (Fin n) ℝ}
    (hn : 1 ≤ n) (hA : IsCGPDistributionMatrix A) (hP : IsCGPNonDegenerateMatrix A)
    {ρIn : Fin n → ℝ} {ρOut : Fin m → ℝ}
    (hρIn : ∀ k, ρIn k ∈ Icc 0 ρmax) (hρOut : ∀ l, ρOut l ∈ Icc 0 ρmax) :
    let u := cgpRiemannSolverIn f ρmax A ρIn ρOut
    let v := cgpRiemannSolverOut f ρmax A ρIn ρOut
    (fun k ↦ f (u k)) =
      cgpJunctionFlux A (fun k ↦ incomingFluxCap f ρmax (u k))
        (fun l ↦ outgoingFluxCap f ρmax (v l)) ∧
      (fun l ↦ f (v l)) = A.mulVec (fun k ↦ f (u k)) := by
  intro u v
  let cIn : Fin n → ℝ := fun k ↦ incomingFluxCap f ρmax (ρIn k)
  let cOut : Fin m → ℝ := fun l ↦ outgoingFluxCap f ρmax (ρOut l)
  let γ := cgpJunctionFlux A cIn cOut
  have hcIn : ∀ k, 0 ≤ cIn k := fun k ↦ hf.incomingFluxCap_nonneg (hρIn k)
  have hcOut : ∀ l, 0 ≤ cOut l := fun l ↦ hf.outgoingFluxCap_nonneg (hρOut l)
  obtain ⟨hγ_mem, hγ_max⟩ := cgpJunctionFlux_spec A hcIn hcOut
  have hu_mem : ∀ k, u k ∈ Icc 0 ρmax := fun k ↦
    hf.incomingRiemannState_mem_Icc (hρIn k) (hγ_mem.1 k)
  have hv_mem : ∀ l, v l ∈ Icc 0 ρmax := fun l ↦
    hf.outgoingRiemannState_mem_Icc (hρOut l)
      ⟨hA.mulVec_nonneg (fun k ↦ (hγ_mem.1 k).1) l, hγ_mem.2 l⟩
  have hfu : (fun k ↦ f (u k)) = γ := funext fun k ↦
    hf.apply_incomingRiemannState (hρIn k) (hγ_mem.1 k)
  have hfv : (fun l ↦ f (v l)) = A.mulVec γ := funext fun l ↦
    hf.apply_outgoingRiemannState (hρOut l)
      ⟨hA.mulVec_nonneg (fun k ↦ (hγ_mem.1 k).1) l, hγ_mem.2 l⟩
  refine ⟨?_, by rw [hfv, hfu]⟩
  let cIn' : Fin n → ℝ := fun k ↦ incomingFluxCap f ρmax (u k)
  let cOut' : Fin m → ℝ := fun l ↦ outgoingFluxCap f ρmax (v l)
  have hcIn' : ∀ k, 0 ≤ cIn' k := fun k ↦ hf.incomingFluxCap_nonneg (hu_mem k)
  have hcOut' : ∀ l, 0 ≤ cOut' l := fun l ↦ hf.outgoingFluxCap_nonneg (hv_mem l)
  have hγ_mem' : γ ∈ cgpFeasibleSet A cIn' cOut' :=
    ⟨fun k ↦ ⟨(hγ_mem.1 k).1, (congrFun hfu k) ▸ hf.apply_le_incomingFluxCap (hu_mem k)⟩,
      fun l ↦ (congrFun hfv l) ▸ hf.apply_le_outgoingFluxCap (hv_mem l)⟩
  have hcIn_active : ∀ k, γ k = cIn k → cIn' k = cIn k := fun k hact ↦ by
    change incomingFluxCap f ρmax (incomingRiemannState f ρmax (ρIn k) (γ k)) = cIn k
    by_cases hle : ρIn k ≤ fluxMaximizer f ρmax
    · have hγeq : γ k = f (ρIn k) := by
        simpa [cIn, incomingFluxCap_apply, hle] using hact
      rw [incomingRiemannState_apply, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hle, hγeq⟩ h,
        incomingFluxCap_apply, ite_eq_left_iff.mpr fun h ↦ absurd hle h]
      exact hγeq.symm.trans hact
    · have hu_ge : fluxMaximizer f ρmax ≤ congestedInv f ρmax (γ k) :=
        (hf.congestedInv_mem_Icc ⟨(hγ_mem.1 k).1,
          (hγ_mem.1 k).2.trans (hf.incomingFluxCap_le_max (hρIn k))⟩).1
      rw [incomingRiemannState_apply,
        ite_eq_right_iff.mpr fun h ↦ absurd h.1 hle, incomingFluxCap_apply]
      split_ifs with hle'
      · have heq : congestedInv f ρmax (γ k) = fluxMaximizer f ρmax := le_antisymm hle' hu_ge
        rw [heq]
        have hγeq : γ k = f (fluxMaximizer f ρmax) := by
          simpa [cIn, incomingFluxCap_apply, hle] using hact
        exact hγeq.symm.trans hact
      · simp [cIn, incomingFluxCap_apply, hle]
  have hcOut_active : ∀ l, (A.mulVec γ) l = cOut l → cOut' l = cOut l := fun l hact ↦ by
    change outgoingFluxCap f ρmax (outgoingRiemannState f ρmax (ρOut l) ((A.mulVec γ) l)) = cOut l
    by_cases hgt : fluxMaximizer f ρmax < ρOut l
    · have hγeq : (A.mulVec γ) l = f (ρOut l) := by
        simpa [cOut, outgoingFluxCap_apply, not_le.mpr hgt] using hact
      rw [outgoingRiemannState_apply, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hgt, hγeq⟩ h,
        outgoingFluxCap_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hgt)]
      exact hγeq.symm.trans hact
    · have hv_le : freeFlowInv f ρmax ((A.mulVec γ) l) ≤ fluxMaximizer f ρmax :=
        (hf.freeFlowInv_mem_Icc ⟨hA.mulVec_nonneg (fun k ↦ (hγ_mem.1 k).1) l,
          (hγ_mem.2 l).trans (hf.outgoingFluxCap_le_max (hρOut l))⟩).2
      rw [outgoingRiemannState_apply, ite_eq_right_iff.mpr fun h ↦ absurd h.1 hgt,
        outgoingFluxCap_apply, ite_eq_left_iff.mpr fun h ↦ absurd hv_le h]
      simp [cOut, outgoingFluxCap_apply, not_lt.mp hgt]
  rw [hfu]
  refine eq_cgpJunctionFlux_of_isMaxOn hn hP hcIn' hcOut' hγ_mem' fun γ' hγ' ↦ ?_
  by_contra hgt_tot
  have hgt_tot : totalFlux γ < totalFlux γ' := not_le.mp hgt_tot
  let M : ℝ := 1 + (∑ k : Fin n, |γ' k - γ k|) + ∑ l : Fin m, |(A.mulVec (γ' - γ)) l|
  have hM_pos : 0 < M := by
    have h1 : 0 ≤ ∑ k : Fin n, |γ' k - γ k| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have h2 : 0 ≤ ∑ l : Fin m, |(A.mulVec (γ' - γ)) l| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  let gapI : Fin n → ℝ := fun k ↦ if γ k = cIn k then 1 else cIn k - γ k
  let gapJ : Fin m → ℝ := fun l ↦ if (A.mulVec γ) l = cOut l then 1 else cOut l - (A.mulVec γ) l
  have hm_pos : 0 < m := lt_of_lt_of_le hn (hA.le_out_of_nonDegenerate hn hP)
  let δI : ℝ := Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ gapI
  let δJ : ℝ := Finset.univ.inf' ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩ gapJ
  have hδI_pos : 0 < δI := (Finset.lt_inf'_iff _).mpr fun k _ ↦ by
    dsimp only [gapI]; split_ifs with h
    · exact zero_lt_one
    · exact sub_pos.mpr (lt_of_le_of_ne (hγ_mem.1 k).2 h)
  have hδJ_pos : 0 < δJ := (Finset.lt_inf'_iff _).mpr fun l _ ↦ by
    dsimp only [gapJ]; split_ifs with h
    · exact zero_lt_one
    · exact sub_pos.mpr (lt_of_le_of_ne (hγ_mem.2 l) h)
  let ε : ℝ := min (1 / 2) (min δI δJ / M)
  have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos (lt_min hδI_pos hδJ_pos) hM_pos)
  have hε_lt : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hmem_comb : (1 - ε) • γ + ε • γ' ∈ cgpFeasibleSet A cIn cOut := by
    refine ⟨fun k ↦ ?_, fun l ↦ ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      refine ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr hε_lt.le) (hγ_mem.1 k).1)
        (mul_nonneg hε_pos.le (hγ'.1 k).1), ?_⟩
      by_cases hact : γ k = cIn k
      · have hle : γ' k ≤ cIn k := by rw [← hcIn_active k hact]; exact (hγ'.1 k).2
        nlinarith [hγ_mem.1 k]
      · have hδ_le : min δI δJ ≤ cIn k - γ k :=
          (min_le_left δI δJ).trans (by
            simpa [gapI, hact] using Finset.inf'_le gapI (Finset.mem_univ k))
        have hM_ge : |γ' k - γ k| ≤ M := by
          have h1 : |γ' k - γ k| ≤ ∑ i : Fin n, |γ' i - γ i| :=
            Finset.single_le_sum (fun i _ ↦ abs_nonneg (γ' i - γ i)) (Finset.mem_univ k)
          have h2 : 0 ≤ ∑ l : Fin m, |(A.mulVec (γ' - γ)) l| :=
            Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
          linarith
        have hstep : ε * (γ' k - γ k) ≤ min δI δJ := by
          have h0 : 0 ≤ min δI δJ := (lt_min hδI_pos hδJ_pos).le
          calc ε * (γ' k - γ k) ≤ ε * |γ' k - γ k| :=
                mul_le_mul_of_nonneg_left (le_abs_self _) hε_pos.le
            _ ≤ (min δI δJ / M) * M := mul_le_mul (min_le_right _ _) hM_ge (abs_nonneg _)
                (div_nonneg h0 hM_pos.le)
            _ = min δI δJ := div_mul_cancel₀ _ hM_pos.ne'
        linarith
    · have hmul : (A.mulVec ((1 - ε) • γ + ε • γ')) l =
          (A.mulVec γ) l + ε * (A.mulVec (γ' - γ)) l := by
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_sub]
        simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
      rw [hmul]
      by_cases hact : (A.mulVec γ) l = cOut l
      · have hle : (A.mulVec γ') l ≤ cOut l := by rw [← hcOut_active l hact]; exact hγ'.2 l
        have hsub : (A.mulVec (γ' - γ)) l = (A.mulVec γ') l - (A.mulVec γ) l := by
          rw [Matrix.mulVec_sub]; rfl
        rw [hsub]; nlinarith
      · have hδ_le : min δI δJ ≤ cOut l - (A.mulVec γ) l :=
          (min_le_right δI δJ).trans (by
            simpa [gapJ, hact] using Finset.inf'_le gapJ (Finset.mem_univ l))
        have hM_ge : |(A.mulVec (γ' - γ)) l| ≤ M := by
          have h1 : 0 ≤ ∑ k : Fin n, |γ' k - γ k| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
          have h2 : |(A.mulVec (γ' - γ)) l| ≤ ∑ j : Fin m, |(A.mulVec (γ' - γ)) j| :=
            Finset.single_le_sum (fun j _ ↦ abs_nonneg ((A.mulVec (γ' - γ)) j)) (Finset.mem_univ l)
          linarith
        have hstep : ε * (A.mulVec (γ' - γ)) l ≤ min δI δJ := by
          have h0 : 0 ≤ min δI δJ := (lt_min hδI_pos hδJ_pos).le
          calc ε * (A.mulVec (γ' - γ)) l ≤ ε * |(A.mulVec (γ' - γ)) l| :=
                mul_le_mul_of_nonneg_left (le_abs_self _) hε_pos.le
            _ ≤ (min δI δJ / M) * M := mul_le_mul (min_le_right _ _) hM_ge (abs_nonneg _)
                (div_nonneg h0 hM_pos.le)
            _ = min δI δJ := div_mul_cancel₀ _ hM_pos.ne'
        linarith
  have hle : totalFlux ((1 - ε) • γ + ε • γ') ≤ totalFlux γ := by
    change totalFlux ((1 - ε) • γ + ε • γ') ≤ totalFlux (cgpJunctionFlux A cIn cOut)
    exact hγ_max hmem_comb
  have hcomb_tot :
      totalFlux ((1 - ε) • γ + ε • γ') = (1 - ε) * totalFlux γ + ε * totalFlux γ' := by
    simp only [totalFlux_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hcomb_tot] at hle
  nlinarith

end TrafficNetwork
