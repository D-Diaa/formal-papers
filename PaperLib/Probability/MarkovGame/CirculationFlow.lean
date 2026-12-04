module

public import TauCeti.Analysis.Convex.Polyhedron.Extreme
public import TauCeti.Probability.Kernel.Matrix.Basic
public import TauCeti.Probability.MarkovChain.Occupation

import TauCeti.Probability.Kernel.Matrix.Invariance
import TauCeti.Probability.MarkovChain.FiniteEntrance
import TauCeti.Probability.MarkovChain.Reachability

/-!
# Markov Circulation Polytopes, Bellman–Ford Potentials, and Occupation Convergence

This module develops finite-state Markov circulation flows, shortest-walk potential duality,
strongly connected circulation component decomposition, and pathwise occupation convergence for
the induced Markov transition kernel:

1. **Markov circulation polytope (`IsMarkovFlow`)**: probability distributions $\rho$ on
   $J \times J$ satisfying flow conservation $\sum_k \rho(k, s) = \sum_j \rho(s, j)$ at every
   state $s \in J$, pure diagonal circulations (`isMarkovFlow_pure_diag`), uniform cycle flows
   (`cycleFlow`, `isMarkovFlow_cycle`), convexity (`convex_markovFlowSet`), compactness
   (`isCompact_markovFlowSet`), nonemptiness (`nonempty_markovFlowSet`), and polyhedral
   realization (`markovFlowSet_eq_polyhedron` via `TauCeti.polyhedron`).
2. **Bellman–Ford negative-cycle potential lemma**:
   `exists_potential_le_of_forall_isMarkovFlow_nonneg`, showing that nonnegativity of a matrix
   cost $c$ against all Markov circulation flows yields a node potential $w : J \to \mathbb{R}$
   with $w(k) - w(j) \le c(k, j)$ for all $k, j \in J$.
3. **Strongly connected circulation component decomposition**:
   `exists_stronglyConnected_isMarkovFlow_le`, decomposing any Markov flow to extract a nonempty
   strongly connected circulation component $(C, \rho')$ improving the row-supremum objective.
4. **Induced Markov kernel and occupation convergence**:
   `flowTransitionPMF`, `flowTransitionKernel`, stationarity of the marginal row law
   (`invariant_flowTransitionKernel`), and almost-sure occupation-frequency convergence
   (`ae_tendsto_visitCount_div_flowTransitionKernel`) from every initial state $s_0 \in J$.
5. **Non-vacuity and sharpness witnesses**:
   `exists_nontrivial_isMarkovFlow`, `exists_not_isMarkovFlow`, and
   `exists_nontrivial_potential_witness`.

## Main declarations

* `ProbabilityTheory.IsMarkovFlow`, `ProbabilityTheory.isMarkovFlow_def`,
  `ProbabilityTheory.isMarkovFlow_iff`, `ProbabilityTheory.IsMarkovFlow.nonneg`,
  `ProbabilityTheory.IsMarkovFlow.sum_eq_one`, `ProbabilityTheory.IsMarkovFlow.flow_eq`,
  `ProbabilityTheory.IsMarkovFlow.le_one`, `ProbabilityTheory.isMarkovFlow_pure_diag`,
  `ProbabilityTheory.cycleFlow`, `ProbabilityTheory.cycleFlow_def`,
  `ProbabilityTheory.cycleFlow_apply`, `ProbabilityTheory.sum_cycleFlow_mul`,
  `ProbabilityTheory.isMarkovFlow_cycle`, `ProbabilityTheory.convex_markovFlowSet`,
  `ProbabilityTheory.isCompact_markovFlowSet`, `ProbabilityTheory.nonempty_markovFlowSet`,
  `ProbabilityTheory.markovFlowSet_eq_polyhedron`,
  `ProbabilityTheory.exists_potential_le_of_forall_isMarkovFlow_nonneg`,
  `ProbabilityTheory.exists_stronglyConnected_isMarkovFlow_le`,
  `ProbabilityTheory.flowTransitionPMF`, `ProbabilityTheory.flowTransitionPMF_apply_of_mem`,
  `ProbabilityTheory.flowTransitionPMF_apply_of_notMem`, `ProbabilityTheory.flowTransitionKernel`,
  `ProbabilityTheory.flowTransitionKernel_def`,
  `ProbabilityTheory.instIsMarkovKernelFlowTransitionKernel`,
  `ProbabilityTheory.flowTransitionKernel_apply_singleton`,
  `ProbabilityTheory.isProbabilityMeasure_sum_dirac_of_isMarkovFlow`,
  `ProbabilityTheory.invariant_flowTransitionKernel`,
  `ProbabilityTheory.ae_tendsto_visitCount_div_flowTransitionKernel`,
  `ProbabilityTheory.exists_nontrivial_isMarkovFlow`, `ProbabilityTheory.exists_not_isMarkovFlow`,
  `ProbabilityTheory.exists_nontrivial_potential_witness`.
-/

@[expose] public section

namespace ProbabilityTheory

/-! ### 1. Markov circulation polytope -/

section CirculationPolytope

open Finset

/-- A real function $\rho : J \times J \to \mathbb{R}$ on a finite state space $J$ is a
**Markov circulation flow** if it is entrywise nonnegative, sums to $1$, and satisfies flow
conservation $\sum_{k} \rho(k, s) = \sum_{j} \rho(s, j)$ at every state $s \in J$. -/
def IsMarkovFlow {J : Type*} [Fintype J] (ρ : J × J → ℝ) : Prop :=
  (∀ p, 0 ≤ ρ p) ∧ (∑ p : J × J, ρ p = 1) ∧ ∀ s : J, ∑ k : J, ρ (k, s) = ∑ j : J, ρ (s, j)

/-- Unfolding formula for `ProbabilityTheory.IsMarkovFlow`. -/
lemma isMarkovFlow_def {J : Type*} [Fintype J] (ρ : J × J → ℝ) :
    IsMarkovFlow ρ =
      ((∀ p, 0 ≤ ρ p) ∧ (∑ p : J × J, ρ p = 1) ∧
        ∀ s : J, ∑ k : J, ρ (k, s) = ∑ j : J, ρ (s, j)) := rfl

/-- Characterization of `ProbabilityTheory.IsMarkovFlow` by nonnegativity, unit total mass,
and nodal flow balance. -/
@[simp, grind =]
lemma isMarkovFlow_iff {J : Type*} [Fintype J] {ρ : J × J → ℝ} :
    IsMarkovFlow ρ ↔
      (∀ p, 0 ≤ ρ p) ∧ (∑ p : J × J, ρ p = 1) ∧
        ∀ s : J, ∑ k : J, ρ (k, s) = ∑ j : J, ρ (s, j) := Iff.rfl

/-- Every entry of a Markov circulation flow is nonnegative. -/
lemma IsMarkovFlow.nonneg {J : Type*} [Fintype J] {ρ : J × J → ℝ} (hρ : IsMarkovFlow ρ)
    (p : J × J) : 0 ≤ ρ p := hρ.1 p

/-- The total mass of a Markov circulation flow equals $1$. -/
lemma IsMarkovFlow.sum_eq_one {J : Type*} [Fintype J] {ρ : J × J → ℝ} (hρ : IsMarkovFlow ρ) :
    ∑ p : J × J, ρ p = 1 := hρ.2.1

/-- Flow conservation at state $s$: total incoming flow equals total outgoing flow. -/
lemma IsMarkovFlow.flow_eq {J : Type*} [Fintype J] {ρ : J × J → ℝ} (hρ : IsMarkovFlow ρ)
    (s : J) : ∑ k : J, ρ (k, s) = ∑ j : J, ρ (s, j) := hρ.2.2 s

/-- Every entry of a Markov circulation flow is at most $1$. -/
lemma IsMarkovFlow.le_one {J : Type*} [Fintype J] {ρ : J × J → ℝ} (hρ : IsMarkovFlow ρ)
    (p : J × J) : ρ p ≤ 1 := by
  rw [← hρ.sum_eq_one]
  exact Finset.single_le_sum (fun q _ ↦ hρ.nonneg q) (Finset.mem_univ p)

/-- The unit point-mass circulation concentrated at the self-loop $(s, s)$ is a Markov flow. -/
theorem isMarkovFlow_pure_diag {J : Type*} [Fintype J] [DecidableEq J] (s : J) :
    IsMarkovFlow (fun p : J × J ↦ if p = (s, s) then (1 : ℝ) else 0) := by
  refine ⟨fun p ↦ by dsimp only; split_ifs <;> norm_num, by simp, fun u ↦ ?_⟩
  by_cases hu : u = s <;> simp [hu]

/-- Uniform edge circulation flow along a finite walk $p : \mathrm{Fin}\,(n + 1) \to J$, assigning
weight $n^{-1}$ to each traversed step $(p(t), p(t + 1))$. -/
noncomputable def cycleFlow {J : Type*} [DecidableEq J] {n : ℕ} (p : Fin (n + 1) → J)
    (e : J × J) : ℝ :=
  ∑ t : Fin n, if e = (p t.castSucc, p t.succ) then (n : ℝ)⁻¹ else 0

/-- Unfolding formula for `ProbabilityTheory.cycleFlow`. -/
lemma cycleFlow_def {J : Type*} [DecidableEq J] {n : ℕ} (p : Fin (n + 1) → J) :
    cycleFlow p = fun e ↦ ∑ t : Fin n, if e = (p t.castSucc, p t.succ) then (n : ℝ)⁻¹ else 0 := rfl

/-- Pointwise evaluation of `ProbabilityTheory.cycleFlow`. -/
@[simp, grind =]
lemma cycleFlow_apply {J : Type*} [DecidableEq J] {n : ℕ} (p : Fin (n + 1) → J) (e : J × J) :
    cycleFlow p e = ∑ t : Fin n, if e = (p t.castSucc, p t.succ) then (n : ℝ)⁻¹ else 0 := rfl

/-- Pairing a cost matrix $c : J \to J \to \mathbb{R}$ with `cycleFlow p` averages the edge costs
along the walk $p$. -/
theorem sum_cycleFlow_mul {J : Type*} [Fintype J] [DecidableEq J] {n : ℕ}
    (p : Fin (n + 1) → J) (c : J → J → ℝ) :
    (∑ k : J, ∑ j : J, cycleFlow p (k, j) * c k j) =
      (n : ℝ)⁻¹ * ∑ t : Fin n, c (p t.castSucc) (p t.succ) := by
  rw [← Fintype.sum_prod_type']
  simp_rw [cycleFlow_apply, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ ↦ by simp

/-- The uniform edge flow `cycleFlow p` along any positive-length closed walk $p$ ($0 < n$ and
$p(0) = p(\mathrm{last}\,n)$) is a Markov circulation flow. -/
theorem isMarkovFlow_cycle {J : Type*} [Fintype J] [DecidableEq J] {n : ℕ} (hn : 0 < n)
    {p : Fin (n + 1) → J} (hp : p 0 = p (Fin.last n)) : IsMarkovFlow (cycleFlow p) := by
  refine ⟨fun e ↦ Finset.sum_nonneg fun t _ ↦ by split_ifs <;> positivity, ?_, fun s ↦ ?_⟩
  · simp_rw [cycleFlow_apply]; rw [Finset.sum_comm]
    simp [mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn.ne' : (n : ℝ) ≠ 0)]
  · simp_rw [cycleFlow_apply]
    have hl : (∑ k : J, ∑ t : Fin n,
        if (k, s) = (p t.castSucc, p t.succ) then (n : ℝ)⁻¹ else 0) =
        ∑ t : Fin n, if p t.succ = s then (n : ℝ)⁻¹ else 0 := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun t _ ↦ by
        simp only [Prod.mk.injEq]; by_cases hs : p t.succ = s <;> simp [hs, Ne.symm]
    have hr : (∑ j : J, ∑ t : Fin n,
        if (s, j) = (p t.castSucc, p t.succ) then (n : ℝ)⁻¹ else 0) =
        ∑ t : Fin n, if p t.castSucc = s then (n : ℝ)⁻¹ else 0 := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun t _ ↦ by
        simp only [Prod.mk.injEq]; by_cases hs : p t.castSucc = s <;> simp [hs, Ne.symm]
    have hsplit1 := Fin.sum_univ_castSucc (fun t ↦ if p t = s then (n : ℝ)⁻¹ else 0)
    have hsplit2 := Fin.sum_univ_succ (fun t ↦ if p t = s then (n : ℝ)⁻¹ else 0)
    rw [hp] at hsplit2; rw [hl, hr]; linarith

/-- The set of Markov circulation flows is convex. -/
theorem convex_markovFlowSet {J : Type*} [Fintype J] :
    Convex ℝ {ρ : J × J → ℝ | IsMarkovFlow ρ} := by
  rintro ρ₁ hρ₁ ρ₂ hρ₂ a b ha hb hab
  rw [Set.mem_ofPred_eq, isMarkovFlow_iff] at hρ₁ hρ₂ ⊢
  refine ⟨fun p ↦ add_nonneg (mul_nonneg ha (hρ₁.1 p)) (mul_nonneg hb (hρ₂.1 p)), ?_, fun s ↦ ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hρ₁.2.1, hρ₂.2.1, mul_one, hab]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hρ₁.2.2 s, hρ₂.2.2 s]

/-- The set of Markov circulation flows is compact in the product topology on `J × J → ℝ`. -/
theorem isCompact_markovFlowSet {J : Type*} [Fintype J] :
    IsCompact {ρ : J × J → ℝ | IsMarkovFlow ρ} := by
  have hbox : IsCompact (Set.univ.pi fun _ : J × J ↦ Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hsub : {ρ : J × J → ℝ | IsMarkovFlow ρ} ⊆ Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) 1 :=
    fun ρ hρ p _ ↦ ⟨hρ.nonneg p, hρ.le_one p⟩
  have hclosed : IsClosed {ρ : J × J → ℝ | IsMarkovFlow ρ} := by
    have heq : {ρ : J × J → ℝ | IsMarkovFlow ρ} =
        (⋂ p : J × J, {ρ | 0 ≤ ρ p}) ∩ {ρ | ∑ p, ρ p = 1} ∩
          ⋂ s : J, {ρ | ∑ k, ρ (k, s) = ∑ j, ρ (s, j)} := by
      ext ρ; simp [isMarkovFlow_iff, and_assoc]
    rw [heq]
    exact ((isClosed_iInter fun p ↦ isClosed_le continuous_const (continuous_apply p)).inter
      (isClosed_eq (by fun_prop) continuous_const)).inter
      (isClosed_iInter fun s ↦ isClosed_eq (by fun_prop) (by fun_prop))
  exact hbox.of_isClosed_subset hclosed hsub

/-- On any nonempty finite state space, the Markov circulation polytope is nonempty. -/
theorem nonempty_markovFlowSet {J : Type*} [Fintype J] [Nonempty J] :
    {ρ : J × J → ℝ | IsMarkovFlow ρ}.Nonempty := by
  classical obtain ⟨s⟩ := ‹Nonempty J›; exact ⟨_, isMarkovFlow_pure_diag s⟩

universe u in
/-- The Markov circulation set coincides with a `TauCeti.polyhedron` cut out by finitely many
continuous linear functionals. -/
theorem markovFlowSet_eq_polyhedron {J : Type u} [Fintype J] :
    ∃ (ι : Type u) (_ : Finite ι) (f : ι → Module.Dual ℝ (J × J → ℝ)) (c : ι → ℝ),
      {ρ : J × J → ℝ | IsMarkovFlow ρ} = TauCeti.polyhedron f c := by
  let ι : Type u := (J × J) ⊕ Bool ⊕ (J × Bool)
  let eval (p : J × J) : Module.Dual ℝ (J × J → ℝ) := LinearMap.proj p
  let f : ι → Module.Dual ℝ (J × J → ℝ) := fun i ↦ match i with
    | Sum.inl p => eval p
    | Sum.inr (Sum.inl true) => ∑ p : J × J, eval p
    | Sum.inr (Sum.inl false) => -(∑ p : J × J, eval p)
    | Sum.inr (Sum.inr (s, true)) => (∑ k : J, eval (k, s)) - ∑ j : J, eval (s, j)
    | Sum.inr (Sum.inr (s, false)) => (∑ j : J, eval (s, j)) - ∑ k : J, eval (k, s)
  let c : ι → ℝ := fun i ↦ match i with
    | Sum.inl _ => 0 | Sum.inr (Sum.inl true) => 1
    | Sum.inr (Sum.inl false) => -1 | Sum.inr (Sum.inr _) => 0
  refine ⟨ι, inferInstance, f, c, ?_⟩
  ext ρ
  rw [Set.mem_ofPred_eq, TauCeti.mem_polyhedron, isMarkovFlow_iff]
  refine ⟨fun ⟨hnn, hsum, hflow⟩ i ↦ ?_, fun h ↦
    ⟨fun p ↦ h (Sum.inl p), le_antisymm ?_ ?_, fun s ↦ le_antisymm ?_ ?_⟩⟩
  · rcases i with p | (b | ⟨s, b⟩)
    · exact hnn p
    · cases b <;> simp [f, c, eval, LinearMap.sum_apply, LinearMap.proj_apply, hsum]
    · cases b <;>
        simp [f, c, eval, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.proj_apply, hflow s]
  · have hle := h (Sum.inr (Sum.inl false))
    simp only [f, c, eval, LinearMap.neg_apply, LinearMap.sum_apply, LinearMap.proj_apply] at hle
    linarith
  · simpa [f, c, eval, LinearMap.sum_apply, LinearMap.proj_apply] using h (Sum.inr (Sum.inl true))
  · have hle := h (Sum.inr (Sum.inr (s, false)))
    simp only [f, c, eval, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.proj_apply] at hle
    linarith
  · have hge := h (Sum.inr (Sum.inr (s, true)))
    simp only [f, c, eval, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.proj_apply] at hge
    linarith

end CirculationPolytope

/-! ### 2. Bellman–Ford Negative-Cycle Potential Lemma -/

section BellmanFordPotential

open Finset

private def walkCost {J : Type*} (c : J → J → ℝ) {m : ℕ} (p : Fin (m + 1) → J) : ℝ :=
  ∑ t : Fin m, c (p t.castSucc) (p t.succ)

private noncomputable def minWalkCost {J : Type*} [Fintype J] [Nonempty J]
    (c : J → J → ℝ) : ℕ → J → ℝ
  | 0, _ => 0
  | n + 1, s =>
      min (minWalkCost c n s)
        (Finset.univ.inf' Finset.univ_nonempty fun k ↦ minWalkCost c n k + c k s)

private lemma minWalkCost_antitone {J : Type*} [Fintype J] [Nonempty J]
    (c : J → J → ℝ) {m n : ℕ} (hmn : m ≤ n) (s : J) :
    minWalkCost c n s ≤ minWalkCost c m s := by
  induction n, hmn using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => exact (min_le_left _ _).trans ih

private lemma minWalkCost_succ_le_add {J : Type*} [Fintype J] [Nonempty J]
    (c : J → J → ℝ) (n : ℕ) (k s : J) :
    minWalkCost c (n + 1) s ≤ minWalkCost c n k + c k s :=
  (min_le_right _ _).trans (Finset.inf'_le (fun k ↦ minWalkCost c n k + c k s) (mem_univ k))

private lemma walkCost_snoc {J : Type*} (c : J → J → ℝ) {m : ℕ} (p : Fin (m + 1) → J) (s : J) :
    walkCost c (Fin.snoc p s) = walkCost c p + c (p (Fin.last m)) s := by
  unfold walkCost; rw [Fin.sum_univ_castSucc]; congr 1
  · refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [show (Fin.castSucc t).castSucc = t.castSucc.castSucc from rfl,
      show (Fin.castSucc t).succ = t.succ.castSucc from rfl, Fin.snoc_castSucc, Fin.snoc_castSucc]
  · simp [Fin.snoc_last]

private lemma exists_walk_eq_minWalkCost {J : Type*} [Fintype J] [Nonempty J]
    (c : J → J → ℝ) (n : ℕ) (s : J) :
    ∃ m ≤ n, ∃ p : Fin (m + 1) → J, p (Fin.last m) = s ∧ walkCost c p = minWalkCost c n s := by
  induction n generalizing s with
  | zero => exact ⟨0, le_rfl, fun _ ↦ s, rfl, by simp [walkCost, minWalkCost]⟩
  | succ n ih =>
    rcases le_total (minWalkCost c n s)
        (Finset.univ.inf' Finset.univ_nonempty fun k ↦ minWalkCost c n k + c k s) with h | h
    · obtain ⟨m, hm, p, hp, hcost⟩ := ih s
      exact ⟨m, hm.trans (Nat.le_succ n), p, hp, hcost.trans (min_eq_left h).symm⟩
    · obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
        (fun k ↦ minWalkCost c n k + c k s)
      obtain ⟨m, hm, p, hp, hcost⟩ := ih k
      refine ⟨m + 1, Nat.succ_le_succ hm, Fin.snoc p s, by simp, ?_⟩
      rw [walkCost_snoc, hp, hcost, ← hk]; simp only [minWalkCost, min_eq_right h]

private lemma minWalkCost_le_walkCost {J : Type*} [Fintype J] [Nonempty J]
    (c : J → J → ℝ) {m n : ℕ} (hmn : m ≤ n) (p : Fin (m + 1) → J) :
    minWalkCost c n (p (Fin.last m)) ≤ walkCost c p := by
  induction m generalizing n with
  | zero =>
    simpa [walkCost, minWalkCost] using minWalkCost_antitone c (Nat.zero_le n) (p (Fin.last 0))
  | succ m ih =>
    obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    let p' : Fin (m + 1) → J := fun t ↦ p t.castSucc
    have hrec : walkCost c p = walkCost c p' + c (p' (Fin.last m)) (p (Fin.last (m + 1))) := by
      unfold walkCost; rw [Fin.sum_univ_castSucc]; rfl
    rw [hrec]
    exact (minWalkCost_succ_le_add c n' (p' (Fin.last m)) (p (Fin.last (m + 1)))).trans
      (add_le_add (ih (Nat.le_of_succ_le_succ hmn) p') le_rfl)

private lemma walkCost_splice_le {J : Type*} (c : J → J → ℝ) {m : ℕ}
    (p : Fin (m + 1) → J) {i j : Fin (m + 1)} (hij : i < j) (hp : p i = p j)
    (hcyc : ∀ {d : ℕ} (q : Fin (d + 1) → J), 0 < d → q 0 = q (Fin.last d) → 0 ≤ walkCost c q) :
    ∃ m' < m, ∃ p' : Fin (m' + 1) → J,
      p' (Fin.last m') = p (Fin.last m) ∧ walkCost c p' ≤ walkCost c p := by
  let d := j.1 - i.1
  let r := m - j.1
  let m' := i.1 + r
  have hm_eq : m = i.1 + d + r := by have : i.1 < j.1 := hij; have := j.isLt; omega
  let q : Fin (d + 1) → J := fun t ↦ p ⟨i.1 + t.1, by omega⟩
  have hq_closed : q 0 = q (Fin.last d) := by
    have h0 : (⟨i.1 + (0 : Fin (d + 1)).1, by omega⟩ : Fin (m + 1)) = i := by ext; simp
    have h1 : (⟨i.1 + (Fin.last d).1, by omega⟩ : Fin (m + 1)) = j := by ext; simp [d]; omega
    simp only [q, h0, h1, hp]
  have hq_nn : 0 ≤ walkCost c q := hcyc q (Nat.sub_pos_of_lt hij) hq_closed
  let p' : Fin (m' + 1) → J := fun t ↦
    if h : t.1 ≤ i.1 then p ⟨t.1, by omega⟩ else p ⟨t.1 + d, by omega⟩
  have hp'_le : ∀ t (ht : t ≤ i.1) (htm : t ≤ m'),
      p' ⟨t, Nat.lt_succ_of_le htm⟩ = p ⟨t, by omega⟩ := fun t ht htm ↦ by
    dsimp only [p']; simp only [ht, ↓reduceDIte]
  have hp'_ge : ∀ t (ht : t ≤ r) (htm : i.1 + t ≤ m'),
      p' ⟨i.1 + t, Nat.lt_succ_of_le htm⟩ = p ⟨j.1 + t, by omega⟩ := fun t ht htm ↦ by
    rcases Nat.eq_zero_or_pos t with rfl | ht0
    · exact (hp'_le i.1 le_rfl htm).trans
        ((congrArg p (Fin.ext rfl : (⟨i.1, by omega⟩ : Fin (m + 1)) = i)).trans
          (hp.trans (congrArg p (Fin.ext (by simp)))))
    · have hgt : ¬ i.1 + t ≤ i.1 := by omega
      dsimp only [p']; simp only [hgt, ↓reduceDIte]
      exact congrArg p (Fin.ext (by dsimp; omega))
  let f (t : ℕ) : ℝ := if h : t < m then c (p ⟨t, by omega⟩) (p ⟨t + 1, by omega⟩) else 0
  have hwalk_p : walkCost c p = ∑ t ∈ Finset.range m, f t := by
    unfold walkCost; rw [← Fin.sum_univ_eq_sum_range f m]
    exact Finset.sum_congr rfl fun t _ ↦ by simp only [f, t.isLt, ↓reduceDIte]; rfl
  have hwalk_q : walkCost c q = ∑ t ∈ Finset.range d, f (i.1 + t) := by
    unfold walkCost; rw [← Fin.sum_univ_eq_sum_range (fun t ↦ f (i.1 + t)) d]
    exact Finset.sum_congr rfl fun t _ ↦ by
      simp only [f, show i.1 + t.1 < m from by omega, ↓reduceDIte, q]; congr 1
  have hwalk_p' : walkCost c p' =
      (∑ t ∈ Finset.range i.1, f t) + ∑ t ∈ Finset.range r, f (j.1 + t) := by
    let g (t : ℕ) : ℝ := if h : t < m' then c (p' ⟨t, by omega⟩) (p' ⟨t + 1, by omega⟩) else 0
    have h1 : walkCost c p' = ∑ t ∈ Finset.range (i.1 + r), g t := by
      unfold walkCost; rw [← Fin.sum_univ_eq_sum_range g m']
      exact Finset.sum_congr rfl fun t _ ↦ by simp only [g, t.isLt, ↓reduceDIte]; rfl
    rw [h1, Finset.sum_range_add]
    refine congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun t ht ↦ ?_) (Finset.sum_congr rfl fun t ht ↦ ?_)
    · have hti : t < i.1 := Finset.mem_range.mp ht
      simp only [g, f, show t < m' from by omega, show t < m from by omega, ↓reduceDIte,
        hp'_le t hti.le (by omega), hp'_le (t + 1) hti (by omega)]
    · have htr : t < r := Finset.mem_range.mp ht
      simp only [g, f, show i.1 + t < m' from by omega, show j.1 + t < m from by omega,
        ↓reduceDIte, hp'_ge t htr.le (by omega),
        show i.1 + t + 1 = i.1 + (t + 1) from by omega, hp'_ge (t + 1) htr (by omega),
        show j.1 + t + 1 = j.1 + (t + 1) from by omega]
  have hsum_p : (∑ t ∈ Finset.range m, f t) =
      (∑ t ∈ Finset.range i.1, f t) + (∑ t ∈ Finset.range d, f (i.1 + t)) +
        ∑ t ∈ Finset.range r, f (j.1 + t) := by
    nth_rw 1 [hm_eq]; rw [Finset.sum_range_add, Finset.sum_range_add]; congr 1
    exact Finset.sum_congr rfl fun t _ ↦ by rw [show i.1 + d = j.1 from by omega]
  refine ⟨m', by omega, p', ?_, ?_⟩
  · simpa [m', Fin.last, r] using
      (hp'_ge r le_rfl (by omega)).trans (congrArg p (Fin.ext (by simp; omega)))
  · rw [hwalk_p', hwalk_p, hsum_p, ← hwalk_q]; linarith

private lemma exists_short_walk_le {J : Type*} [Fintype J] (c : J → J → ℝ)
    (hcyc : ∀ {d : ℕ} (q : Fin (d + 1) → J), 0 < d → q 0 = q (Fin.last d) → 0 ≤ walkCost c q)
    (m : ℕ) (p : Fin (m + 1) → J) :
    ∃ m' < Fintype.card J, ∃ p' : Fin (m' + 1) → J,
      p' (Fin.last m') = p (Fin.last m) ∧ walkCost c p' ≤ walkCost c p := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases lt_or_ge m (Fintype.card J) with hm | hm
    · exact ⟨m, hm, p, rfl, le_rfl⟩
    · have hcard : Fintype.card J < Fintype.card (Fin (m + 1)) := by rw [Fintype.card_fin]; omega
      obtain ⟨i, j, hne, hij_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt p hcard
      have hex : ∃ a b : Fin (m + 1), a < b ∧ p a = p b := by
        rcases lt_or_gt_of_ne hne with h | h; exacts [⟨i, j, h, hij_eq⟩, ⟨j, i, h, hij_eq.symm⟩]
      obtain ⟨a, b, hab, heq⟩ := hex
      obtain ⟨m₁, hm₁, p₁, hp₁, hle₁⟩ := walkCost_splice_le c p hab heq hcyc
      obtain ⟨m', hm', p', hp', hle₂⟩ := ih m₁ hm₁ p₁
      exact ⟨m', hm', p', hp'.trans hp₁, hle₂.trans hle₁⟩

/-- **Bellman–Ford negative-cycle potential lemma**: if a cost matrix $c : J \to J \to \mathbb{R}$
has nonnegative total weight against every Markov circulation flow, then there exists a potential
$w : J \to \mathbb{R}$ satisfying $w(k) - w(j) \le c(k, j)$ for all $k, j \in J$. -/
theorem exists_potential_le_of_forall_isMarkovFlow_nonneg {J : Type*} [Fintype J] [Nonempty J]
    (c : J → J → ℝ) (hc : ∀ ρ : J × J → ℝ, IsMarkovFlow ρ → 0 ≤ ∑ k, ∑ j, ρ (k, j) * c k j) :
    ∃ w : J → ℝ, ∀ k j, w k - w j ≤ c k j := by
  classical
  let N := Fintype.card J
  have hcyc : ∀ {d : ℕ} (q : Fin (d + 1) → J),
      0 < d → q 0 = q (Fin.last d) → 0 ≤ walkCost c q := fun {d} q hd hq ↦ by
    have hnn := hc (cycleFlow q) (isMarkovFlow_cycle hd hq)
    rw [sum_cycleFlow_mul] at hnn
    exact nonneg_of_mul_nonneg_right hnn (inv_pos.mpr (Nat.cast_pos.mpr hd))
  have hstab : ∀ s : J, minWalkCost c N s ≤ minWalkCost c (N + 1) s := fun s ↦ by
    obtain ⟨m, _, p, hp_last, hcost⟩ := exists_walk_eq_minWalkCost c (N + 1) s
    obtain ⟨m', hm'_lt, p', hp'_last, hle⟩ := exists_short_walk_le c hcyc m p
    have hlb := minWalkCost_le_walkCost c hm'_lt.le p'
    rw [hp'_last, hp_last] at hlb
    exact hlb.trans (hle.trans hcost.le)
  refine ⟨fun s ↦ -minWalkCost c N s, fun k j ↦ ?_⟩
  have hrelax := (hstab j).trans (minWalkCost_succ_le_add c N k j)
  linarith

end BellmanFordPotential

/-! ### 3. Strongly Connected Circulation Component Decomposition -/

section StronglyConnectedDecomposition

open Finset

private noncomputable def suppRow {J : Type*} [Fintype J] (ρ : J × J → ℝ) : Finset J := by
  classical
  exact Finset.univ.filter fun k ↦ 0 < ∑ j, ρ (k, j)

private lemma mem_suppRow {J : Type*} [Fintype J] {ρ : J × J → ℝ} {k : J} :
    k ∈ suppRow ρ ↔ 0 < ∑ j, ρ (k, j) := by classical simp [suppRow]

private lemma suppRow_nonempty {J : Type*} [Fintype J] {ρ : J × J → ℝ} (hρ : IsMarkovFlow ρ) :
    (suppRow ρ).Nonempty := by
  by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
  have hsum : ∑ p : J × J, ρ p = 0 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun k _ ↦ le_antisymm ?_ (Finset.sum_nonneg fun _ _ ↦ hρ.nonneg _)
    have hk : k ∉ suppRow ρ := by simp [h]
    rwa [mem_suppRow, not_lt] at hk
  linarith [hρ.sum_eq_one]

private lemma suppRow_closed {J : Type*} [Fintype J] {ρ : J × J → ℝ} (hρ : IsMarkovFlow ρ) :
    ∀ k ∈ suppRow ρ, ∀ j : J, 0 < ρ (k, j) → j ∈ suppRow ρ := fun k _ j hkj ↦ by
  rw [mem_suppRow, ← hρ.flow_eq j]
  exact lt_of_lt_of_le hkj (Finset.single_le_sum (fun x _ ↦ hρ.nonneg (x, j)) (Finset.mem_univ k))

private lemma exists_min_closed_subset {J : Type*} [Fintype J] {ρ : J × J → ℝ}
    (hρ : IsMarkovFlow ρ) :
    ∃ C : Finset J, C.Nonempty ∧ C ⊆ suppRow ρ ∧ (∀ k ∈ C, ∀ j : J, 0 < ρ (k, j) → j ∈ C) ∧
      ∀ D : Finset J, D.Nonempty → D ⊆ C → (∀ k ∈ D, ∀ j : J, 0 < ρ (k, j) → j ∈ D) → D = C := by
  classical
  let cand := Finset.univ.filter fun D : Finset J ↦
    D.Nonempty ∧ D ⊆ suppRow ρ ∧ ∀ k ∈ D, ∀ j, 0 < ρ (k, j) → j ∈ D
  have hmem : suppRow ρ ∈ cand := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, suppRow_nonempty hρ, Finset.Subset.rfl, suppRow_closed hρ⟩
  obtain ⟨C, hC_mem, hC_min⟩ := Finset.exists_min_image cand Finset.card ⟨suppRow ρ, hmem⟩
  obtain ⟨_, hC_ne, hC_sub, hC_closed⟩ := Finset.mem_filter.mp hC_mem
  refine ⟨C, hC_ne, hC_sub, hC_closed, fun D hD_ne hD_sub hD_closed ↦ ?_⟩
  exact Finset.eq_of_subset_of_card_le hD_sub
    (hC_min D (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hD_ne, hD_sub.trans hC_sub, hD_closed⟩))

private lemma stronglyConnected_of_min_closed {J : Type*} [Fintype J] {ρ : J × J → ℝ}
    {C : Finset J} (hC_sub : C ⊆ suppRow ρ)
    (hC_closed : ∀ k ∈ C, ∀ j : J, 0 < ρ (k, j) → j ∈ C)
    (hC_min : ∀ D : Finset J, D.Nonempty → D ⊆ C →
      (∀ k ∈ D, ∀ j : J, 0 < ρ (k, j) → j ∈ D) → D = C) :
    ∀ k ∈ C, ∀ k' ∈ C, ∃ n : ℕ, 0 < n ∧ ∃ p : Fin (n + 1) → J,
      p 0 = k ∧ p (Fin.last n) = k' ∧ ∀ t : Fin n, 0 < ρ (p t.castSucc, p t.succ) := by
  classical
  intro k hk k' hk'
  let D : Finset J := C.filter fun x ↦ ∃ n : ℕ, 0 < n ∧ ∃ p : Fin (n + 1) → J,
    p 0 = k ∧ p (Fin.last n) = x ∧ ∀ t : Fin n, 0 < ρ (p t.castSucc, p t.succ)
  have hD_ne : D.Nonempty := by
    have hk_pos : 0 < ∑ j, ρ (k, j) := mem_suppRow.mp (hC_sub hk)
    obtain ⟨j, _, hj⟩ : ∃ j ∈ Finset.univ, 0 < ρ (k, j) := by
      by_contra hle; push Not at hle; linarith [Finset.sum_nonpos fun j hj ↦ hle j hj]
    refine ⟨j, Finset.mem_filter.mpr ⟨hC_closed k hk j hj, 1, Nat.one_pos, ![k, j],
      rfl, rfl, fun t ↦ by fin_cases t; exact hj⟩⟩
  have hD_closed : ∀ u ∈ D, ∀ v : J, 0 < ρ (u, v) → v ∈ D := fun u hu v huv ↦ by
    obtain ⟨huC, n, hn, p, hp0, hpn, hp_pos⟩ := Finset.mem_filter.mp hu
    refine Finset.mem_filter.mpr ⟨hC_closed u huC v huv, n + 1, Nat.succ_pos n, Fin.snoc p v,
      by simp [hp0], by simp, Fin.lastCases (by simp [hpn, huv]) fun s ↦ ?_⟩
    rw [show s.castSucc.succ = s.succ.castSucc from rfl]
    simp only [Fin.snoc_castSucc]; exact hp_pos s
  have hDC : D = C := hC_min D hD_ne (Finset.filter_subset _ _) hD_closed
  rw [← hDC, Finset.mem_filter] at hk'
  exact hk'.2

private lemma incoming_zero_of_outgoing_closed {J : Type*} [Fintype J] {ρ : J × J → ℝ}
    (hρ : IsMarkovFlow ρ) {C : Finset J}
    (hC_closed : ∀ k ∈ C, ∀ j : J, 0 < ρ (k, j) → j ∈ C) :
    ∀ j ∉ C, ∀ k ∈ C, ρ (j, k) = 0 := by
  classical
  have hout : ∑ k ∈ C, ∑ j : J, ρ (k, j) = ∑ k ∈ C, ∑ j ∈ C, ρ (k, j) :=
    Finset.sum_congr rfl fun k hk ↦ (Finset.sum_subset (Finset.subset_univ C) fun j _ hjC ↦
      le_antisymm (not_lt.mp fun hpos ↦ hjC (hC_closed k hk j hpos)) (hρ.nonneg (k, j))).symm
  have hbal : ∑ k ∈ C, ∑ j : J, ρ (k, j) = ∑ k ∈ C, ∑ j : J, ρ (j, k) :=
    Finset.sum_congr rfl fun k _ ↦ (hρ.flow_eq k).symm
  have hsplit : ∑ k ∈ C, ∑ j : J, ρ (j, k) =
      (∑ k ∈ C, ∑ j ∈ C, ρ (j, k)) + ∑ k ∈ C, ∑ j ∈ Finset.univ \ C, ρ (j, k) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [← Finset.sum_sdiff (Finset.subset_univ C), add_comm]
  have hcross : ∑ k ∈ C, ∑ j ∈ Finset.univ \ C, ρ (j, k) = 0 := by
    have hcomm : ∑ k ∈ C, ∑ j ∈ C, ρ (j, k) = ∑ k ∈ C, ∑ j ∈ C, ρ (k, j) := Finset.sum_comm
    linarith
  intro j hj k hk
  have hrow := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ hρ.nonneg _).mp hcross k hk
  exact (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ hρ.nonneg _).mp hrow j
    (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩)

private lemma sup'_mul_nonneg {I : Type*} [Fintype I] [Nonempty I] {α : ℝ} (hα : 0 ≤ α)
    (f : I → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty (fun i ↦ α * f i) =
      α * Finset.univ.sup' Finset.univ_nonempty f := by
  apply le_antisymm
  · exact Finset.sup'_le _ _ fun i hi ↦ mul_le_mul_of_nonneg_left (Finset.le_sup' f hi) hα
  · obtain ⟨i₀, hi₀, heq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty f
    rw [heq]; exact Finset.le_sup' (fun i ↦ α * f i) hi₀

private lemma isMarkovFlow_restrict_div {J : Type*} [Fintype J] [DecidableEq J]
    {ρ : J × J → ℝ} (hρ : IsMarkovFlow ρ) (S : Finset J) {α : ℝ} (hα : 0 < α)
    (hsum : ∑ k ∈ S, ∑ j ∈ S, ρ (k, j) = α)
    (hno_in : ∀ k ∉ S, ∀ j ∈ S, ρ (k, j) = 0)
    (hno_out : ∀ k ∈ S, ∀ j ∉ S, ρ (k, j) = 0) :
    IsMarkovFlow (fun e : J × J ↦ if e.1 ∈ S ∧ e.2 ∈ S then ρ e / α else 0) := by
  refine ⟨fun e ↦ by dsimp only; split_ifs; exacts [div_nonneg (hρ.nonneg e) hα.le, le_rfl],
    ?_, fun s ↦ ?_⟩
  · rw [Fintype.sum_prod_type]
    have hs : (∑ k : J, ∑ j : J, if k ∈ S ∧ j ∈ S then ρ (k, j) / α else 0) =
        ∑ k ∈ S, ∑ j ∈ S, ρ (k, j) / α := by
      rw [← Finset.sum_subset (Finset.subset_univ S) fun k _ hk ↦
        Finset.sum_eq_zero fun j _ ↦ by simp [hk]]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [← Finset.sum_subset (Finset.subset_univ S) fun j _ hj ↦ by simp [hj]]
      exact Finset.sum_congr rfl fun j hj ↦ by simp [hk, hj]
    rw [hs]; simp_rw [← Finset.sum_div]; rw [hsum, div_self hα.ne']
  · by_cases hs : s ∈ S
    · have hl : (∑ k : J, if k ∈ S ∧ s ∈ S then ρ (k, s) / α else 0) =
          (∑ k : J, ρ (k, s)) / α := by
        rw [Finset.sum_div]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hk : k ∈ S <;> [simp [hk, hs]; simp [hk, hno_in k hk s hs]]
      have hr : (∑ j : J, if s ∈ S ∧ j ∈ S then ρ (s, j) / α else 0) =
          (∑ j : J, ρ (s, j)) / α := by
        rw [Finset.sum_div]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hj : j ∈ S <;> [simp [hs, hj]; simp [hs, hj, hno_out s hs j hj]]
      dsimp only; rw [hl, hr, hρ.flow_eq s]
    · dsimp only
      rw [Finset.sum_eq_zero fun k _ ↦ by simp [hs], Finset.sum_eq_zero fun j _ ↦ by simp [hs]]

private lemma sum_sup'_restrict_div {J I : Type*} [Fintype J] [DecidableEq J]
    [Fintype I] [Nonempty I] (r : J → I → J → ℝ) (ρ : J × J → ℝ) (S : Finset J) {α : ℝ}
    (hα : 0 < α) (hno_out : ∀ k ∈ S, ∀ j ∉ S, ρ (k, j) = 0) :
    (∑ k ∈ S, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ∑ j, ρ (k, j) * r k i j)) =
      α * ∑ k, Finset.univ.sup' Finset.univ_nonempty
        (fun i ↦ ∑ j, (if k ∈ S ∧ j ∈ S then ρ (k, j) / α else 0) * r k i j) := by
  have hsup_zero : Finset.univ.sup' Finset.univ_nonempty (fun _ : I ↦ (0 : ℝ)) = 0 := by
    obtain ⟨i₀⟩ := ‹Nonempty I›
    exact le_antisymm (Finset.sup'_le _ _ fun _ _ ↦ le_rfl)
      (Finset.le_sup' (fun _ : I ↦ (0 : ℝ)) (Finset.mem_univ i₀))
  have houter : (∑ k : J, Finset.univ.sup' Finset.univ_nonempty
      (fun i ↦ ∑ j, (if k ∈ S ∧ j ∈ S then ρ (k, j) / α else 0) * r k i j)) =
      ∑ k ∈ S, Finset.univ.sup' Finset.univ_nonempty
        (fun i ↦ ∑ j, (if k ∈ S ∧ j ∈ S then ρ (k, j) / α else 0) * r k i j) := by
    symm; refine Finset.sum_subset (Finset.subset_univ S) fun k _ hk ↦ ?_
    simp [hk, hsup_zero]
  rw [houter, Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [← sup'_mul_nonneg hα.le]; refine congrArg _ (funext fun i ↦ ?_); rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : j ∈ S
  · simp only [hk, hj, and_self, ↓reduceIte]; field_simp [hα.ne']
  · simp [hj, hno_out k hk j hj]

private lemma exists_stronglyConnected_aux {J I : Type*} [Fintype J] [Fintype I] [Nonempty I]
    (r : J → I → J → ℝ) (n : ℕ) :
    ∀ {ρ : J × J → ℝ}, IsMarkovFlow ρ → (suppRow ρ).card ≤ n →
      ∃ (C : Finset J) (ρ' : J × J → ℝ),
        C.Nonempty ∧ IsMarkovFlow ρ' ∧ (∀ k j, 0 < ρ' (k, j) → k ∈ C ∧ j ∈ C) ∧
        (∀ k ∈ C, 0 < ∑ j, ρ' (k, j)) ∧
        (∀ k ∈ C, ∀ k' ∈ C, ∃ m : ℕ, 0 < m ∧ ∃ p : Fin (m + 1) → J,
          p 0 = k ∧ p (Fin.last m) = k' ∧ ∀ t : Fin m, 0 < ρ' (p t.castSucc, p t.succ)) ∧
        ∑ k, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ∑ j, ρ' (k, j) * r k i j) ≤
          ∑ k, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ∑ j, ρ (k, j) * r k i j) := by
  classical
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro ρ hρ hcard
    obtain ⟨C, hC_ne, hC_sub, hC_closed, hC_min⟩ := exists_min_closed_subset hρ
    have hin_zero := incoming_zero_of_outgoing_closed hρ hC_closed
    have hout_zero : ∀ k ∈ C, ∀ j ∉ C, ρ (k, j) = 0 := fun k hk j hj ↦
      le_antisymm (not_lt.mp fun hpos ↦ hj (hC_closed k hk j hpos)) (hρ.nonneg (k, j))
    let α : ℝ := ∑ k ∈ C, ∑ j ∈ C, ρ (k, j)
    have hα_pos : 0 < α := by
      obtain ⟨k₀, hk₀⟩ := hC_ne
      have hk₀_pos : 0 < ∑ j ∈ C, ρ (k₀, j) := by
        rw [Finset.sum_subset (Finset.subset_univ C) fun j _ hj ↦ hout_zero k₀ hk₀ j hj]
        exact mem_suppRow.mp (hC_sub hk₀)
      exact lt_of_lt_of_le hk₀_pos
        (Finset.single_le_sum (fun k _ ↦ Finset.sum_nonneg fun j _ ↦ hρ.nonneg (k, j)) hk₀)
    have hα_le_one : α ≤ 1 := by
      rw [← hρ.sum_eq_one, Fintype.sum_prod_type]
      exact (Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ C) fun j _ _ ↦ hρ.nonneg (k, j)).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ C)
          fun k _ _ ↦ Finset.sum_nonneg fun j _ ↦ hρ.nonneg (k, j))
    let S := Finset.univ \ C
    have hS_in : ∀ k ∉ S, ∀ j ∈ S, ρ (k, j) = 0 := fun k hk j hj ↦ hout_zero k
      (by by_contra hnc; exact hk (Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, hnc⟩))
      j (Finset.mem_sdiff.mp hj).2
    have hS_out : ∀ k ∈ S, ∀ j ∉ S, ρ (k, j) = 0 := fun k hk j hj ↦ hin_zero k
      (Finset.mem_sdiff.mp hk).2 j
      (by by_contra hnc; exact hj (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hnc⟩))
    have hS_sum : ∑ k ∈ S, ∑ j ∈ S, ρ (k, j) = 1 - α := by
      have htot : ∑ k : J, ∑ j : J, ρ (k, j) = 1 := by rw [← Fintype.sum_prod_type, hρ.sum_eq_one]
      have hsplit : (∑ k : J, ∑ j : J, ρ (k, j)) =
          (∑ k ∈ C, ∑ j : J, ρ (k, j)) + ∑ k ∈ S, ∑ j : J, ρ (k, j) := by
        rw [← Finset.sum_sdiff (Finset.subset_univ C), add_comm]
      have hC_sum : ∑ k ∈ C, ∑ j : J, ρ (k, j) = α := Finset.sum_congr rfl fun k hk ↦
        (Finset.sum_subset (Finset.subset_univ C) fun j _ hj ↦ hout_zero k hk j hj).symm
      have hS_eq : ∑ k ∈ S, ∑ j : J, ρ (k, j) = ∑ k ∈ S, ∑ j ∈ S, ρ (k, j) :=
        Finset.sum_congr rfl fun k hk ↦
          (Finset.sum_subset (Finset.subset_univ S) fun j _ hj ↦ hS_out k hk j hj).symm
      linarith
    rcases eq_or_lt_of_le hα_le_one with hα_one | hα_lt
    · have hS0 : ∑ k ∈ S, ∑ j ∈ S, ρ (k, j) = 0 := by linarith
      have hC_compl_zero : ∀ k ∉ C, ∀ j : J, ρ (k, j) = 0 := fun k hk j ↦ by
        have hkS : k ∈ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, hk⟩
        by_cases hj : j ∈ S
        · have hrow := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
            Finset.sum_nonneg fun _ _ ↦ hρ.nonneg _).mp hS0 k hkS
          exact (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ hρ.nonneg _).mp hrow j hj
        · exact hS_out k hkS j hj
      refine ⟨C, ρ, hC_ne, hρ, fun k j hkj ↦ ?_, fun k hk ↦ mem_suppRow.mp (hC_sub hk),
        stronglyConnected_of_min_closed hC_sub hC_closed hC_min, le_rfl⟩
      by_cases hk : k ∈ C
      · exact ⟨hk, hC_closed k hk j hkj⟩
      · exact False.elim (hkj.ne' (hC_compl_zero k hk j))
    · have h1α_pos : 0 < 1 - α := sub_pos.mpr hα_lt
      let ρ₁ : J × J → ℝ := fun e ↦ if e.1 ∈ C ∧ e.2 ∈ C then ρ e / α else 0
      let ρ₂ : J × J → ℝ := fun e ↦ if e.1 ∈ S ∧ e.2 ∈ S then ρ e / (1 - α) else 0
      have hρ₁ : IsMarkovFlow ρ₁ := isMarkovFlow_restrict_div hρ C hα_pos rfl hin_zero hout_zero
      have hρ₂ : IsMarkovFlow ρ₂ := isMarkovFlow_restrict_div hρ S h1α_pos hS_sum hS_in hS_out
      let obj (σ : J × J → ℝ) : ℝ :=
        ∑ k, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ∑ j, σ (k, j) * r k i j)
      have hobj_eq : obj ρ = α * obj ρ₁ + (1 - α) * obj ρ₂ := by
        have hsplit : obj ρ =
            (∑ k ∈ C, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ∑ j, ρ (k, j) * r k i j)) +
              ∑ k ∈ S, Finset.univ.sup' Finset.univ_nonempty
                (fun i ↦ ∑ j, ρ (k, j) * r k i j) := by
          dsimp only [obj, S]; rw [← Finset.sum_sdiff (Finset.subset_univ C), add_comm]
        rw [hsplit, sum_sup'_restrict_div r ρ C hα_pos hout_zero,
          sum_sup'_restrict_div r ρ S h1α_pos hS_out]
      rcases le_total (obj ρ₁) (obj ρ₂) with h12 | h21
      · refine ⟨C, ρ₁, hC_ne, hρ₁, fun k j hkj ↦ by by_contra hnot; simp [ρ₁, hnot] at hkj,
          fun k hk ↦ ?_, fun k hk k' hk' ↦ ?_, by nlinarith⟩
        · have hsum_eq : ∑ j, ρ₁ (k, j) = (∑ j, ρ (k, j)) / α := by
            rw [Finset.sum_div]; refine Finset.sum_congr rfl fun j _ ↦ ?_
            by_cases hj : j ∈ C <;> [simp [ρ₁, hk, hj]; simp [ρ₁, hj, hout_zero k hk j hj]]
          rw [hsum_eq]; exact div_pos (mem_suppRow.mp (hC_sub hk)) hα_pos
        · obtain ⟨m, hm, p, hp0, hpm, hp_pos⟩ :=
            stronglyConnected_of_min_closed hC_sub hC_closed hC_min k hk k' hk'
          have hp_mem : ∀ i : Fin (m + 1), p i ∈ C := fun i ↦ by
            induction i using Fin.induction with
            | zero => simpa [hp0] using hk
            | succ j ihj => exact hC_closed (p j.castSucc) ihj (p j.succ) (hp_pos j)
          exact ⟨m, hm, p, hp0, hpm, fun t ↦ by
            simp only [ρ₁, hp_mem t.castSucc, hp_mem t.succ, and_self, ↓reduceIte]
            exact div_pos (hp_pos t) hα_pos⟩
      · have hsub2 : suppRow ρ₂ ⊆ suppRow ρ \ C := fun k hk ↦ by
          rw [mem_suppRow] at hk
          by_cases hkS : k ∈ S
          · refine Finset.mem_sdiff.mpr ⟨mem_suppRow.mpr ?_, (Finset.mem_sdiff.mp hkS).2⟩
            by_contra hle0; push Not at hle0
            have hz : ∑ j, ρ (k, j) = 0 :=
              le_antisymm hle0 (Finset.sum_nonneg fun j _ ↦ hρ.nonneg _)
            have h0 : ∑ j, ρ₂ (k, j) = 0 := Finset.sum_eq_zero fun j _ ↦ by
              simp [ρ₂, (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ hρ.nonneg _).mp hz j
                (Finset.mem_univ j)]
            linarith
          · exact False.elim (hk.ne' (Finset.sum_eq_zero fun j _ ↦ by simp [ρ₂, hkS]))
        have hlt_n : (suppRow ρ₂).card < n := lt_of_lt_of_le
          (lt_of_le_of_lt (Finset.card_le_card hsub2)
            (Finset.card_lt_card (Finset.sdiff_ssubset hC_sub hC_ne))) hcard
        obtain ⟨C', ρ', hC', hρ', hsupp', hpos', hconn', hle'⟩ :=
          ih (suppRow ρ₂).card hlt_n hρ₂ le_rfl
        exact ⟨C', ρ', hC', hρ', hsupp', hpos', hconn', hle'.trans (by nlinarith)⟩

/-- **Strongly connected circulation component decomposition**: any Markov circulation flow $\rho$
admits a Markov sub-circulation $\rho'$ supported on a nonempty strongly connected component $C$
that does not increase the row-wise supremum objective $\sum_k \sup_{i \in I} \sum_j \rho(k, j)
r(k, i, j)$. -/
theorem exists_stronglyConnected_isMarkovFlow_le {J I : Type*} [Fintype J] [Fintype I] [Nonempty I]
    (r : J → I → J → ℝ) {ρ : J × J → ℝ} (hρ : IsMarkovFlow ρ) :
    ∃ (C : Finset J) (ρ' : J × J → ℝ),
      C.Nonempty ∧ IsMarkovFlow ρ' ∧ (∀ k j, 0 < ρ' (k, j) → k ∈ C ∧ j ∈ C) ∧
      (∀ k ∈ C, 0 < ∑ j, ρ' (k, j)) ∧
      (∀ k ∈ C, ∀ k' ∈ C, ∃ n : ℕ, 0 < n ∧ ∃ p : Fin (n + 1) → J,
        p 0 = k ∧ p (Fin.last n) = k' ∧ ∀ t : Fin n, 0 < ρ' (p t.castSucc, p t.succ)) ∧
      ∑ k, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ∑ j, ρ' (k, j) * r k i j) ≤
        ∑ k, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ∑ j, ρ (k, j) * r k i j) :=
  exists_stronglyConnected_aux r (suppRow ρ).card hρ le_rfl

end StronglyConnectedDecomposition

/-! ### 4. Induced Irreducible Markov Kernel & Occupation Convergence -/

section FlowMarkovKernel

open MeasureTheory Filter TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

/-- Row-normalized transition `PMF` induced by a Markov circulation flow `ρ` on a component `C`:
inside `C`, transitions follow `ρ (k, j) / ∑ j', ρ (k, j')`; outside `C`, transitions reset
uniformly into `C`. -/
noncomputable def flowTransitionPMF {J : Type*} [Fintype J] [DecidableEq J] (ρ : J × J → ℝ)
    (C : Finset J) (hC : C.Nonempty) (hρ : IsMarkovFlow ρ) (hpos : ∀ k ∈ C, 0 < ∑ j, ρ (k, j))
    (k : J) : PMF J :=
  if hk : k ∈ C then
    PMF.ofFintype (fun j ↦ ENNReal.ofReal (ρ (k, j) / ∑ j', ρ (k, j'))) (by
      rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ div_nonneg (hρ.nonneg (k, j)) (hpos k hk).le,
        ← Finset.sum_div, div_self (hpos k hk).ne', ENNReal.ofReal_one])
  else
    PMF.ofFinset (fun j ↦ if j ∈ C then (C.card : ℝ≥0∞)⁻¹ else 0) C
      (by
        rw [Finset.sum_congr rfl fun j hj ↦ ite_eq_left hj, Finset.sum_const, nsmul_eq_mul]
        exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hC.card_pos.ne')
          (ENNReal.natCast_ne_top C.card))
      (fun j hj ↦ ite_eq_right hj)

/-- Evaluation of `flowTransitionPMF` from a state `k ∈ C`. -/
@[simp]
lemma flowTransitionPMF_apply_of_mem {J : Type*} [Fintype J] [DecidableEq J] (ρ : J × J → ℝ)
    (C : Finset J) (hC : C.Nonempty) (hρ : IsMarkovFlow ρ) (hpos : ∀ k ∈ C, 0 < ∑ j, ρ (k, j))
    {k : J} (hk : k ∈ C) (j : J) :
    flowTransitionPMF ρ C hC hρ hpos k j = ENNReal.ofReal (ρ (k, j) / ∑ j', ρ (k, j')) := by
  simp [flowTransitionPMF, hk]

/-- Evaluation of `flowTransitionPMF` from a state `k ∉ C`. -/
@[simp]
lemma flowTransitionPMF_apply_of_notMem {J : Type*} [Fintype J] [DecidableEq J] (ρ : J × J → ℝ)
    (C : Finset J) (hC : C.Nonempty) (hρ : IsMarkovFlow ρ) (hpos : ∀ k ∈ C, 0 < ∑ j, ρ (k, j))
    {k : J} (hk : k ∉ C) (j : J) :
    flowTransitionPMF ρ C hC hρ hpos k j = if j ∈ C then (C.card : ℝ≥0∞)⁻¹ else 0 := by
  simp [flowTransitionPMF, hk]

/-- Discrete-state Markov transition kernel induced by `flowTransitionPMF`. -/
noncomputable def flowTransitionKernel {J : Type*} [Fintype J] [DecidableEq J]
    [MeasurableSpace J] [DiscreteMeasurableSpace J] (ρ : J × J → ℝ) (C : Finset J)
    (hC : C.Nonempty) (hρ : IsMarkovFlow ρ) (hpos : ∀ k ∈ C, 0 < ∑ j, ρ (k, j)) : Kernel J J :=
  Kernel.ofPMF (flowTransitionPMF ρ C hC hρ hpos)

/-- Unfolding formula for `ProbabilityTheory.flowTransitionKernel`. -/
lemma flowTransitionKernel_def {J : Type*} [Fintype J] [DecidableEq J]
    [MeasurableSpace J] [DiscreteMeasurableSpace J] (ρ : J × J → ℝ) (C : Finset J)
    (hC : C.Nonempty) (hρ : IsMarkovFlow ρ) (hpos : ∀ k ∈ C, 0 < ∑ j, ρ (k, j)) :
    flowTransitionKernel ρ C hC hρ hpos = Kernel.ofPMF (flowTransitionPMF ρ C hC hρ hpos) := rfl

/-- `flowTransitionKernel` is a Markov kernel. -/
instance instIsMarkovKernelFlowTransitionKernel {J : Type*} [Fintype J] [DecidableEq J]
    [MeasurableSpace J] [DiscreteMeasurableSpace J] (ρ : J × J → ℝ) (C : Finset J)
    (hC : C.Nonempty) (hρ : IsMarkovFlow ρ) (hpos : ∀ k ∈ C, 0 < ∑ j, ρ (k, j)) :
    IsMarkovKernel (flowTransitionKernel ρ C hC hρ hpos) :=
  inferInstanceAs (IsMarkovKernel (Kernel.ofPMF _))

/-- Singleton transition mass of `flowTransitionKernel`. -/
@[simp]
lemma flowTransitionKernel_apply_singleton {J : Type*} [Fintype J] [DecidableEq J]
    [MeasurableSpace J] [DiscreteMeasurableSpace J] (ρ : J × J → ℝ) (C : Finset J)
    (hC : C.Nonempty) (hρ : IsMarkovFlow ρ) (hpos : ∀ k ∈ C, 0 < ∑ j, ρ (k, j)) (k j : J) :
    flowTransitionKernel ρ C hC hρ hpos k {j} = flowTransitionPMF ρ C hC hρ hpos k j :=
  Kernel.ofPMF_apply_singleton _ k j

private lemma finset_sum_measure_apply {J : Type*} [MeasurableSpace J] (s : Finset J)
    (μ : J → Measure J) (A : Set J) : (∑ x ∈ s, μ x) A = ∑ x ∈ s, μ x A := by
  induction s using Finset.cons_induction <;> simp [*]

private lemma sum_dirac_apply_singleton {J : Type*} [Fintype J]
    [MeasurableSpace J] [DiscreteMeasurableSpace J] (w : J → ℝ≥0∞) (k : J) :
    (∑ x : J, w x • Measure.dirac x) {k} = w k := by
  classical
  rw [finset_sum_measure_apply]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton _)]
  exact (Finset.sum_eq_single k (fun x _ hxk ↦ by simp [Ne.symm hxk])
    (fun hk ↦ absurd (Finset.mem_univ k) hk)).trans (by simp)

/-- The marginal row measure `∑ k, ENNReal.ofReal (∑ j, ρ (k, j)) • Measure.dirac k` associated
to any Markov circulation flow `ρ` is a probability measure. -/
theorem isProbabilityMeasure_sum_dirac_of_isMarkovFlow {J : Type*} [Fintype J]
    [MeasurableSpace J] {ρ : J × J → ℝ} (hρ : IsMarkovFlow ρ) :
    IsProbabilityMeasure (∑ k : J, ENNReal.ofReal (∑ j, ρ (k, j)) • Measure.dirac k) := by
  refine ⟨?_⟩
  rw [finset_sum_measure_apply]; simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ Finset.sum_nonneg fun j _ ↦ hρ.nonneg (k, j),
    ← Fintype.sum_prod_type, hρ.sum_eq_one, ENNReal.ofReal_one]

/-- Invariance of the row marginal measure `∑ k, ENNReal.ofReal (∑ j, ρ (k, j)) • Measure.dirac k`
under the induced transition kernel `flowTransitionKernel`. -/
theorem invariant_flowTransitionKernel {J : Type*} [Fintype J] [DecidableEq J]
    [MeasurableSpace J] [DiscreteMeasurableSpace J] {ρ : J × J → ℝ} {C : Finset J}
    (hC : C.Nonempty) (hρ : IsMarkovFlow ρ) (hpos : ∀ k ∈ C, 0 < ∑ j, ρ (k, j))
    (hsupp : ∀ k j, 0 < ρ (k, j) → k ∈ C ∧ j ∈ C) :
    (flowTransitionKernel ρ C hC hρ hpos).Invariant
      (∑ k : J, ENNReal.ofReal (∑ j, ρ (k, j)) • Measure.dirac k) := by
  let π : Measure J := ∑ k : J, ENNReal.ofReal (∑ j, ρ (k, j)) • Measure.dirac k
  have hprob : IsProbabilityMeasure π := isProbabilityMeasure_sum_dirac_of_isMarkovFlow hρ
  rw [Kernel.invariant_iff_vecMul]; funext j; apply NNReal.coe_injective
  have hvec : ((Matrix.vecMul (fun a : J ↦ (π {a}).toNNReal)
      (flowTransitionKernel ρ C hC hρ hpos).toMatrix j : ℝ≥0) : ℝ) =
      ∑ k : J, ((π {k}).toNNReal : ℝ) *
        ((flowTransitionKernel ρ C hC hρ hpos).toMatrix k j : ℝ) := by
    simp only [Matrix.vecMul, dotProduct, NNReal.coe_sum, NNReal.coe_mul]
  have hμ_real : ∀ x : J, ((π {x}).toNNReal : ℝ) = ∑ j', ρ (x, j') := fun x ↦ by
    change (π {x}).toReal = _
    rw [sum_dirac_apply_singleton, ENNReal.toReal_ofReal
      (Finset.sum_nonneg fun j' _ ↦ hρ.nonneg (x, j'))]
  have hterm : ∀ k : J, ((π {k}).toNNReal : ℝ) *
      ((flowTransitionKernel ρ C hC hρ hpos).toMatrix k j : ℝ) = ρ (k, j) := fun k ↦ by
    rw [hμ_real k]
    by_cases hk : k ∈ C
    · have hK : ((flowTransitionKernel ρ C hC hρ hpos).toMatrix k j : ℝ) =
          ρ (k, j) / ∑ j', ρ (k, j') := by
        rw [Kernel.toMatrix_apply]
        change (flowTransitionKernel ρ C hC hρ hpos k {j}).toReal = _
        rw [flowTransitionKernel_apply_singleton, flowTransitionPMF_apply_of_mem _ _ _ _ _ hk,
          ENNReal.toReal_ofReal (div_nonneg (hρ.nonneg (k, j)) (hpos k hk).le)]
      rw [hK, mul_div_cancel₀ _ (hpos k hk).ne']
    · have hrow0 : ∀ j', ρ (k, j') = 0 := fun j' ↦
        le_antisymm (not_lt.mp fun hlt ↦ hk (hsupp k j' hlt).1) (hρ.nonneg (k, j'))
      rw [Finset.sum_eq_zero (fun j' _ ↦ hrow0 j'), zero_mul, hrow0 j]
  rw [hvec, Finset.sum_congr rfl (fun k _ ↦ hterm k), hμ_real j]; exact hρ.flow_eq j

private lemma pow_apply_singleton_pos_of_walk {S : Type*} [MeasurableSpace S]
    (κ : Kernel S S) {n : ℕ} (p : Fin (n + 1) → S)
    (hp : ∀ t : Fin n, 0 < κ (p t.castSucc) {p t.succ}) :
    0 < (κ ^ n) (p 0) {p (Fin.last n)} := by
  induction n with
  | zero => rw [show (κ ^ 0 : Kernel S S) = Kernel.id from rfl, Kernel.id_apply]; simp
  | succ n ih =>
    have ih' := ih (fun i : Fin (n + 1) ↦ p i.castSucc) fun t ↦ hp t.castSucc
    have hlast : 0 < (κ ^ 1) (p (Fin.last n).castSucc) {p (Fin.last (n + 1))} := by
      simpa using hp (Fin.last n)
    exact Kernel.pow_add_apply_pos ih' hlast

private lemma flowTransitionKernel_mem_of_reaches {J : Type*} [Fintype J] [DecidableEq J]
    [MeasurableSpace J] [DiscreteMeasurableSpace J] {ρ : J × J → ℝ} {C : Finset J}
    (hC : C.Nonempty) (hρ : IsMarkovFlow ρ) (hpos : ∀ k ∈ C, 0 < ∑ j, ρ (k, j))
    (hsupp : ∀ k j, 0 < ρ (k, j) → k ∈ C ∧ j ∈ C) {x y : J} (hx : x ∈ C)
    (hxy : (flowTransitionKernel ρ C hC hρ hpos).Reaches x y) : y ∈ C := by
  let κ := flowTransitionKernel ρ C hC hρ hpos
  obtain ⟨n, hn⟩ := (Kernel.reaches_def x y).mp hxy
  suffices key : ∀ n x, x ∈ C → 0 < (κ ^ n) x {y} → y ∈ C from key n x hx hn
  intro n x hx hn
  induction n generalizing x with
  | zero =>
    rw [show (κ ^ 0 : Kernel J J) = Kernel.id from rfl, Kernel.id_apply,
      Measure.dirac_apply' _ (measurableSet_singleton _)] at hn
    by_cases hyx : y = x <;> [exact hyx ▸ hx; simp [hyx] at hn]
  | succ n ih =>
    rw [add_comm n 1, Kernel.pow_add_apply_singleton, pow_one, tsum_fintype,
      Finset.sum_pos_iff] at hn
    obtain ⟨z, _, hz⟩ := hn
    have hz1 : 0 < κ x {z} := pos_iff_ne_zero.mpr (left_ne_zero_of_mul (pos_iff_ne_zero.mp hz))
    have hz2 : 0 < (κ ^ n) z {y} :=
      pos_iff_ne_zero.mpr (right_ne_zero_of_mul (pos_iff_ne_zero.mp hz))
    have hzC : z ∈ C := by
      dsimp only [κ] at hz1
      rw [flowTransitionKernel_apply_singleton, flowTransitionPMF_apply_of_mem _ _ _ _ _ hx,
        ENNReal.ofReal_pos] at hz1
      exact (hsupp x z (pos_of_mul_pos_left hz1 (inv_nonneg.mpr (hpos x hx).le))).2
    exact ih z hzC hz2

/-- **Occupation-frequency convergence**: for a strongly connected Markov circulation flow `(C, ρ)`,
starting from any initial state `s₀ : J`, the empirical positive-time visit frequency to every state
`k : J` converges almost surely to its marginal flow weight `∑ j, ρ (k, j)`. -/
theorem ae_tendsto_visitCount_div_flowTransitionKernel {J : Type*} [Fintype J] [DecidableEq J]
    [MeasurableSpace J] [DiscreteMeasurableSpace J] {ρ : J × J → ℝ} {C : Finset J}
    (hC : C.Nonempty) (hρ : IsMarkovFlow ρ) (hpos : ∀ k ∈ C, 0 < ∑ j, ρ (k, j))
    (hsupp : ∀ k j, 0 < ρ (k, j) → k ∈ C ∧ j ∈ C)
    (hconn : ∀ k ∈ C, ∀ k' ∈ C, ∃ n : ℕ, 0 < n ∧ ∃ p : Fin (n + 1) → J,
      p 0 = k ∧ p (Fin.last n) = k' ∧ ∀ t : Fin n, 0 < ρ (p t.castSucc, p t.succ))
    (s₀ k : J) :
    ∀ᵐ ω ∂markovChainLaw (Measure.dirac s₀) (flowTransitionKernel ρ C hC hρ hpos),
      Tendsto (fun n : ℕ ↦ (visitCount (fun t ↦ ω (t + 1)) k n : ℝ) / n) atTop
        (𝓝 (∑ j, ρ (k, j))) := by
  let κ := flowTransitionKernel ρ C hC hρ hpos
  let π : Measure J := ∑ x : J, ENNReal.ofReal (∑ j, ρ (x, j)) • Measure.dirac x
  have hprob : IsProbabilityMeasure π := isProbabilityMeasure_sum_dirac_of_isMarkovFlow hρ
  have hinv : κ.Invariant π := invariant_flowTransitionKernel hC hρ hpos hsupp
  by_cases hk : k ∈ C
  · have hreach : ∀ x : J, ∃ n, 0 < (κ ^ n) x {k} := fun x ↦ by
      by_cases hx : x ∈ C
      · obtain ⟨n, _, p, hp0, hpn, hp_pos⟩ := hconn x hx k hk
        refine ⟨n, ?_⟩
        simpa [hp0, hpn] using pow_apply_singleton_pos_of_walk κ p fun t ↦ by
          have hmem : p t.castSucc ∈ C := (hsupp _ _ (hp_pos t)).1
          dsimp only [κ]; rw [flowTransitionKernel_apply_singleton,
            flowTransitionPMF_apply_of_mem _ _ _ _ _ hmem, ENNReal.ofReal_pos]
          exact div_pos (hp_pos t) (hpos _ hmem)
      · refine ⟨1, ?_⟩; rw [pow_one]; dsimp only [κ]
        rw [flowTransitionKernel_apply_singleton,
          flowTransitionPMF_apply_of_notMem _ _ _ _ _ hx, ite_eq_left hk, ENNReal.inv_pos]
        exact ENNReal.natCast_ne_top C.card
    have hhit_pi : ∀ᵐ ω ∂markovChainLaw π κ, hittingAfter (fun t ω ↦ ω t) {k} 0 ω ≠ ⊤ :=
      κ.ae_hittingAfter_ne_top_of_finite (measurableSet_singleton k) hreach π
    have hm_hit : MeasurableSet {ω : ℕ → J | hittingAfter (fun t ω ↦ ω t) {k} 0 ω ≠ ⊤} := by
      convert MeasurableSet.iUnion fun n : ℕ ↦
        (measurableSet_singleton k).preimage (measurable_pi_apply n) using 1
      ext ω; simp [hittingAfter_eq_top_iff]
    have hprob_hit : (markovChainLaw π κ).real
        {ω : ℕ → J | hittingAfter (fun t ω ↦ ω t) {k} 0 ω ≠ ⊤} = 1 := by
      simp [Measure.real, (prob_compl_eq_zero_iff hm_hit).mp (ae_iff.mp hhit_pi)]
    have hint_eq : ∀ n ≥ 1, (∫ ω, (visitCount (fun t ↦ ω (t + 1)) k n : ℝ) / n
        ∂markovChainLaw π κ) = ∑ j, ρ (k, j) := fun n hn ↦ by
      rw [integral_div, integral_visitCount (fun i (ω : ℕ → J) ↦ ω (i + 1))
        (fun i ↦ measurable_pi_apply (i + 1)) k n]
      have hterm : ∀ i ∈ Finset.range n,
          (markovChainLaw π κ).real {ω | ω (i + 1) = k} = ∑ j, ρ (k, j) := fun i _ ↦ by
        rw [Measure.real, Measure.markovChainLaw_setOf_apply_eq_comp, hinv.pow_comp (i + 1),
          sum_dirac_apply_singleton, ENNReal.toReal_ofReal
            (Finset.sum_nonneg fun j _ ↦ hρ.nonneg (k, j))]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn))
    have htend1 : Tendsto (fun n : ℕ ↦ ∫ ω, (visitCount (fun t ↦ ω (t + 1)) k n : ℝ) / n
        ∂markovChainLaw π κ) atTop (𝓝 (∑ j, ρ (k, j))) :=
      tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ (hint_eq n hn).symm⟩)
    have htend2 := Measure.tendsto_integral_visitCount_div_markovChainLaw π κ k
    rw [hprob_hit, one_mul] at htend2
    have hmean : (κ.meanReturnTime k)⁻¹.toReal = ∑ j, ρ (k, j) :=
      tendsto_nhds_unique htend2 htend1
    filter_upwards [Measure.ae_tendsto_visitCount_div_markovChainLaw (Measure.dirac s₀) κ k,
      κ.ae_hittingAfter_ne_top_of_finite (measurableSet_singleton k) hreach (Measure.dirac s₀)]
      with ω hω hhit
    rwa [ite_eq_left hhit, hmean] at hω
  · have hsum0 : ∑ j, ρ (k, j) = 0 := Finset.sum_eq_zero fun j _ ↦
      le_antisymm (not_lt.mp fun hlt ↦ hk (hsupp k j hlt).1) (hρ.nonneg (k, j))
    have h1_mem : ∀ᵐ ω ∂markovChainLaw (Measure.dirac s₀) κ, ω 1 ∈ C := by
      refine ae_iff.mpr ?_
      have hset : {ω : ℕ → J | ω 1 ∉ C} = ⋃ j ∈ Finset.univ \ C, {ω : ℕ → J | ω 1 = j} := by
        ext ω; simp [Set.mem_ofPred_eq]
      rw [hset, measure_biUnion_finset]
      · refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hjC : j ∉ C := (Finset.mem_sdiff.mp hj).2
        rw [Measure.markovChainLaw_setOf_apply_eq_comp, pow_one, Measure.dirac_bind κ.measurable]
        dsimp only [κ]; rw [flowTransitionKernel_apply_singleton]
        by_cases hs : s₀ ∈ C
        · rw [flowTransitionPMF_apply_of_mem _ _ _ _ _ hs]
          simp [le_antisymm (not_lt.mp fun hlt ↦ hjC (hsupp s₀ j hlt).2) (hρ.nonneg (s₀, j))]
        · rw [flowTransitionPMF_apply_of_notMem _ _ _ _ _ hs, ite_eq_right hjC]
      · exact fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.symm.trans h2)
      · exact fun j _ ↦ (measurableSet_singleton j).preimage (measurable_pi_apply 1)
    filter_upwards [h1_mem, κ.ae_forall_reaches (Measure.dirac s₀)] with ω hω1 hreach
    have hne : ∀ t : ℕ, ω (t + 1) ≠ k := fun t ht ↦ hk (ht ▸
      flowTransitionKernel_mem_of_reaches hC hρ hpos hsupp hω1 (hreach 1 (t + 1) (by omega)))
    have hvc (n : ℕ) : visitCount (fun t ↦ ω (t + 1)) k n = 0 :=
      visitCount_eq_zero_of_forall_ne fun t _ ↦ hne t
    simp only [hvc, Nat.cast_zero, zero_div, hsum0]; exact tendsto_const_nhds

end FlowMarkovKernel

/-! ### 5. Non-vacuity and sharpness witnesses -/

section Witnesses

open Finset

/-- Non-vacuity witness for `IsMarkovFlow` on `Fin 2`: the uniform 2-cycle circulation assigning
weight `1 / 2` to `(0, 1)` and `(1, 0)`. -/
theorem exists_nontrivial_isMarkovFlow :
    ∃ ρ : Fin 2 × Fin 2 → ℝ, IsMarkovFlow ρ ∧ ρ (0, 1) ≠ 0 ∧ ρ (1, 0) ≠ 0 := by
  let p : Fin 3 → Fin 2 := ![0, 1, 0]
  have hp : p 0 = p (Fin.last 2) := rfl
  refine ⟨cycleFlow p, isMarkovFlow_cycle Nat.zero_lt_two hp, ?_, ?_⟩ <;>
    norm_num [cycleFlow_apply, Fin.sum_univ_two, p]

/-- Sharpness witness showing that flow conservation is non-redundant: the unit edge mass on
`(0, 1)` in `Fin 2` is nonnegative and sums to `1`, yet is not a Markov flow. -/
theorem exists_not_isMarkovFlow :
    ∃ ρ : Fin 2 × Fin 2 → ℝ, (∀ p, 0 ≤ ρ p) ∧ (∑ p, ρ p = 1) ∧ ¬ IsMarkovFlow ρ := by
  let ρ : Fin 2 × Fin 2 → ℝ := fun p ↦ if p = (0, 1) then 1 else 0
  refine ⟨ρ, fun p ↦ by dsimp [ρ]; split_ifs <;> norm_num, by simp [ρ], fun h ↦ ?_⟩
  have hflow := h.flow_eq 0; simp [ρ] at hflow

/-- Nontrivial potential witness on `Fin 2`: a cost matrix `c` with a negative entry `c 0 1 = -1`
that remains nonnegative against all Markov flows and therefore admits a feasible potential `w`. -/
theorem exists_nontrivial_potential_witness :
    ∃ c : Fin 2 → Fin 2 → ℝ, (∃ k j, c k j < 0) ∧
      (∀ ρ : Fin 2 × Fin 2 → ℝ, IsMarkovFlow ρ → 0 ≤ ∑ k, ∑ j, ρ (k, j) * c k j) ∧
      (∃ w : Fin 2 → ℝ, ∀ k j, w k - w j ≤ c k j) := by
  let c : Fin 2 → Fin 2 → ℝ := fun k j ↦
    if k = 0 ∧ j = 1 then -1 else if k = 1 ∧ j = 0 then 2 else 0
  have hnn : ∀ ρ : Fin 2 × Fin 2 → ℝ, IsMarkovFlow ρ → 0 ≤ ∑ k, ∑ j, ρ (k, j) * c k j := by
    intro ρ hρ
    have hflow := hρ.flow_eq 0
    simp only [Fin.sum_univ_two] at hflow
    have h01 : ρ (1, 0) = ρ (0, 1) := by linarith
    simp only [Fin.sum_univ_two, c]; norm_num [h01]; linarith [hρ.nonneg (0, 1)]
  exact ⟨c, ⟨0, 1, by simp [c]⟩, hnn, exists_potential_le_of_forall_isMarkovFlow_nonneg c hnn⟩

end Witnesses

end ProbabilityTheory
