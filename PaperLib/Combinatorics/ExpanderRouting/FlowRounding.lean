module

public import PaperLib.Combinatorics.ExpanderRouting.Basic
public import Mathlib.Combinatorics.SimpleGraph.Walk.Counting

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Soft-Max Multicommodity Flow Duality and Raghavan--Thompson Integral Rounding

This module develops fractional simple-path multicommodity flows, smooth soft-max potential
minimization, and exponential-moment randomized integral rounding on canonical finite
`SimpleGraph V` carriers:

1. **Fractional simple-path multicommodity flows**: defines `SimpleGraph.fractionalEdgeLoad` and
   `SimpleGraph.IsUnitPathFlow` for arbitrary finite commodity families `(src i, dst i)` (`i : ι`)
   routed over simple paths `G.Path (src i) (dst i)`, together with the walk-edge weight accounting
   identity `(p.edges.map w).sum = ∑ e ∈ G.edgeFinset, w e * (p.edges.count e : ℝ)`.
2. **Soft-max minimax flow duality**: defines `SimpleGraph.softMaxFlowPotential`
   (`Φ(F) = ∑ e ∈ G.edgeFinset, exp ((log (2 * #G.edgeFinset) / γ) * fractionalEdgeLoad F e)`),
   proves `SimpleGraph.fractionalEdgeLoad_le_two_mul_of_isMinOn_softMaxFlowPotential` showing that
   when `0 < #G.edgeFinset` **every** global minimizer of `softMaxFlowPotential G γ` over
   `{F | IsUnitPathFlow F}` satisfies `fractionalEdgeLoad Fstar e ≤ 2 * γ` on all
   `e ∈ G.edgeFinset`, and deduces `SimpleGraph.exists_isUnitPathFlow_fractionalEdgeLoad_le` for all
   finite graphs (including `G.edgeFinset = ∅`) without external linear-programming machinery.
3. **Raghavan--Thompson exponential-moment integral rounding**: proves
   `SimpleGraph.exists_paths_edgeLoad_le_of_isUnitPathFlow` via independent product-measure
   rounding and the `exp(X_e)` moment generating function on `{0, 1}` simple-path edge indicators,
   yielding deterministic simple paths of maximum edge load at most `2 * B + 2 * log |V|`, and
   combines both stages in `SimpleGraph.exists_paths_edgeLoad_le_of_dual_weight_bound` to obtain
   integral simple paths of maximum edge load at most `4 * γ + 2 * log |V|`.

## Main declarations

- **Fractional simple-path flows and walk-edge accounting**:
  `SimpleGraph.fractionalEdgeLoad`, `SimpleGraph.fractionalEdgeLoad_def`,
  `SimpleGraph.fractionalEdgeLoad_nonneg`, `SimpleGraph.IsUnitPathFlow`,
  `SimpleGraph.isUnitPathFlow_def`, `SimpleGraph.isUnitPathFlow_iff`,
  `SimpleGraph.sum_map_edges_eq_sum_edgeFinset_count`.
- **Soft-max minimax multicommodity flow**:
  `SimpleGraph.softMaxFlowPotential`, `SimpleGraph.softMaxFlowPotential_def`,
  `SimpleGraph.fractionalEdgeLoad_le_two_mul_of_isMinOn_softMaxFlowPotential`,
  `SimpleGraph.exists_isUnitPathFlow_fractionalEdgeLoad_le`.
- **Raghavan--Thompson exponential-moment integral rounding**:
  `SimpleGraph.exists_paths_edgeLoad_le_of_isUnitPathFlow`,
  `SimpleGraph.exists_paths_edgeLoad_le_of_dual_weight_bound`.
-/

@[expose] public section

open Finset
open scoped BigOperators

namespace SimpleGraph

/-! ### 1. Fractional Simple-Path Flows and Soft-Max Minimax Duality -/

section SoftMaxFlowDuality

/-- The fractional load placed on an undirected pair `e : Sym2 V` by a path-indexed flow
`F : ∀ i : ι, G.Path (src i) (dst i) → ℝ`, summing `F i P` weighted by the multiplicity of `e` in
`P.1.edges` across all commodities `i : ι` and simple paths `P`. -/
noncomputable def fractionalEdgeLoad {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
    {G : SimpleGraph V} [DecidableRel G.Adj] {src dst : ι → V}
    (F : ∀ i : ι, G.Path (src i) (dst i) → ℝ) (e : Sym2 V) : ℝ :=
  ∑ i : ι, ∑ P : G.Path (src i) (dst i), F i P * (P.1.edges.count e : ℝ)

/-- Definitional expansion of `SimpleGraph.fractionalEdgeLoad`. -/
theorem fractionalEdgeLoad_def {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
    {G : SimpleGraph V} [DecidableRel G.Adj] {src dst : ι → V}
    (F : ∀ i : ι, G.Path (src i) (dst i) → ℝ) (e : Sym2 V) :
    fractionalEdgeLoad F e =
      ∑ i : ι, ∑ P : G.Path (src i) (dst i), F i P * (P.1.edges.count e : ℝ) :=
  rfl

/-- Nonnegative path weights induce nonnegative fractional edge loads on every `e : Sym2 V`. -/
theorem fractionalEdgeLoad_nonneg {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
    {G : SimpleGraph V} [DecidableRel G.Adj] {src dst : ι → V}
    {F : ∀ i : ι, G.Path (src i) (dst i) → ℝ} (hF : ∀ i P, 0 ≤ F i P) (e : Sym2 V) :
    0 ≤ fractionalEdgeLoad F e :=
  Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun P _ ↦
    mul_nonneg (hF i P) (Nat.cast_nonneg _)

/-- A path-indexed flow `F : ∀ i : ι, G.Path (src i) (dst i) → ℝ` is a *unit fractional
simple-path flow* if every path weight is nonnegative and each commodity `i : ι` routes total
weight `1` across simple paths from `src i` to `dst i`. -/
def IsUnitPathFlow {V ι : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {src dst : ι → V}
    (F : ∀ i : ι, G.Path (src i) (dst i) → ℝ) : Prop :=
  (∀ i P, 0 ≤ F i P) ∧ ∀ i, ∑ P : G.Path (src i) (dst i), F i P = 1

/-- Definitional expansion of `SimpleGraph.IsUnitPathFlow`. -/
theorem isUnitPathFlow_def {V ι : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {src dst : ι → V}
    (F : ∀ i : ι, G.Path (src i) (dst i) → ℝ) :
    IsUnitPathFlow F =
      ((∀ i P, 0 ≤ F i P) ∧ ∀ i, ∑ P : G.Path (src i) (dst i), F i P = 1) :=
  rfl

/-- Logical characterization of `SimpleGraph.IsUnitPathFlow`. -/
@[simp, grind =]
theorem isUnitPathFlow_iff {V ι : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {src dst : ι → V}
    {F : ∀ i : ι, G.Path (src i) (dst i) → ℝ} :
    IsUnitPathFlow F ↔
      (∀ i P, 0 ≤ F i P) ∧ ∀ i, ∑ P : G.Path (src i) (dst i), F i P = 1 :=
  Iff.rfl

/-- The sum of an edge-weight function `w : Sym2 V → ℝ` along the edge list of any walk `p` in `G`
equals the sum over `e ∈ G.edgeFinset` of `w e` times the multiplicity of `e` in `p.edges`. -/
theorem sum_map_edges_eq_sum_edgeFinset_count {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} (p : G.Walk u v) (w : Sym2 V → ℝ) :
    (p.edges.map w).sum = ∑ e ∈ G.edgeFinset, w e * (p.edges.count e : ℝ) := by
  induction p with
  | nil => simp
  | @cons a b c hadj q ih =>
    have hmem : s(a, b) ∈ G.edgeFinset := G.mem_edgeFinset.mpr hadj
    have hstep : ∀ e ∈ G.edgeFinset,
        w e * (((s(a, b) :: q.edges).count e : ℕ) : ℝ) =
          (if e = s(a, b) then w s(a, b) else 0) + w e * (q.edges.count e : ℝ) := fun e _ ↦ by
      by_cases he : e = s(a, b)
      · subst he
        rw [List.count_cons_self]
        simp only [↓reduceIte]
        push_cast
        ring
      · rw [List.count_cons_of_ne (Ne.symm he)]
        simp [he]
    rw [Walk.edges_cons, List.map_cons, List.sum_cons, ih, Finset.sum_congr rfl hstep,
      Finset.sum_add_distrib, Finset.sum_ite_eq' G.edgeFinset s(a, b) fun _ ↦ w s(a, b),
      ite_eq_left_iff.mpr fun h ↦ (h hmem).elim]

private lemma sum_edgeFinset_mul_fractionalEdgeLoad {V ι : Type*} [Fintype V] [DecidableEq V]
    [Fintype ι] {G : SimpleGraph V} [DecidableRel G.Adj] {src dst : ι → V} (w : Sym2 V → ℝ)
    (F : ∀ i : ι, G.Path (src i) (dst i) → ℝ) :
    ∑ e ∈ G.edgeFinset, w e * fractionalEdgeLoad F e =
      ∑ i : ι, ∑ P : G.Path (src i) (dst i), F i P * (P.1.edges.map w).sum := by
  calc
    ∑ e ∈ G.edgeFinset, w e * fractionalEdgeLoad F e
      = ∑ e ∈ G.edgeFinset, ∑ i : ι, ∑ P : G.Path (src i) (dst i),
          F i P * (w e * (P.1.edges.count e : ℝ)) :=
        Finset.sum_congr rfl fun e _ ↦ by
          rw [fractionalEdgeLoad_def, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun P _ ↦ by ring
    _ = ∑ i : ι, ∑ P : G.Path (src i) (dst i),
          ∑ e ∈ G.edgeFinset, F i P * (w e * (P.1.edges.count e : ℝ)) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    _ = ∑ i : ι, ∑ P : G.Path (src i) (dst i), F i P * (P.1.edges.map w).sum :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun P _ ↦ by
          rw [← Finset.mul_sum, ← sum_map_edges_eq_sum_edgeFinset_count]

private lemma continuous_finsetSum_real {X α : Type*} [TopologicalSpace X] (s : Finset α)
    (f : α → X → ℝ) (hf : ∀ a ∈ s, Continuous (f a)) :
    Continuous (fun x ↦ ∑ a ∈ s, f a x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- Smooth soft-max potential
`Φ(F) = ∑ e ∈ G.edgeFinset, exp ((log (2 * #G.edgeFinset) / γ) * fractionalEdgeLoad F e)`
associated to a finite simple graph `G`, dual load parameter `γ`, and path-indexed flow `F`. -/
noncomputable def softMaxFlowPotential {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
    (G : SimpleGraph V) [DecidableRel G.Adj] {src dst : ι → V} (γ : ℝ)
    (F : ∀ i : ι, G.Path (src i) (dst i) → ℝ) : ℝ :=
  ∑ e ∈ G.edgeFinset,
    Real.exp ((Real.log (2 * (#G.edgeFinset : ℝ)) / γ) * fractionalEdgeLoad F e)

/-- Definitional expansion of `SimpleGraph.softMaxFlowPotential`. -/
theorem softMaxFlowPotential_def {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
    (G : SimpleGraph V) [DecidableRel G.Adj] {src dst : ι → V} (γ : ℝ)
    (F : ∀ i : ι, G.Path (src i) (dst i) → ℝ) :
    softMaxFlowPotential G γ F =
      ∑ e ∈ G.edgeFinset,
        Real.exp ((Real.log (2 * (#G.edgeFinset : ℝ)) / γ) * fractionalEdgeLoad F e) :=
  rfl

/-- **Universal Global-Minimizer Bound for the Soft-Max Flow Potential**: when `0 < #G.edgeFinset`,
`0 < γ`, and every nonnegative edge weight `w` admits simple paths `Q i` of total `w`-weight at most
`γ * ∑ e ∈ G.edgeFinset, w e`, **every** global minimizer `Fstar` of `softMaxFlowPotential G γ` over
the unit fractional flow domain `{F | IsUnitPathFlow F}` satisfies
`fractionalEdgeLoad Fstar e ≤ 2 * γ` on all `e ∈ G.edgeFinset`. -/
theorem fractionalEdgeLoad_le_two_mul_of_isMinOn_softMaxFlowPotential
    {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
    (G : SimpleGraph V) [DecidableRel G.Adj] {src dst : ι → V}
    (hedges : 0 < #G.edgeFinset) {γ : ℝ} (hγ : 0 < γ)
    (hdual : ∀ w : Sym2 V → ℝ, (∀ e ∈ G.edgeFinset, 0 ≤ w e) →
      ∃ Q : ∀ i : ι, G.Path (src i) (dst i),
        (∑ i : ι, ((Q i).1.edges.map w).sum) ≤ γ * ∑ e ∈ G.edgeFinset, w e)
    {Fstar : ∀ i : ι, G.Path (src i) (dst i) → ℝ}
    (hFstar : IsUnitPathFlow Fstar)
    (hmin : IsMinOn (softMaxFlowPotential G γ) {F | IsUnitPathFlow F} Fstar) :
    ∀ e ∈ G.edgeFinset, fractionalEdgeLoad Fstar e ≤ 2 * γ := by
  classical
  let Flow := ∀ i : ι, G.Path (src i) (dst i) → ℝ
  let m : ℝ := (#G.edgeFinset : ℝ)
  have hm1 : 1 ≤ m := by
    dsimp only [m]
    exact_mod_cast Nat.succ_le_of_lt hedges
  have h2m_gt_one : 1 < 2 * m := by linarith
  let η : ℝ := Real.log (2 * m) / γ
  have hη : 0 < η := div_pos (Real.log_pos h2m_gt_one) hγ
  have hηγ : η * γ = Real.log (2 * m) := div_mul_cancel₀ (Real.log (2 * m)) hγ.ne'
  have hexp_ηγ : Real.exp (η * γ) = 2 * m := by
    rw [hηγ, Real.exp_log (by linarith)]
  let Φ : Flow → ℝ := softMaxFlowPotential G γ
  let wstar : Sym2 V → ℝ := fun e ↦ Real.exp (η * fractionalEdgeLoad Fstar e)
  obtain ⟨Q, hQ⟩ := hdual wstar fun e _ ↦ (Real.exp_pos _).le
  let F₁ : Flow := fun i P ↦ if P = Q i then 1 else 0
  have hF₁ : IsUnitPathFlow F₁ := ⟨fun i P ↦ by dsimp only [F₁]; split_ifs <;> norm_num,
    fun i ↦ by simp [F₁]⟩
  have hF₁_sum : ∑ e ∈ G.edgeFinset, wstar e * fractionalEdgeLoad F₁ e =
      ∑ i : ι, ((Q i).1.edges.map wstar).sum := by
    rw [sum_edgeFinset_mul_fractionalEdgeLoad]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [F₁]
  have hvar : ∑ e ∈ G.edgeFinset, wstar e * fractionalEdgeLoad Fstar e ≤
      ∑ e ∈ G.edgeFinset, wstar e * fractionalEdgeLoad F₁ e := by
    by_contra hlt
    push Not at hlt
    let d : Sym2 V → ℝ := fun e ↦ fractionalEdgeLoad F₁ e - fractionalEdgeLoad Fstar e
    let B_lin : ℝ := ∑ e ∈ G.edgeFinset, wstar e * d e
    have hB_neg : B_lin < 0 := by
      have hB_eq : B_lin = (∑ e ∈ G.edgeFinset, wstar e * fractionalEdgeLoad F₁ e) -
          ∑ e ∈ G.edgeFinset, wstar e * fractionalEdgeLoad Fstar e := by
        simp_rw [B_lin, d, mul_sub, Finset.sum_sub_distrib]
      linarith
    let L : ℝ := -(η * B_lin)
    have hL_pos : 0 < L := neg_pos.mpr (mul_neg_of_pos_of_neg hη hB_neg)
    let M : ℝ := 1 + ∑ e ∈ G.edgeFinset, |η * d e|
    have hM_ge1 : 1 ≤ M := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge1
    let A : ℝ := ∑ e ∈ G.edgeFinset, wstar e * (η * d e) ^ 2
    have hA_nn : 0 ≤ A :=
      Finset.sum_nonneg fun e _ ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
    let t : ℝ := min (1 / M) (L / (2 * (A + 1)))
    have ht_pos : 0 < t :=
      lt_min (one_div_pos.mpr hM_pos) (div_pos hL_pos (by linarith))
    have ht_le_invM : t ≤ 1 / M := min_le_left _ _
    let Ft : Flow := fun i P ↦ (1 - t) * Fstar i P + t * F₁ i P
    have hFt_unit : IsUnitPathFlow Ft :=
      ⟨fun i P ↦ add_nonneg (mul_nonneg (by linarith [div_le_one_of_le₀ hM_ge1 hM_pos.le])
          (hFstar.1 i P))
        (mul_nonneg ht_pos.le (hF₁.1 i P)), fun i ↦ by
        simp_rw [Ft, Finset.sum_add_distrib, ← Finset.mul_sum, hFstar.2 i, hF₁.2 i]
        ring⟩
    have hFt_load : ∀ e : Sym2 V,
        fractionalEdgeLoad Ft e = fractionalEdgeLoad Fstar e + t * d e := fun e ↦ by
      simp only [Ft, d, fractionalEdgeLoad_def]
      calc
        ∑ i : ι, ∑ P, ((1 - t) * Fstar i P + t * F₁ i P) * (P.1.edges.count e : ℝ)
          = (1 - t) * (∑ i : ι, ∑ P, Fstar i P * (P.1.edges.count e : ℝ)) +
              t * (∑ i : ι, ∑ P, F₁ i P * (P.1.edges.count e : ℝ)) := by
            simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun P _ ↦ by ring
        _ = _ := by ring
    have hterm_le : ∀ e ∈ G.edgeFinset,
        Real.exp (η * fractionalEdgeLoad Ft e) ≤
          wstar e + t * (η * (wstar e * d e)) + t ^ 2 * (wstar e * (η * d e) ^ 2) := fun e he ↦ by
      rw [hFt_load e, mul_add, Real.exp_add]
      have hd_le_M : |η * d e| ≤ M := by
        have hsub : |η * d e| ≤ ∑ e' ∈ G.edgeFinset, |η * d e'| :=
          Finset.single_le_sum (f := fun e' ↦ |η * d e'|) (fun _ _ ↦ abs_nonneg _) he
        linarith
      have habs : |t * (η * d e)| ≤ 1 := by
        rw [abs_mul, abs_of_pos ht_pos]
        calc
          t * |η * d e| ≤ (1 / M) * M :=
            mul_le_mul ht_le_invM hd_le_M (abs_nonneg _) (one_div_pos.mpr hM_pos).le
          _ = 1 := one_div_mul_cancel hM_pos.ne'
      have hexp_quad : Real.exp (t * (η * d e)) ≤
          1 + t * (η * d e) + (t * (η * d e)) ^ 2 := by
        have hquad := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le habs)).2
        linarith
      have hmul : wstar e * Real.exp (t * (η * d e)) ≤
          wstar e * (1 + t * (η * d e) + (t * (η * d e)) ^ 2) :=
        mul_le_mul_of_nonneg_left hexp_quad (Real.exp_pos _).le
      calc
        Real.exp (η * fractionalEdgeLoad Fstar e) * Real.exp (η * (t * d e))
          = wstar e * Real.exp (t * (η * d e)) := by dsimp only [wstar]; ring_nf
        _ ≤ wstar e * (1 + t * (η * d e) + (t * (η * d e)) ^ 2) := hmul
        _ = wstar e + t * (η * (wstar e * d e)) + t ^ 2 * (wstar e * (η * d e) ^ 2) := by ring
    have hΦ_le : Φ Ft ≤ Φ Fstar - t * L + t ^ 2 * A := by
      calc
        Φ Ft ≤ ∑ e ∈ G.edgeFinset,
            (wstar e + t * (η * (wstar e * d e)) + t ^ 2 * (wstar e * (η * d e) ^ 2)) :=
          Finset.sum_le_sum hterm_le
        _ = Φ Fstar + t * (η * B_lin) + t ^ 2 * A := by
          simp_rw [Φ, softMaxFlowPotential_def, Finset.sum_add_distrib, ← Finset.mul_sum]
          rfl
        _ = Φ Fstar - t * L + t ^ 2 * A := by dsimp only [L]; ring
    have ht_bound : t * (2 * (A + 1)) ≤ L :=
      (le_div_iff₀ (by linarith)).mp (min_le_right _ _)
    have hstrict : Φ Ft < Φ Fstar := by
      have htA : t * A < L := by nlinarith
      have hquad : -t * L + t ^ 2 * A < 0 := by nlinarith
      linarith
    exact not_le_of_gt hstrict (hmin hFt_unit)
  have htot : ∑ e ∈ G.edgeFinset, wstar e * fractionalEdgeLoad Fstar e ≤
      γ * ∑ e ∈ G.edgeFinset, wstar e :=
    (hvar.trans_eq hF₁_sum).trans hQ
  have hdiff : ∑ e ∈ G.edgeFinset, wstar e * (fractionalEdgeLoad Fstar e - γ) ≤ 0 := by
    have hsub : ∑ e ∈ G.edgeFinset, wstar e * (fractionalEdgeLoad Fstar e - γ) =
        (∑ e ∈ G.edgeFinset, wstar e * fractionalEdgeLoad Fstar e) -
          γ * ∑ e ∈ G.edgeFinset, wstar e := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      ring
    linarith
  intro e₀ he₀
  by_contra hgt
  push Not at hgt
  have hsingle : wstar e₀ * (fractionalEdgeLoad Fstar e₀ - γ) ≤
      ∑ e ∈ G.edgeFinset.erase e₀, wstar e * (γ - fractionalEdgeLoad Fstar e) := by
    have herase := Finset.add_sum_erase G.edgeFinset
      (fun e ↦ wstar e * (fractionalEdgeLoad Fstar e - γ)) he₀
    have hneg_sum : ∑ e ∈ G.edgeFinset.erase e₀, wstar e * (fractionalEdgeLoad Fstar e - γ) =
        -(∑ e ∈ G.edgeFinset.erase e₀, wstar e * (γ - fractionalEdgeLoad Fstar e)) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun e _ ↦ by ring
    linarith
  have hupper_each : ∀ e ∈ G.edgeFinset.erase e₀,
      wstar e * (γ - fractionalEdgeLoad Fstar e) ≤ 2 * m * γ := fun e _ ↦ by
    by_cases hle : fractionalEdgeLoad Fstar e ≤ γ
    · have hload_nn : 0 ≤ fractionalEdgeLoad Fstar e := fractionalEdgeLoad_nonneg hFstar.1 e
      have hw_le : wstar e ≤ 2 * m := by
        rw [← hexp_ηγ]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hle hη.le)
      exact mul_le_mul hw_le (by linarith) (by linarith) (by positivity)
    · have hneg : wstar e * (γ - fractionalEdgeLoad Fstar e) < 0 :=
        mul_neg_of_pos_of_neg (Real.exp_pos _) (by linarith)
      exact hneg.le.trans (by positivity)
  have hcard_erase : (#(G.edgeFinset.erase e₀) : ℝ) ≤ m := by
    dsimp only [m]
    exact_mod_cast Finset.card_erase_le
  have hrhs : ∑ e ∈ G.edgeFinset.erase e₀, wstar e * (γ - fractionalEdgeLoad Fstar e) ≤
      2 * m ^ 2 * γ := by
    calc
      ∑ e ∈ G.edgeFinset.erase e₀, wstar e * (γ - fractionalEdgeLoad Fstar e)
        ≤ ∑ _e ∈ G.edgeFinset.erase e₀, (2 * m * γ) := Finset.sum_le_sum hupper_each
      _ = (#(G.edgeFinset.erase e₀) : ℝ) * (2 * m * γ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ m * (2 * m * γ) := mul_le_mul_of_nonneg_right hcard_erase (by positivity)
      _ = 2 * m ^ 2 * γ := by ring
  have hw_e₀ : 4 * m ^ 2 < wstar e₀ := by
    have hexp2 : Real.exp (2 * (η * γ)) = 4 * m ^ 2 := by
      calc
        Real.exp (2 * (η * γ)) = Real.exp (η * γ + η * γ) := by ring_nf
        _ = Real.exp (η * γ) * Real.exp (η * γ) := Real.exp_add _ _
        _ = 4 * m ^ 2 := by rw [hexp_ηγ]; ring
    rw [← hexp2]
    exact Real.exp_lt_exp.mpr (by nlinarith)
  have hlhs : 4 * m ^ 2 * γ < wstar e₀ * (fractionalEdgeLoad Fstar e₀ - γ) := by
    have hsub_gt : γ < fractionalEdgeLoad Fstar e₀ - γ := by linarith
    exact mul_lt_mul'' hw_e₀ hsub_gt (by positivity) (by positivity)
  have hm_sq_pos : 0 < m ^ 2 * γ := by positivity
  nlinarith

/-- Soft-max potential minimization for multicommodity simple-path flows: if every commodity pair
`(src i, dst i)` is reachable in `G`, `0 < γ`, and every nonnegative edge weight `w` admits simple
paths `Q i` of total `w`-weight at most `γ * ∑ e ∈ G.edgeFinset, w e`, then there exists a unit
fractional simple-path flow `F` whose fractional edge load on every edge `e ∈ G.edgeFinset` is at
most `2 * γ`. -/
theorem exists_isUnitPathFlow_fractionalEdgeLoad_le
    {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
    (G : SimpleGraph V) [DecidableRel G.Adj] {src dst : ι → V}
    (hreach : ∀ i : ι, G.Reachable (src i) (dst i))
    {γ : ℝ} (hγ : 0 < γ)
    (hdual : ∀ w : Sym2 V → ℝ, (∀ e ∈ G.edgeFinset, 0 ≤ w e) →
      ∃ Q : ∀ i : ι, G.Path (src i) (dst i),
        (∑ i : ι, ((Q i).1.edges.map w).sum) ≤ γ * ∑ e ∈ G.edgeFinset, w e) :
    ∃ F : ∀ i : ι, G.Path (src i) (dst i) → ℝ,
      IsUnitPathFlow F ∧ ∀ e ∈ G.edgeFinset, fractionalEdgeLoad F e ≤ 2 * γ := by
  classical
  let Flow := ∀ i : ι, G.Path (src i) (dst i) → ℝ
  have hpath_ex : ∀ i : ι, ∃ P : G.Path (src i) (dst i), True := fun i ↦
    let ⟨w⟩ := hreach i
    ⟨⟨w.bypass, w.bypass_isPath⟩, trivial⟩
  choose P₀ _ using hpath_ex
  let F₀ : Flow := fun i P ↦ if P = P₀ i then 1 else 0
  have hF₀ : IsUnitPathFlow F₀ :=
    ⟨fun i P ↦ by dsimp only [F₀]; split_ifs <;> norm_num, fun i ↦ by simp [F₀]⟩
  by_cases hedges : 0 < #G.edgeFinset
  · let S : Set Flow := {F | IsUnitPathFlow F}
    let K : Set Flow := Set.pi Set.univ fun _ ↦ Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1
    have hS_sub : S ⊆ K := fun F hF i _ P _ ↦ ⟨hF.1 i P, by
      have hle := Finset.single_le_sum (fun P' _ ↦ hF.1 i P') (Finset.mem_univ P)
      linarith [hF.2 i]⟩
    have hS_closed : IsClosed S := by
      have hS_eq : S =
          (⋂ (i : ι) (P : G.Path (src i) (dst i)), {F : Flow | 0 ≤ F i P}) ∩
          (⋂ i : ι, {F : Flow | ∑ P : G.Path (src i) (dst i), F i P = 1}) := by
        ext F
        simp [S]
      rw [hS_eq]
      exact IsClosed.inter
        (isClosed_iInter fun i ↦ isClosed_iInter fun P ↦
          isClosed_le continuous_const ((continuous_apply P).comp (continuous_apply i)))
        (isClosed_iInter fun i ↦ isClosed_eq
          (continuous_finsetSum_real _ _ fun P _ ↦ (continuous_apply P).comp (continuous_apply i))
          continuous_const)
    have hS_comp : IsCompact S :=
      (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset
        hS_closed hS_sub
    have hS_ne : S.Nonempty := ⟨F₀, hF₀⟩
    have hload_cont : ∀ e : Sym2 V, Continuous (fun F : Flow ↦ fractionalEdgeLoad F e) := fun e ↦
      continuous_finsetSum_real _ _ fun i _ ↦ continuous_finsetSum_real _ _ fun P _ ↦
        Continuous.mul (f := fun F : Flow ↦ F i P) (g := fun _ ↦ (P.1.edges.count e : ℝ))
          ((continuous_apply P).comp (continuous_apply i)) continuous_const
    have hΦ_cont : Continuous (softMaxFlowPotential G γ : Flow → ℝ) :=
      continuous_finsetSum_real _ _ fun e _ ↦
        Real.continuous_exp.comp (continuous_const.mul (hload_cont e))
    obtain ⟨Fstar, hFstar_S, hmin⟩ := hS_comp.exists_isMinOn hS_ne hΦ_cont.continuousOn
    exact ⟨Fstar, hFstar_S,
      fractionalEdgeLoad_le_two_mul_of_isMinOn_softMaxFlowPotential G hedges hγ hdual hFstar_S
        hmin⟩
  · have hempty : G.edgeFinset = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_not_pos hedges)
    exact ⟨F₀, hF₀, fun e he ↦ by simp [hempty] at he⟩

end SoftMaxFlowDuality

/-! ### 2. Raghavan--Thompson Exponential-Moment Integral Rounding -/

section RaghavanThompsonRounding

private lemma card_edgeFinset_le_sq_card {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    #G.edgeFinset ≤ Fintype.card V ^ 2 := by
  classical
  have hhand : ∑ v : V, G.degree v = 2 * #G.edgeFinset := G.sum_degrees_eq_twice_card_edges
  have hdeg : ∑ v : V, G.degree v ≤ Fintype.card V ^ 2 := by
    calc
      ∑ v : V, G.degree v ≤ ∑ _v : V, Fintype.card V :=
        Finset.sum_le_sum fun v _ ↦ (G.degree_lt_card_verts v).le
      _ = Fintype.card V ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, sq]
  omega

private lemma exp_nat_le_one_add_two_mul {b : ℕ} (hb : b ≤ 1) :
    Real.exp (b : ℝ) ≤ 1 + 2 * (b : ℝ) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with rfl | rfl
  · simp
  · push_cast
    linarith [Real.exp_one_lt_three]

/-- Raghavan--Thompson exponential-moment randomized rounding: on a finite simple graph `G` with
`2 ≤ Fintype.card V`, every unit fractional simple-path flow `F` whose fractional edge load on
every `e ∈ G.edgeFinset` is at most `B` (`0 ≤ B`) admits an integral selection of simple paths
`P : ∀ i : ι, G.Path (src i) (dst i)` whose integral edge load on every `e ∈ G.edgeFinset` is at
most `2 * B + 2 * Real.log (Fintype.card V : ℝ)`. -/
theorem exists_paths_edgeLoad_le_of_isUnitPathFlow
    {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 2 ≤ Fintype.card V)
    {src dst : ι → V} {F : ∀ i : ι, G.Path (src i) (dst i) → ℝ}
    (hF : IsUnitPathFlow F) {B : ℝ} (hB : 0 ≤ B)
    (hload : ∀ e ∈ G.edgeFinset, fractionalEdgeLoad F e ≤ B) :
    ∃ P : ∀ i : ι, G.Path (src i) (dst i),
      ∀ e ∈ G.edgeFinset,
        ((∑ i : ι, (P i).1.edges.count e : ℕ) : ℝ) ≤
          2 * B + 2 * Real.log (Fintype.card V : ℝ) := by
  classical
  suffices ∃ P : ∀ i : ι, G.Path (src i) (dst i),
      ∀ e : Sym2 V,
        ((∑ i : ι, (P i).1.edges.count e : ℕ) : ℝ) ≤
          2 * B + 2 * Real.log (Fintype.card V : ℝ) by
    obtain ⟨P, hP⟩ := this
    exact ⟨P, fun e _ ↦ hP e⟩
  let μ : (∀ i : ι, G.Path (src i) (dst i)) → ℝ := fun ω ↦ ∏ i : ι, F i (ω i)
  have hμ_nn : ∀ ω : ∀ i : ι, G.Path (src i) (dst i), 0 ≤ μ ω :=
    fun ω ↦ Finset.prod_nonneg fun i _ ↦ hF.1 i (ω i)
  have hμ_sum : ∑ ω : ∀ i : ι, G.Path (src i) (dst i), μ ω = 1 := by
    simpa only [μ, hF.2, Finset.prod_const_one] using
      (Fintype.prod_sum fun (i : ι) (P : G.Path (src i) (dst i)) ↦ F i P).symm
  have hedge_mgf : ∀ e ∈ G.edgeFinset,
      (∑ ω : ∀ i : ι, G.Path (src i) (dst i),
        μ ω * Real.exp ((∑ i : ι, (ω i).1.edges.count e : ℕ) : ℝ)) ≤
        Real.exp (2 * B) := fun e he ↦ by
    have hfact : (∑ ω : ∀ i : ι, G.Path (src i) (dst i),
          μ ω * Real.exp ((∑ i : ι, (ω i).1.edges.count e : ℕ) : ℝ)) =
        ∏ i : ι, ∑ P : G.Path (src i) (dst i),
          F i P * Real.exp ((P.1.edges.count e : ℕ) : ℝ) := by
      calc
        (∑ ω : ∀ i : ι, G.Path (src i) (dst i),
            μ ω * Real.exp ((∑ i : ι, (ω i).1.edges.count e : ℕ) : ℝ))
          = ∑ ω : ∀ i : ι, G.Path (src i) (dst i),
              ∏ i : ι, (F i (ω i) * Real.exp (((ω i).1.edges.count e : ℕ) : ℝ)) :=
            Finset.sum_congr rfl fun ω _ ↦ by
              rw [Nat.cast_sum, Real.exp_sum, Finset.prod_mul_distrib]
        _ = ∏ i : ι, ∑ P : G.Path (src i) (dst i),
              F i P * Real.exp ((P.1.edges.count e : ℕ) : ℝ) :=
            (Fintype.prod_sum fun (i : ι) (P : G.Path (src i) (dst i)) ↦
              F i P * Real.exp ((P.1.edges.count e : ℕ) : ℝ)).symm
    have hcoord : ∀ i : ι,
        (∑ P : G.Path (src i) (dst i), F i P * Real.exp ((P.1.edges.count e : ℕ) : ℝ)) ≤
          Real.exp (2 * ∑ P : G.Path (src i) (dst i), F i P * (P.1.edges.count e : ℝ)) :=
      fun i ↦ by
        calc
          (∑ P : G.Path (src i) (dst i), F i P * Real.exp ((P.1.edges.count e : ℕ) : ℝ))
            ≤ ∑ P : G.Path (src i) (dst i), F i P * (1 + 2 * (P.1.edges.count e : ℝ)) :=
              Finset.sum_le_sum fun P _ ↦ mul_le_mul_of_nonneg_left
                (exp_nat_le_one_add_two_mul (P.2.isTrail.count_edges_le_one e)) (hF.1 i P)
          _ = 1 + 2 * ∑ P : G.Path (src i) (dst i), F i P * (P.1.edges.count e : ℝ) := by
              calc
                ∑ P : G.Path (src i) (dst i), F i P * (1 + 2 * (P.1.edges.count e : ℝ))
                  = (∑ P : G.Path (src i) (dst i), F i P) +
                      2 * ∑ P : G.Path (src i) (dst i), F i P * (P.1.edges.count e : ℝ) := by
                    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
                    exact Finset.sum_congr rfl fun P _ ↦ by ring
                _ = 1 + 2 * ∑ P : G.Path (src i) (dst i), F i P * (P.1.edges.count e : ℝ) := by
                    rw [hF.2 i]
          _ ≤ Real.exp (2 * ∑ P : G.Path (src i) (dst i), F i P * (P.1.edges.count e : ℝ)) := by
              rw [add_comm]
              exact Real.add_one_le_exp _
    rw [hfact]
    calc
      (∏ i : ι, ∑ P : G.Path (src i) (dst i), F i P * Real.exp ((P.1.edges.count e : ℕ) : ℝ))
        ≤ ∏ i : ι,
            Real.exp (2 * ∑ P : G.Path (src i) (dst i), F i P * (P.1.edges.count e : ℝ)) := by
          gcongr with i
          · intro j _
            exact Finset.sum_nonneg fun P _ ↦ mul_nonneg (hF.1 j P) (Real.exp_pos _).le
          · exact hcoord i
      _ = Real.exp (2 * fractionalEdgeLoad F e) := by
          rw [← Real.exp_sum, ← Finset.mul_sum, ← fractionalEdgeLoad_def]
      _ ≤ Real.exp (2 * B) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hload e he) zero_le_two)
  let nR : ℝ := (Fintype.card V : ℝ)
  have hn2 : (2 : ℝ) ≤ nR := by
    dsimp only [nR]
    exact_mod_cast hn
  have hn_pos : 0 < nR := by linarith
  have hlog_nn : 0 ≤ Real.log nR := Real.log_nonneg (by linarith)
  let target : ℝ := Real.exp (2 * B + 2 * Real.log nR)
  have htot_mgf : (∑ ω : ∀ i : ι, G.Path (src i) (dst i), μ ω *
      (∑ e ∈ G.edgeFinset, Real.exp ((∑ i : ι, (ω i).1.edges.count e : ℕ) : ℝ))) ≤ target := by
    have hcard_le : (#G.edgeFinset : ℝ) ≤ Real.exp (2 * Real.log nR) := by
      have hsq : (#G.edgeFinset : ℝ) ≤ nR ^ 2 := by
        dsimp only [nR]
        exact_mod_cast card_edgeFinset_le_sq_card G
      have hexp_sq : Real.exp (2 * Real.log nR) = nR ^ 2 := by
        calc
          Real.exp (2 * Real.log nR) = Real.exp (Real.log nR + Real.log nR) := by ring_nf
          _ = Real.exp (Real.log nR) * Real.exp (Real.log nR) := Real.exp_add _ _
          _ = nR ^ 2 := by rw [Real.exp_log hn_pos, sq]
      exact hsq.trans_eq hexp_sq.symm
    calc
      (∑ ω : ∀ i : ι, G.Path (src i) (dst i),
          μ ω * (∑ e ∈ G.edgeFinset, Real.exp ((∑ i : ι, (ω i).1.edges.count e : ℕ) : ℝ)))
        = ∑ e ∈ G.edgeFinset, ∑ ω : ∀ i : ι, G.Path (src i) (dst i), μ ω *
            Real.exp ((∑ i : ι, (ω i).1.edges.count e : ℕ) : ℝ) := by
          simp_rw [Finset.mul_sum]
          exact Finset.sum_comm
      _ ≤ ∑ _e ∈ G.edgeFinset, Real.exp (2 * B) := Finset.sum_le_sum hedge_mgf
      _ = (#G.edgeFinset : ℝ) * Real.exp (2 * B) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ Real.exp (2 * Real.log nR) * Real.exp (2 * B) :=
          mul_le_mul_of_nonneg_right hcard_le (Real.exp_pos _).le
      _ = target := by
          dsimp only [target]
          rw [← Real.exp_add, add_comm]
  obtain ⟨P, hP_tot⟩ : ∃ P : ∀ i : ι, G.Path (src i) (dst i),
      (∑ e ∈ G.edgeFinset, Real.exp ((∑ i : ι, (P i).1.edges.count e : ℕ) : ℝ)) ≤ target := by
    by_contra hall
    push Not at hall
    obtain ⟨ω₀, hω₀⟩ : ∃ ω : ∀ i : ι, G.Path (src i) (dst i), 0 < μ ω := by
      by_contra h0
      push Not at h0
      have hzero : ∀ ω : ∀ i : ι, G.Path (src i) (dst i), μ ω = 0 :=
        fun ω ↦ le_antisymm (h0 ω) (hμ_nn ω)
      simp [hzero] at hμ_sum
    have hgt := Finset.sum_lt_sum (s := Finset.univ)
      (fun ω _ ↦ mul_le_mul_of_nonneg_left (hall ω).le (hμ_nn ω))
      ⟨ω₀, Finset.mem_univ ω₀, mul_lt_mul_of_pos_left (hall ω₀) hω₀⟩
    rw [← Finset.sum_mul, hμ_sum, one_mul] at hgt
    linarith
  refine ⟨P, fun e ↦ ?_⟩
  by_cases he : e ∈ G.edgeFinset
  · have hsingle : Real.exp ((∑ i : ι, (P i).1.edges.count e : ℕ) : ℝ) ≤ target :=
      (Finset.single_le_sum
        (f := fun e' ↦ Real.exp ((∑ i : ι, (P i).1.edges.count e' : ℕ) : ℝ))
        (fun e' _ ↦ (Real.exp_pos _).le) he).trans hP_tot
    exact Real.exp_le_exp.mp hsingle
  · have hcount_zero : ∀ i : ι, (P i).1.edges.count e = 0 := fun i ↦
      List.count_eq_zero.mpr fun hmem ↦
        he (G.mem_edgeFinset.mpr ((P i).1.edges_subset_edgeSet hmem))
    simp only [hcount_zero, Finset.sum_const_zero, Nat.cast_zero]
    exact add_nonneg (mul_nonneg zero_le_two hB) (mul_nonneg zero_le_two hlog_nn)

/-- Combined dual-weight to integral simple-path routing bound: on a finite simple graph `G` with
`2 ≤ Fintype.card V`, if every commodity pair `(src i, dst i)` is reachable in `G` and every
nonnegative edge weight `w` admits simple paths `Q i` of total `w`-weight at most
`γ * ∑ e ∈ G.edgeFinset, w e` (`0 < γ`), then there exist simple paths
`P : ∀ i : ι, G.Path (src i) (dst i)` whose integral edge load on every `e ∈ G.edgeFinset` is at
most `4 * γ + 2 * Real.log (Fintype.card V : ℝ)`. -/
theorem exists_paths_edgeLoad_le_of_dual_weight_bound
    {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 2 ≤ Fintype.card V)
    {src dst : ι → V} (hreach : ∀ i : ι, G.Reachable (src i) (dst i))
    {γ : ℝ} (hγ : 0 < γ)
    (hdual : ∀ w : Sym2 V → ℝ, (∀ e ∈ G.edgeFinset, 0 ≤ w e) →
      ∃ Q : ∀ i : ι, G.Path (src i) (dst i),
        (∑ i : ι, ((Q i).1.edges.map w).sum) ≤ γ * ∑ e ∈ G.edgeFinset, w e) :
    ∃ P : ∀ i : ι, G.Path (src i) (dst i),
      ∀ e ∈ G.edgeFinset,
        ((∑ i : ι, (P i).1.edges.count e : ℕ) : ℝ) ≤
          4 * γ + 2 * Real.log (Fintype.card V : ℝ) := by
  obtain ⟨F, hF, hload⟩ := exists_isUnitPathFlow_fractionalEdgeLoad_le G hreach hγ hdual
  obtain ⟨P, hP⟩ :=
    exists_paths_edgeLoad_le_of_isUnitPathFlow G hn hF (mul_nonneg zero_le_two hγ.le) hload
  exact ⟨P, fun e he ↦ (hP e he).trans_eq (by ring)⟩

end RaghavanThompsonRounding

end SimpleGraph
