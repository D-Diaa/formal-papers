module

public import PaperLib.Optimization.LinearProgramming.StrongDuality

import PaperLib.Optimization.IntegerProgramming.Basic
import Mathlib.Analysis.Convex.Continuous

/-!
# Generalized Network Flows: Duality Attainment, Concavity, and Sequential Closedness

This module develops finite generalized flow networks (networks with positive edge gain factors)
and the convex-analytic and polyhedral properties of their maximum sink-inflow value functions:

1. **Generalized flow networks and net flow (`PaperLib.GeneralizedFlow.GeneralizedFlowNetwork`,
   `PaperLib.GeneralizedFlow.netFlow`)**: directed graphs with nonnegative edge capacities `cap`,
   strictly positive edge gains `gain`, linear net vertex flow `netFlow`, and the discrete adjoint
   potential identity `PaperLib.GeneralizedFlow.sum_mul_netFlow`.
2. **Feasible generalized flows (`PaperLib.GeneralizedFlow.IsFeasibleFlow`)**: capacity bounds
   `0 ≤ f e ≤ cap e`, supply balance `-x v ≤ netFlow N f v` (`v ∈ S`), and non-supply conservation
   `0 ≤ netFlow N f v` (`v ∉ S`, `v ≠ sink`), with zero-flow feasibility (`isFeasibleFlow_zero`),
   convexity (`IsFeasibleFlow.convex`), supply monotonicity (`IsFeasibleFlow.mono_supply`), and
   unit-interval scaling (`IsFeasibleFlow.smul_unit`).
3. **Maximum generalized flow value, LP attainment, monotonicity, and concavity
   (`PaperLib.GeneralizedFlow.maxFlowValue`)**: supremal sink inflow `maxFlowValue N S x`,
   unconditional upper boundedness (`bddAbove_flowValues`), LP strong-duality attainment
   (`exists_isOptimalFlow`), nonnegativity (`maxFlowValue_nonneg`), supply monotonicity
   (`maxFlowValue_mono`), and concavity on nonnegative supplies (`concaveOn_maxFlowValue`).
4. **Farkas linear bound at `0`, segment continuity, and sequential attainment**: Farkas linear
   bound (`maxFlowValue_le_mul_sum`), `[0, 1]` segment continuity
   (`continuousOn_maxFlowValue_smul`), and polyhedral sequential attainment for all `b ≥ 0`
   (`exists_attainment_of_tendsto`).
5. **Nontrivial `Fin 3` witnesses**: positive and negative witnesses for flow feasibility, exact
   optimal value, capacity/conservation violations, and zero-supply gain-cycle sharpness.

## Main declarations

- `PaperLib.GeneralizedFlow.GeneralizedFlowNetwork`,
  `PaperLib.GeneralizedFlow.GeneralizedFlowNetwork.gain_nonneg`.
- `PaperLib.GeneralizedFlow.netFlow`, `PaperLib.GeneralizedFlow.netFlow_def`,
  `PaperLib.GeneralizedFlow.netFlow_zero`, `PaperLib.GeneralizedFlow.netFlow_add`,
  `PaperLib.GeneralizedFlow.netFlow_smul`, `PaperLib.GeneralizedFlow.netFlow_sub`,
  `PaperLib.GeneralizedFlow.netFlow_neg`, `PaperLib.GeneralizedFlow.sum_mul_netFlow`.
- `PaperLib.GeneralizedFlow.IsFeasibleFlow`, `PaperLib.GeneralizedFlow.isFeasibleFlow_def`,
  `PaperLib.GeneralizedFlow.isFeasibleFlow_iff`,
  `PaperLib.GeneralizedFlow.IsFeasibleFlow.cap_bounds`,
  `PaperLib.GeneralizedFlow.IsFeasibleFlow.nonneg`,
  `PaperLib.GeneralizedFlow.IsFeasibleFlow.le_cap`,
  `PaperLib.GeneralizedFlow.IsFeasibleFlow.supply_le_netFlow`,
  `PaperLib.GeneralizedFlow.IsFeasibleFlow.zero_le_netFlow`,
  `PaperLib.GeneralizedFlow.isFeasibleFlow_zero`,
  `PaperLib.GeneralizedFlow.IsFeasibleFlow.convex`,
  `PaperLib.GeneralizedFlow.IsFeasibleFlow.mono_supply`,
  `PaperLib.GeneralizedFlow.IsFeasibleFlow.smul_unit`.
- `PaperLib.GeneralizedFlow.maxFlowValue`, `PaperLib.GeneralizedFlow.maxFlowValue_def`,
  `PaperLib.GeneralizedFlow.maxFlowValue_eq_sSup`,
  `PaperLib.GeneralizedFlow.bddAbove_flowValues`,
  `PaperLib.GeneralizedFlow.IsFeasibleFlow.netFlow_sink_le_maxFlowValue`,
  `PaperLib.GeneralizedFlow.exists_isOptimalFlow`,
  `PaperLib.GeneralizedFlow.maxFlowValue_nonneg`,
  `PaperLib.GeneralizedFlow.maxFlowValue_mono`,
  `PaperLib.GeneralizedFlow.concaveOn_maxFlowValue`.
- `PaperLib.GeneralizedFlow.maxFlowValue_le_mul_sum`,
  `PaperLib.GeneralizedFlow.maxFlowValue_le_mul_sum_indicator`,
  `PaperLib.GeneralizedFlow.maxFlowValue_le_mul_sum_ite`,
  `PaperLib.GeneralizedFlow.continuousOn_maxFlowValue_smul`,
  `PaperLib.GeneralizedFlow.exists_attainment_of_tendsto`,
  `PaperLib.GeneralizedFlow.exists_attainment_of_tendsto_indicator`,
  `PaperLib.GeneralizedFlow.exists_attainment_of_tendsto_ite`.
-/

public section

open scoped Matrix

namespace PaperLib.GeneralizedFlow

/-! ### Generalized flow networks and net vertex flow -/

/-- A directed network with nonnegative edge capacities and strictly positive edge gain factors,
equipped with a distinguished sink vertex. -/
@[ext]
structure GeneralizedFlowNetwork (V E : Type*) where
  /-- Source vertex of each directed edge. -/
  src : E → V
  /-- Destination vertex of each directed edge. -/
  dst : E → V
  /-- Distinguished sink vertex where net inflow is maximized. -/
  sink : V
  /-- Nonnegative upper capacity bound on each edge. -/
  cap : E → ℝ
  /-- Strictly positive gain multiplier on each edge. -/
  gain : E → ℝ
  /-- Every edge has nonnegative capacity. -/
  cap_nonneg : ∀ e, 0 ≤ cap e
  /-- Every edge has strictly positive gain factor. -/
  gain_pos : ∀ e, 0 < gain e

/-- Every edge gain factor in a generalized flow network is nonnegative. -/
theorem GeneralizedFlowNetwork.gain_nonneg {V E : Type*} (N : GeneralizedFlowNetwork V E)
    (e : E) : 0 ≤ N.gain e := (N.gain_pos e).le

section NetFlow

variable {V E : Type*} [Fintype E] [DecidableEq V]

/-- Net flow entering vertex `v` under edge flow vector `f`: total gained inflow across edges
entering `v` minus total outflow across edges leaving `v`. -/
@[expose] noncomputable def netFlow (N : GeneralizedFlowNetwork V E) (f : E → ℝ) (v : V) : ℝ :=
  (∑ e : E, if N.dst e = v then N.gain e * f e else 0) - ∑ e : E, if N.src e = v then f e else 0

lemma netFlow_def (N : GeneralizedFlowNetwork V E) (f : E → ℝ) (v : V) :
    netFlow N f v =
      (∑ e : E, if N.dst e = v then N.gain e * f e else 0) -
        ∑ e : E, if N.src e = v then f e else 0 := rfl

@[simp, grind =]
lemma netFlow_zero (N : GeneralizedFlowNetwork V E) (v : V) : netFlow N 0 v = 0 := by simp [netFlow]

@[simp, grind =]
lemma netFlow_add (N : GeneralizedFlowNetwork V E) (f g : E → ℝ) (v : V) :
    netFlow N (f + g) v = netFlow N f v + netFlow N g v := by
  simp only [netFlow_def, Pi.add_apply]
  have h1 : (∑ e : E, if N.dst e = v then N.gain e * (f e + g e) else 0) =
      (∑ e : E, if N.dst e = v then N.gain e * f e else 0) +
        ∑ e : E, if N.dst e = v then N.gain e * g e else 0 := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> ring
  have h2 : (∑ e : E, if N.src e = v then f e + g e else 0) =
      (∑ e : E, if N.src e = v then f e else 0) +
        ∑ e : E, if N.src e = v then g e else 0 := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> ring
  rw [h1, h2]; ring

@[simp, grind =]
lemma netFlow_smul (N : GeneralizedFlowNetwork V E) (c : ℝ) (f : E → ℝ) (v : V) :
    netFlow N (c • f) v = c * netFlow N f v := by
  simp only [netFlow_def, Pi.smul_apply, smul_eq_mul]
  have h1 : (∑ e : E, if N.dst e = v then N.gain e * (c * f e) else 0) =
      c * ∑ e : E, if N.dst e = v then N.gain e * f e else 0 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> ring
  have h2 : (∑ e : E, if N.src e = v then c * f e else 0) =
      c * ∑ e : E, if N.src e = v then f e else 0 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> ring
  rw [h1, h2, mul_sub]

@[simp, grind =]
lemma netFlow_neg (N : GeneralizedFlowNetwork V E) (f : E → ℝ) (v : V) :
    netFlow N (-f) v = -netFlow N f v := by simpa using netFlow_smul N (-1) f v

@[simp, grind =]
lemma netFlow_sub (N : GeneralizedFlowNetwork V E) (f g : E → ℝ) (v : V) :
    netFlow N (f - g) v = netFlow N f v - netFlow N g v := by
  rw [sub_eq_add_neg, netFlow_add, netFlow_neg, sub_eq_add_neg]

/-- **Discrete adjoint / potential identity for generalized flows**: summing vertex potentials
`π v` weighted by `netFlow N f v` over all vertices equals summing edge reduced gains
`(N.gain e * π (N.dst e) - π (N.src e)) * f e` over all edges. -/
theorem sum_mul_netFlow [Fintype V] (N : GeneralizedFlowNetwork V E) (f : E → ℝ) (π : V → ℝ) :
    (∑ v : V, π v * netFlow N f v) =
      ∑ e : E, (N.gain e * π (N.dst e) - π (N.src e)) * f e := by
  simp only [netFlow_def, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  have hin : (∑ v : V, ∑ e : E, π v * if N.dst e = v then N.gain e * f e else 0) =
      ∑ e : E, N.gain e * π (N.dst e) * f e := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun e _ ↦ ?_
    simp_rw [show ∀ v : V, (π v * if N.dst e = v then N.gain e * f e else 0) =
      if N.dst e = v then N.gain e * π v * f e else 0 from fun v ↦ by split_ifs <;> ring,
      Finset.sum_ite_eq, Finset.mem_univ]; simp
  have hout : (∑ v : V, ∑ e : E, π v * if N.src e = v then f e else 0) =
      ∑ e : E, π (N.src e) * f e := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun e _ ↦ ?_
    simp_rw [show ∀ v : V, (π v * if N.src e = v then f e else 0) =
      if N.src e = v then π v * f e else 0 from fun v ↦ by split_ifs <;> ring,
      Finset.sum_ite_eq, Finset.mem_univ]; simp
  rw [hin, hout, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun e _ ↦ by ring

end NetFlow

/-! ### Feasible generalized flows -/

section FeasibleFlow

variable {V E : Type*} [Fintype E] [DecidableEq V]

/-- A flow vector `f : E → ℝ` is feasible for network `N`, supply vertex set `S`, and supply
vector `x : V → ℝ` if `0 ≤ f e ≤ N.cap e` on all edges, `-x v ≤ netFlow N f v` on `v ∈ S`, and
`0 ≤ netFlow N f v` on non-supply non-sink vertices `v ∉ S`, `v ≠ N.sink`. -/
@[expose] def IsFeasibleFlow (N : GeneralizedFlowNetwork V E) (S : Set V)
    (x : V → ℝ) (f : E → ℝ) : Prop :=
  (∀ e, 0 ≤ f e ∧ f e ≤ N.cap e) ∧
    (∀ v ∈ S, -x v ≤ netFlow N f v) ∧
    (∀ v, v ∉ S → v ≠ N.sink → 0 ≤ netFlow N f v)

lemma isFeasibleFlow_def (N : GeneralizedFlowNetwork V E) (S : Set V) (x : V → ℝ) (f : E → ℝ) :
    IsFeasibleFlow N S x f = ((∀ e, 0 ≤ f e ∧ f e ≤ N.cap e) ∧
      (∀ v ∈ S, -x v ≤ netFlow N f v) ∧ (∀ v, v ∉ S → v ≠ N.sink → 0 ≤ netFlow N f v)) := rfl

@[grind =]
lemma isFeasibleFlow_iff (N : GeneralizedFlowNetwork V E) (S : Set V) (x : V → ℝ) (f : E → ℝ) :
    IsFeasibleFlow N S x f ↔ (∀ e, 0 ≤ f e ∧ f e ≤ N.cap e) ∧
      (∀ v ∈ S, -x v ≤ netFlow N f v) ∧ (∀ v, v ∉ S → v ≠ N.sink → 0 ≤ netFlow N f v) := .rfl

/-- Edge capacity bounds for a feasible generalized flow. -/
theorem IsFeasibleFlow.cap_bounds {N : GeneralizedFlowNetwork V E} {S : Set V} {x : V → ℝ}
    {f : E → ℝ} (hf : IsFeasibleFlow N S x f) (e : E) : 0 ≤ f e ∧ f e ≤ N.cap e := hf.1 e

/-- Nonnegativity of edge flow for a feasible generalized flow. -/
theorem IsFeasibleFlow.nonneg {N : GeneralizedFlowNetwork V E} {S : Set V} {x : V → ℝ}
    {f : E → ℝ} (hf : IsFeasibleFlow N S x f) (e : E) : 0 ≤ f e := (hf.1 e).1

/-- Capacity upper bound on edge flow for a feasible generalized flow. -/
theorem IsFeasibleFlow.le_cap {N : GeneralizedFlowNetwork V E} {S : Set V} {x : V → ℝ}
    {f : E → ℝ} (hf : IsFeasibleFlow N S x f) (e : E) : f e ≤ N.cap e := (hf.1 e).2

/-- Supply-node net-flow lower bound `-x v ≤ netFlow N f v` for `v ∈ S`. -/
theorem IsFeasibleFlow.supply_le_netFlow {N : GeneralizedFlowNetwork V E} {S : Set V} {x : V → ℝ}
    {f : E → ℝ} (hf : IsFeasibleFlow N S x f) {v : V} (hv : v ∈ S) : -x v ≤ netFlow N f v :=
  hf.2.1 v hv

/-- Non-supply, non-sink vertex net-flow nonnegativity `0 ≤ netFlow N f v`. -/
theorem IsFeasibleFlow.zero_le_netFlow {N : GeneralizedFlowNetwork V E} {S : Set V} {x : V → ℝ}
    {f : E → ℝ} (hf : IsFeasibleFlow N S x f) {v : V} (hvS : v ∉ S) (hvt : v ≠ N.sink) :
    0 ≤ netFlow N f v := hf.2.2 v hvS hvt

/-- The zero flow is feasible whenever the supply vector is nonnegative on `S`. -/
theorem isFeasibleFlow_zero (N : GeneralizedFlowNetwork V E) {S : Set V} {x : V → ℝ}
    (hx : ∀ v ∈ S, 0 ≤ x v) : IsFeasibleFlow N S x 0 :=
  ⟨fun e ↦ ⟨le_rfl, N.cap_nonneg e⟩, fun v hv ↦ by simpa using neg_nonpos.mpr (hx v hv),
    fun v _ _ ↦ by simp⟩

/-- Convex combinations of feasible supply-flow pairs remain feasible. -/
theorem IsFeasibleFlow.convex {N : GeneralizedFlowNetwork V E} {S : Set V}
    {x₁ x₂ : V → ℝ} {f₁ f₂ : E → ℝ} {a b : ℝ}
    (hf₁ : IsFeasibleFlow N S x₁ f₁) (hf₂ : IsFeasibleFlow N S x₂ f₂)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    IsFeasibleFlow N S (a • x₁ + b • x₂) (a • f₁ + b • f₂) := by
  refine ⟨fun e ↦ ⟨add_nonneg (mul_nonneg ha (hf₁.nonneg e)) (mul_nonneg hb (hf₂.nonneg e)),
      ?_⟩, fun v hv ↦ ?_, fun v hvS hvt ↦ ?_⟩
  · calc a * f₁ e + b * f₂ e
        ≤ a * N.cap e + b * N.cap e := add_le_add (mul_le_mul_of_nonneg_left (hf₁.le_cap e) ha)
          (mul_le_mul_of_nonneg_left (hf₂.le_cap e) hb)
      _ = (a + b) * N.cap e := by ring
      _ = N.cap e := by rw [hab, one_mul]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, netFlow_add, netFlow_smul]
    linarith [mul_le_mul_of_nonneg_left (hf₁.supply_le_netFlow hv) ha,
      mul_le_mul_of_nonneg_left (hf₂.supply_le_netFlow hv) hb]
  · simp only [netFlow_add, netFlow_smul]
    exact add_nonneg (mul_nonneg ha (hf₁.zero_le_netFlow hvS hvt))
      (mul_nonneg hb (hf₂.zero_le_netFlow hvS hvt))

/-- Increasing supplies on `S` preserves feasibility of any generalized flow. -/
theorem IsFeasibleFlow.mono_supply {N : GeneralizedFlowNetwork V E} {S : Set V}
    {x₁ x₂ : V → ℝ} {f : E → ℝ} (hf : IsFeasibleFlow N S x₁ f)
    (hx : ∀ v ∈ S, x₁ v ≤ x₂ v) : IsFeasibleFlow N S x₂ f :=
  ⟨hf.1, fun v hv ↦ (neg_le_neg (hx v hv)).trans (hf.supply_le_netFlow hv), hf.2.2⟩

/-- Scaling a feasible supply-flow pair by `t ∈ [0, 1]` preserves feasibility. -/
theorem IsFeasibleFlow.smul_unit {N : GeneralizedFlowNetwork V E} {S : Set V}
    {x : V → ℝ} {f : E → ℝ} {t : ℝ} (hf : IsFeasibleFlow N S x f)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : IsFeasibleFlow N S (t • x) (t • f) := by
  refine ⟨fun e ↦ ⟨mul_nonneg ht0 (hf.nonneg e), ?_⟩, fun v hv ↦ ?_, fun v hvS hvt ↦ ?_⟩
  · calc t * f e ≤ t * N.cap e := mul_le_mul_of_nonneg_left (hf.le_cap e) ht0
      _ ≤ 1 * N.cap e := mul_le_mul_of_nonneg_right ht1 (N.cap_nonneg e)
      _ = N.cap e := one_mul _
  · simp only [Pi.smul_apply, smul_eq_mul, netFlow_smul]
    linarith [mul_le_mul_of_nonneg_left (hf.supply_le_netFlow hv) ht0]
  · rw [netFlow_smul]; exact mul_nonneg ht0 (hf.zero_le_netFlow hvS hvt)

/-- Every feasible generalized flow has sink net inflow bounded above by `∑ e, N.gain e * N.cap e`.
-/
theorem IsFeasibleFlow.netFlow_sink_le_sum_gain_mul_cap {N : GeneralizedFlowNetwork V E}
    {S : Set V} {x : V → ℝ} {f : E → ℝ} (hf : IsFeasibleFlow N S x f) :
    netFlow N f N.sink ≤ ∑ e : E, N.gain e * N.cap e := by
  rw [netFlow_def]
  have hin : (∑ e : E, if N.dst e = N.sink then N.gain e * f e else 0) ≤
      ∑ e : E, N.gain e * N.cap e :=
    Finset.sum_le_sum fun e _ ↦ by
      split_ifs
      · exact mul_le_mul_of_nonneg_left (hf.le_cap e) (N.gain_nonneg e)
      · exact mul_nonneg (N.gain_nonneg e) (N.cap_nonneg e)
  have hout : 0 ≤ ∑ e : E, if N.src e = N.sink then f e else 0 :=
    Finset.sum_nonneg fun e _ ↦ by split_ifs <;> [exact hf.nonneg e; exact le_rfl]
  linarith

end FeasibleFlow

/-! ### Maximum generalized flow value, LP attainment, monotonicity, and concavity -/

section MaxFlowValue

variable {V E : Type*} [Fintype E] [DecidableEq V]

/-- Maximum generalized flow value into `N.sink` achievable from supply `x` on `S`. -/
@[expose] noncomputable def maxFlowValue (N : GeneralizedFlowNetwork V E)
    (S : Set V) (x : V → ℝ) : ℝ :=
  sSup {val : ℝ | ∃ f, IsFeasibleFlow N S x f ∧ netFlow N f N.sink = val}

lemma maxFlowValue_def (N : GeneralizedFlowNetwork V E) (S : Set V) (x : V → ℝ) :
    maxFlowValue N S x = sSup {val : ℝ | ∃ f, IsFeasibleFlow N S x f ∧ netFlow N f N.sink = val} :=
  rfl

lemma maxFlowValue_eq_sSup (N : GeneralizedFlowNetwork V E) (S : Set V) (x : V → ℝ) :
    maxFlowValue N S x = sSup ((fun f ↦ netFlow N f N.sink) '' {f | IsFeasibleFlow N S x f}) :=
  rfl

/-- The set of feasible sink net-inflow values is always bounded above for finite edge sets. -/
theorem bddAbove_flowValues (N : GeneralizedFlowNetwork V E) (S : Set V) (x : V → ℝ) :
    BddAbove {val : ℝ | ∃ f, IsFeasibleFlow N S x f ∧ netFlow N f N.sink = val} :=
  ⟨∑ e : E, N.gain e * N.cap e, by rintro _ ⟨f, hf, rfl⟩; exact hf.netFlow_sink_le_sum_gain_mul_cap⟩

/-- Any feasible flow has sink net inflow at most `maxFlowValue N S x` when bounded above. -/
theorem IsFeasibleFlow.netFlow_sink_le_maxFlowValue {N : GeneralizedFlowNetwork V E}
    {S : Set V} {x : V → ℝ} {f : E → ℝ} (hf : IsFeasibleFlow N S x f)
    (hbdd : BddAbove {val : ℝ | ∃ g, IsFeasibleFlow N S x g ∧ netFlow N g N.sink = val}) :
    netFlow N f N.sink ≤ maxFlowValue N S x := le_csSup hbdd ⟨f, hf, rfl⟩

private def activeVertices (N : GeneralizedFlowNetwork V E) : Finset V :=
  insert N.sink (Finset.univ.image N.src ∪ Finset.univ.image N.dst)

private noncomputable def netCoeff (N : GeneralizedFlowNetwork V E) (v : V) (e : E) : ℝ :=
  (if N.dst e = v then N.gain e else 0) - (if N.src e = v then 1 else 0)

private lemma netCoeff_dotProduct (N : GeneralizedFlowNetwork V E) (v : V) (f : E → ℝ) :
    netCoeff N v ⬝ᵥ f = netFlow N f v := by
  simp only [netCoeff, dotProduct, sub_mul, Finset.sum_sub_distrib, netFlow_def]
  congr 1 <;> exact Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> ring

private lemma netFlow_eq_zero_of_notMem_activeVertices (N : GeneralizedFlowNetwork V E)
    {v : V} (hv : v ∉ activeVertices N) (f : E → ℝ) : netFlow N f v = 0 := by
  have hdst : ∀ e : E, N.dst e ≠ v := fun e he ↦ hv (by simp [activeVertices, ← he])
  have hsrc : ∀ e : E, N.src e ≠ v := fun e he ↦ hv (by simp [activeVertices, ← he])
  simp [netFlow_def, hdst, hsrc]

private lemma indicator_mul_netFlow_ge_iff (N : GeneralizedFlowNetwork V E) (S : Set V)
    [DecidablePred (· ∈ S)] (x : V → ℝ) (f : E → ℝ) :
    (∀ v : V, (if v ∈ S then -x v else 0) ≤
        Set.indicator (S ∪ {N.sink}ᶜ) (fun _ ↦ (1 : ℝ)) v * netFlow N f v) ↔
      (∀ v ∈ S, -x v ≤ netFlow N f v) ∧ (∀ v, v ∉ S → v ≠ N.sink → 0 ≤ netFlow N f v) := by
  constructor
  · intro h
    refine ⟨fun v hvS ↦ ?_, fun v hvS hvt ↦ ?_⟩
    · have hv := h v; rw [Set.indicator_of_mem (Or.inl hvS), one_mul] at hv; simpa [hvS] using hv
    · have hv := h v; rw [Set.indicator_of_mem (Or.inr hvt), one_mul] at hv; simpa [hvS] using hv
  · rintro ⟨hsup, hcons⟩ v
    by_cases hvS : v ∈ S
    · rw [Set.indicator_of_mem (Or.inl hvS), one_mul]; simpa [hvS] using hsup v hvS
    · simp only [hvS, ↓reduceIte]
      by_cases hvt : v = N.sink
      · subst hvt; rw [Set.indicator_of_notMem (by simp [hvS]), zero_mul]
      · rw [Set.indicator_of_mem (Or.inr hvt), one_mul]; exact hcons v hvS hvt

/-- **LP attainment for maximum generalized flows**: whenever `x` is nonnegative on `S` and
feasible sink inflows are bounded above, there exists a feasible flow attaining
`maxFlowValue N S x`. -/
theorem exists_isOptimalFlow (N : GeneralizedFlowNetwork V E) (S : Set V) (x : V → ℝ)
    (hx : ∀ v ∈ S, 0 ≤ x v)
    (hbdd : BddAbove {val : ℝ | ∃ f, IsFeasibleFlow N S x f ∧ netFlow N f N.sink = val}) :
    ∃ f : E → ℝ, IsFeasibleFlow N S x f ∧ netFlow N f N.sink = maxFlowValue N S x := by
  classical
  let V₀ := activeVertices N
  let A : Matrix (E ⊕ ↥V₀) E ℝ := Matrix.of fun r e ↦ match r with
    | .inl e' => if e' = e then -1 else 0
    | .inr v => Set.indicator (S ∪ {N.sink}ᶜ) (fun _ ↦ (1 : ℝ)) (v : V) * netCoeff N (v : V) e
  let b : E ⊕ ↥V₀ → ℝ := fun r ↦ match r with
    | .inl e' => -N.cap e'
    | .inr v => if (v : V) ∈ S then -x (v : V) else 0
  have hrow_e : ∀ (e : E) (f : E → ℝ), (A *ᵥ f) (.inl e) = -f e := fun e f ↦ by
    simp [A, Matrix.mulVec, dotProduct]
  have hrow_v : ∀ (v : V₀) (f : E → ℝ), (A *ᵥ f) (.inr v) =
      Set.indicator (S ∪ {N.sink}ᶜ) (fun _ ↦ (1 : ℝ)) (v : V) * netFlow N f (v : V) := by
    intro v f
    simp only [A, Matrix.mulVec, dotProduct, Matrix.of_apply]
    rw [← netCoeff_dotProduct, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ ↦ mul_assoc _ _ _
  have hfeas_iff : ∀ f : E → ℝ,
      LinearProgramming.IsIneqPrimalFeasible A b f ↔ IsFeasibleFlow N S x f := by
    intro f
    rw [LinearProgramming.isIneqPrimalFeasible_iff, isFeasibleFlow_iff,
      ← indicator_mul_netFlow_ge_iff N S x f]
    constructor
    · rintro ⟨hAf, hf0⟩
      refine ⟨fun e ↦ ⟨hf0 e, ?_⟩, fun v ↦ ?_⟩
      · have he := hAf (.inl e); rw [hrow_e] at he; exact neg_le_neg_iff.mp he
      · by_cases hv0 : v ∈ V₀
        · have hv := hAf (.inr ⟨v, hv0⟩); rwa [hrow_v ⟨v, hv0⟩ f] at hv
        · rw [netFlow_eq_zero_of_notMem_activeVertices N hv0, mul_zero]
          split_ifs with hvS <;> [exact neg_nonpos.mpr (hx v hvS); exact le_rfl]
    · rintro ⟨hcap, hv_ge⟩
      refine ⟨fun r ↦ ?_, fun e ↦ (hcap e).1⟩
      rcases r with e | ⟨v, hv0⟩
      · rw [hrow_e]; exact neg_le_neg (hcap e).2
      · rw [hrow_v ⟨v, hv0⟩ f]; exact hv_ge v
  let c : E → ℝ := fun e ↦ -netCoeff N N.sink e
  have hc_dot : ∀ f : E → ℝ, c ⬝ᵥ f = -netFlow N f N.sink := fun f ↦ by
    change (fun e ↦ -netCoeff N N.sink e) ⬝ᵥ f = -netFlow N f N.sink
    rw [← Pi.neg_def, neg_dotProduct, netCoeff_dotProduct]
  rcases hbdd with ⟨M, hM⟩
  have hbdd_below :
      BddBelow ((c ⬝ᵥ ·) '' {f : E → ℝ | LinearProgramming.IsIneqPrimalFeasible A b f}) := by
    refine ⟨-M, ?_⟩
    rintro _ ⟨f, hf, rfl⟩
    dsimp only; rw [hc_dot]
    exact neg_le_neg (hM ⟨f, (hfeas_iff f).mp hf, rfl⟩)
  obtain ⟨f, _, hf_opt, _, _⟩ :=
    LinearProgramming.exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_bddBelow
      ⟨0, (hfeas_iff 0).mpr (isFeasibleFlow_zero N hx)⟩ hbdd_below
  rw [LinearProgramming.isIneqPrimalOptimal_iff] at hf_opt
  have hf_feas : IsFeasibleFlow N S x f := (hfeas_iff f).mp hf_opt.1
  refine ⟨f, hf_feas, le_antisymm (hf_feas.netFlow_sink_le_maxFlowValue ⟨M, hM⟩) ?_⟩
  refine csSup_le ⟨netFlow N f N.sink, f, hf_feas, rfl⟩ ?_
  rintro _ ⟨g, hg, rfl⟩
  have hle := hf_opt.2 g ((hfeas_iff g).mpr hg)
  rw [hc_dot, hc_dot] at hle
  exact neg_le_neg_iff.mp hle

/-- The maximum generalized flow value is nonnegative whenever supplies on `S` are nonnegative. -/
theorem maxFlowValue_nonneg (N : GeneralizedFlowNetwork V E) {S : Set V} {x : V → ℝ}
    (hx : ∀ v ∈ S, 0 ≤ x v) : 0 ≤ maxFlowValue N S x := by
  by_cases hbdd : BddAbove {val : ℝ | ∃ f, IsFeasibleFlow N S x f ∧ netFlow N f N.sink = val}
  · simpa using (isFeasibleFlow_zero N hx).netFlow_sink_le_maxFlowValue hbdd
  · rw [maxFlowValue_def, Real.sSup_of_not_bddAbove hbdd]

/-- Monotonicity of maximum generalized flow value with respect to supply vectors on `S`. -/
theorem maxFlowValue_mono (N : GeneralizedFlowNetwork V E) {S : Set V} {x₁ x₂ : V → ℝ}
    (hx₁ : ∀ v ∈ S, 0 ≤ x₁ v) (hle : ∀ v ∈ S, x₁ v ≤ x₂ v) :
    maxFlowValue N S x₁ ≤ maxFlowValue N S x₂ := by
  refine csSup_le ⟨0, 0, isFeasibleFlow_zero N hx₁, netFlow_zero N N.sink⟩ ?_
  rintro _ ⟨f, hf, rfl⟩
  exact (hf.mono_supply hle).netFlow_sink_le_maxFlowValue (bddAbove_flowValues N S x₂)

/-- Concavity of `x ↦ maxFlowValue N S x` on the cone `{x | ∀ v ∈ S, 0 ≤ x v}`. -/
theorem concaveOn_maxFlowValue (N : GeneralizedFlowNetwork V E) (S : Set V)
    (hbdd : ∀ x, (∀ v ∈ S, 0 ≤ x v) →
      BddAbove {val : ℝ | ∃ f, IsFeasibleFlow N S x f ∧ netFlow N f N.sink = val}) :
    ConcaveOn ℝ {x : V → ℝ | ∀ v ∈ S, 0 ≤ x v} (maxFlowValue N S) := by
  refine ⟨fun x₁ hx₁ x₂ hx₂ a b ha hb _ v hv ↦
      add_nonneg (mul_nonneg ha (hx₁ v hv)) (mul_nonneg hb (hx₂ v hv)),
    fun x₁ hx₁ x₂ hx₂ a b ha hb hab ↦ ?_⟩
  obtain ⟨f₁, hf₁, hval₁⟩ := exists_isOptimalFlow N S x₁ hx₁ (hbdd x₁ hx₁)
  obtain ⟨f₂, hf₂, hval₂⟩ := exists_isOptimalFlow N S x₂ hx₂ (hbdd x₂ hx₂)
  have hcomb : ∀ v ∈ S, 0 ≤ (a • x₁ + b • x₂) v := fun v hv ↦
    add_nonneg (mul_nonneg ha (hx₁ v hv)) (mul_nonneg hb (hx₂ v hv))
  have hsink : netFlow N (a • f₁ + b • f₂) N.sink =
      a • maxFlowValue N S x₁ + b • maxFlowValue N S x₂ := by
    simp only [netFlow_add, netFlow_smul, smul_eq_mul, hval₁, hval₂]
  exact hsink ▸ (hf₁.convex hf₂ ha hb hab).netFlow_sink_le_maxFlowValue (hbdd _ hcomb)

end MaxFlowValue

/-! ### Farkas linear bound at `0`, segment continuity, and sequential attainment -/

section ContinuityAndAttainment

variable {V E : Type*} [Fintype E] [DecidableEq V]

private noncomputable def flowMatrix (N : GeneralizedFlowNetwork V E) (S : Set V) :
    Matrix (↥S ⊕ E ⊕ E ⊕ ↥(activeVertices N)) (↥S ⊕ E) ℝ := by
  classical
  exact Matrix.of fun r c ↦ match r, c with
    | .inl v, .inl u => if v = u then -1 else 0
    | .inl _, .inr _ => 0
    | .inr (.inl e'), .inl _ => 0
    | .inr (.inl e'), .inr e => if e' = e then -1 else 0
    | .inr (.inr (.inl e')), .inl _ => 0
    | .inr (.inr (.inl e')), .inr e => if e' = e then 1 else 0
    | .inr (.inr (.inr v)), .inl u => if (v : V) = (u : V) then -1 else 0
    | .inr (.inr (.inr v)), .inr e =>
        Set.indicator (S ∪ {N.sink}ᶜ) (fun _ ↦ (-1 : ℝ)) (v : V) * netCoeff N (v : V) e

private noncomputable def flowRhs (N : GeneralizedFlowNetwork V E) (S : Set V) :
    ↥S ⊕ E ⊕ E ⊕ ↥(activeVertices N) → ℝ := Sum.elim 0 (Sum.elim 0 (Sum.elim N.cap 0))

private lemma sum_sub_ite_eq_neg_extend (S : Set V) [Fintype S] (x_S : S → ℝ) (v : V) :
    (∑ u : S, (if v = (u : V) then (-1 : ℝ) else 0) * x_S u) =
      -Function.extend Subtype.val x_S 0 v := by
  by_cases hv : v ∈ S
  · have heq : ∀ u : S, (if v = (u : V) then (-1 : ℝ) else 0) * x_S u =
        if (⟨v, hv⟩ : S) = u then -x_S u else 0 := fun u ↦ by
      by_cases h : (⟨v, hv⟩ : S) = u
      · have h' : v = (u : V) := congrArg Subtype.val h
        simp only [h', ↓reduceIte, neg_mul, one_mul]
      · have h' : v ≠ (u : V) := fun heq ↦ h (Subtype.ext heq)
        simp only [h, h', ↓reduceIte, zero_mul]
    simp_rw [heq, Finset.sum_ite_eq, Finset.mem_univ]
    simp [Subtype.val_injective.extend_apply x_S 0 ⟨v, hv⟩]
  · have hne : ¬ ∃ u : S, (u : V) = v := fun ⟨u, hu⟩ ↦ hv (hu ▸ u.2)
    simp only [Function.extend_apply' (f := Subtype.val) x_S 0 v hne, Pi.zero_apply, neg_zero]
    exact Finset.sum_eq_zero fun u _ ↦ by have huv : v ≠ (u : V) := fun h ↦ hv (h ▸ u.2); simp [huv]

omit [Fintype E] [DecidableEq V] in
private lemma extend_eq_zero_of_forall (S : Set V) (g : S → ℝ) (hg : ∀ v, g v = 0) :
    Function.extend Subtype.val g 0 = 0 := by
  ext v; by_cases hv : v ∈ S
  · rw [Subtype.val_injective.extend_apply g 0 ⟨v, hv⟩, hg ⟨v, hv⟩, Pi.zero_apply]
  · rw [Function.extend_apply' (f := Subtype.val) g 0 v (fun ⟨u, hu⟩ ↦ hv (hu ▸ u.2)),
      Pi.zero_apply]

private lemma flowMatrix_mulVec_le_iff (N : GeneralizedFlowNetwork V E) (S : Set V) [Fintype S]
    (x_S : S → ℝ) (f : E → ℝ) :
    (flowMatrix N S *ᵥ Sum.elim x_S f ≤ flowRhs N S) ↔
      (∀ v : S, 0 ≤ x_S v) ∧ IsFeasibleFlow N S (Function.extend Subtype.val x_S 0) f := by
  classical
  let x : V → ℝ := Function.extend Subtype.val x_S 0
  have hrow_v : ∀ v : activeVertices N,
      (flowMatrix N S *ᵥ Sum.elim x_S f) (.inr (.inr (.inr v))) ≤
        flowRhs N S (.inr (.inr (.inr v))) ↔
        (if (v : V) ∈ S then -x (v : V) else 0) ≤
          Set.indicator (S ∪ {N.sink}ᶜ) (fun _ ↦ (1 : ℝ)) (v : V) * netFlow N f (v : V) := by
    intro v
    simp only [flowMatrix, flowRhs, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply]
    rw [sum_sub_ite_eq_neg_extend]
    have hnet : (∑ e : E, Set.indicator (S ∪ {N.sink}ᶜ) (fun _ ↦ (-1 : ℝ)) (v : V) *
        netCoeff N (v : V) e * f e) =
        -(Set.indicator (S ∪ {N.sink}ᶜ) (fun _ ↦ (1 : ℝ)) (v : V) * netFlow N f (v : V)) := by
      rw [← netCoeff_dotProduct, dotProduct, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      by_cases hv : (v : V) ∈ S ∪ {N.sink}ᶜ <;> simp [hv]
    rw [hnet]
    by_cases hvS : (v : V) ∈ S
    · simp only [hvS, ↓reduceIte]; constructor <;> intro h <;> linarith
    · have hne : ¬ ∃ u : S, (u : V) = v := fun ⟨u, hu⟩ ↦ hvS (hu ▸ u.2)
      have hxv : Function.extend Subtype.val x_S 0 v = 0 :=
        Function.extend_apply' (f := Subtype.val) x_S 0 v hne
      dsimp only [x]; simp only [hvS, ↓reduceIte, hxv]; constructor <;> intro h <;> linarith
  rw [isFeasibleFlow_iff, ← indicator_mul_netFlow_ge_iff N S x f]
  constructor
  · intro h
    have hx0 : ∀ v : S, 0 ≤ x_S v := fun v ↦ by
      simpa [flowMatrix, flowRhs, Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using h (.inl v)
    refine ⟨hx0, fun e ↦ ⟨?_, ?_⟩, fun v ↦ ?_⟩
    · simpa [flowMatrix, flowRhs, Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using
        h (.inr (.inl e))
    · simpa [flowMatrix, flowRhs, Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using
        h (.inr (.inr (.inl e)))
    · by_cases hv0 : v ∈ activeVertices N
      · exact (hrow_v ⟨v, hv0⟩).mp (h (.inr (.inr (.inr ⟨v, hv0⟩))))
      · rw [netFlow_eq_zero_of_notMem_activeVertices N hv0, mul_zero]
        split_ifs with hvS
        · change -Function.extend Subtype.val x_S 0 v ≤ 0
          rw [Subtype.val_injective.extend_apply x_S 0 ⟨v, hvS⟩]
          exact neg_nonpos.mpr (hx0 ⟨v, hvS⟩)
        · exact le_rfl
  · rintro ⟨hx0, hcap, hv_ge⟩ r
    rcases r with v | e | e | ⟨v, hv0⟩
    · simpa [flowMatrix, flowRhs, Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using hx0 v
    · simpa [flowMatrix, flowRhs, Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using (hcap e).1
    · simpa [flowMatrix, flowRhs, Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using (hcap e).2
    · exact (hrow_v ⟨v, hv0⟩).mpr (hv_ge v)

private lemma flowMatrix_mulVec_le_of_isFeasibleFlow (N : GeneralizedFlowNetwork V E)
    (S : Set V) [Fintype S] {x : V → ℝ} {f : E → ℝ} (hx : ∀ v ∈ S, 0 ≤ x v)
    (hf : IsFeasibleFlow N S x f) :
    flowMatrix N S *ᵥ Sum.elim (fun v : S ↦ x v.1) f ≤ flowRhs N S := by
  rw [flowMatrix_mulVec_le_iff]
  refine ⟨fun v ↦ hx v.1 v.2, hf.1, fun v hvS ↦ ?_, hf.2.2⟩
  rw [Subtype.val_injective.extend_apply (fun u : S ↦ x u.1) 0 ⟨v, hvS⟩]
  exact hf.supply_le_netFlow hvS

/-- **Farkas linear bound at `0`**: if `maxFlowValue N S 0 = 0`, there exists `C ≥ 0` such that
`maxFlowValue N S x ≤ C * ∑ v ∈ S.toFinset, x v` for all `x` nonnegative on `S`. -/
theorem maxFlowValue_le_mul_sum (N : GeneralizedFlowNetwork V E) (S : Set V) [Fintype S]
    (hzero : maxFlowValue N S 0 = 0)
    (hbdd : ∀ x, (∀ v ∈ S, 0 ≤ x v) →
      BddAbove {val : ℝ | ∃ f, IsFeasibleFlow N S x f ∧ netFlow N f N.sink = val}) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ x : V → ℝ, (∀ v ∈ S, 0 ≤ x v) → maxFlowValue N S x ≤ C * ∑ v ∈ S.toFinset, x v := by
  let A : Matrix ((↥S ⊕ E ⊕ E ⊕ ↥(activeVertices N)) ⊕ Unit) (↥S ⊕ E) ℝ :=
    Matrix.of fun r c ↦ match r, c with
      | .inl r₀, c => flowMatrix N S r₀ c
      | .inr (), .inl _ => 1
      | .inr (), .inr _ => 0
  let b : (↥S ⊕ E ⊕ E ⊕ ↥(activeVertices N)) ⊕ Unit → ℝ := Sum.elim (flowRhs N S) (fun _ ↦ 0)
  let obj : ↥S ⊕ E → ℝ := Sum.elim 0 (netCoeff N N.sink)
  have hobj : ∀ x_S : S → ℝ, ∀ f : E → ℝ, obj ⬝ᵥ Sum.elim x_S f = netFlow N f N.sink :=
    fun x_S f ↦ by simp [obj, dotProduct, Fintype.sum_sum_type, ← netCoeff_dotProduct]
  have hne : ∃ z : ↥S ⊕ E → ℝ, A *ᵥ z ≤ b := by
    refine ⟨Sum.elim 0 0, fun r ↦ ?_⟩
    rcases r with r₀ | ⟨⟩
    · simpa [A, b, Matrix.mulVec, dotProduct] using
        flowMatrix_mulVec_le_of_isFeasibleFlow N S (x := 0) (f := 0)
          (fun _ _ ↦ le_rfl) (isFeasibleFlow_zero N fun _ _ ↦ le_rfl) r₀
    · simp [A, b, Matrix.mulVec, dotProduct]
  have hvalid : ∀ z : ↥S ⊕ E → ℝ, A *ᵥ z ≤ b → obj ⬝ᵥ z ≤ 0 := by
    rintro z hz
    have hsplit : z = Sum.elim (fun v : S ↦ z (.inl v)) (fun e : E ↦ z (.inr e)) := by
      ext c; rcases c with v | e <;> rfl
    rw [hsplit] at hz ⊢
    obtain ⟨hx_pos, hf_feas⟩ := (flowMatrix_mulVec_le_iff N S _ _).mp fun r₀ ↦ by
      simpa [A, b, Matrix.mulVec, dotProduct] using hz (.inl r₀)
    have hsum_nonpos : (∑ v : S, z (.inl v)) ≤ 0 := by
      simpa [A, b, Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using hz (.inr ())
    have hx_eq_zero : ∀ v : S, z (.inl v) = 0 := fun v ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦ hx_pos u).mp
        (le_antisymm hsum_nonpos (Finset.sum_nonneg fun u _ ↦ hx_pos u)) v (Finset.mem_univ v)
    rw [extend_eq_zero_of_forall S _ hx_eq_zero] at hf_feas
    rw [hobj]
    exact (hf_feas.netFlow_sink_le_maxFlowValue (hbdd 0 fun _ _ ↦ le_rfl)).trans_eq hzero
  obtain ⟨w, hw0, hAw, hwb⟩ := (A.farkas_affine hne obj 0).mp hvalid
  refine ⟨w (.inr ()), hw0 (.inr ()), fun x hx ↦ ?_⟩
  refine csSup_le ⟨0, 0, isFeasibleFlow_zero N hx, netFlow_zero N N.sink⟩ ?_
  rintro _ ⟨f, hf, rfl⟩
  let x_S : S → ℝ := fun v ↦ x v.1
  let z : ↥S ⊕ E → ℝ := Sum.elim x_S f
  have hdot_le : (∑ r₀, w (.inl r₀) * (flowMatrix N S *ᵥ z) r₀) ≤ 0 := by
    calc (∑ r₀, w (.inl r₀) * (flowMatrix N S *ᵥ z) r₀)
        ≤ ∑ r₀, w (.inl r₀) * flowRhs N S r₀ := Finset.sum_le_sum fun r₀ _ ↦
          mul_le_mul_of_nonneg_left
            (flowMatrix_mulVec_le_of_isFeasibleFlow N S hx hf r₀) (hw0 (.inl r₀))
      _ = w ⬝ᵥ b := by simp [b, dotProduct, Fintype.sum_sum_type]
      _ ≤ 0 := hwb
  have hidentity : netFlow N f N.sink =
      (∑ r₀, w (.inl r₀) * (flowMatrix N S *ᵥ z) r₀) + w (.inr ()) * ∑ v ∈ S.toFinset, x v := by
    have h1 : netFlow N f N.sink = w ⬝ᵥ (A *ᵥ z) := by
      rw [← hobj x_S f, ← hAw, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, dotProduct_comm]
    have h2 : w ⬝ᵥ (A *ᵥ z) =
        (∑ r₀, w (.inl r₀) * (flowMatrix N S *ᵥ z) r₀) + w (.inr ()) * (A *ᵥ z) (.inr ()) := by
      simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_unique]; congr 1
    have h3 : (A *ᵥ z) (.inr ()) = ∑ v ∈ S.toFinset, x v := by
      simp [A, z, x_S, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Set.toFinset]
    rw [h1, h2, h3]
  linarith

/-- Indicator-sum variant of `maxFlowValue_le_mul_sum` on finite vertex types without requiring
decidable membership in `S`. -/
theorem maxFlowValue_le_mul_sum_indicator [Fintype V] (N : GeneralizedFlowNetwork V E)
    (S : Set V) (hzero : maxFlowValue N S 0 = 0)
    (hbdd : ∀ x, (∀ v ∈ S, 0 ≤ x v) →
      BddAbove {val : ℝ | ∃ f, IsFeasibleFlow N S x f ∧ netFlow N f N.sink = val}) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ x : V → ℝ, (∀ v ∈ S, 0 ≤ x v) → maxFlowValue N S x ≤ C * ∑ v : V, S.indicator x v := by
  classical
  obtain ⟨C, hC0, hC⟩ := maxFlowValue_le_mul_sum N S hzero hbdd
  refine ⟨C, hC0, fun x hx ↦ ?_⟩
  have hsum : (∑ v ∈ S.toFinset, x v) = ∑ v : V, S.indicator x v := by
    rw [Finset.sum_indicator_eq_sum_filter]
    exact Finset.sum_congr (Finset.ext fun v ↦ by simp) fun _ _ ↦ rfl
  exact hsum ▸ hC x hx

/-- Conditional-sum variant of `maxFlowValue_le_mul_sum` on finite vertex types with decidable
membership in `S`. -/
theorem maxFlowValue_le_mul_sum_ite [Fintype V] (N : GeneralizedFlowNetwork V E) (S : Set V)
    [DecidablePred (· ∈ S)] (hzero : maxFlowValue N S 0 = 0)
    (hbdd : ∀ x, (∀ v ∈ S, 0 ≤ x v) →
      BddAbove {val : ℝ | ∃ f, IsFeasibleFlow N S x f ∧ netFlow N f N.sink = val}) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ x : V → ℝ, (∀ v ∈ S, 0 ≤ x v) →
        maxFlowValue N S x ≤ C * ∑ v : V, if v ∈ S then x v else 0 := by
  obtain ⟨C, hC0, hC⟩ := maxFlowValue_le_mul_sum_indicator N S hzero hbdd
  exact ⟨C, hC0, fun x hx ↦ by simpa only [Set.indicator_apply] using hC x hx⟩

private lemma maxFlowValue_eq_restrict_activeVertices (N : GeneralizedFlowNetwork V E)
    (S : Set V) {x : V → ℝ} (hx : ∀ v ∈ S, 0 ≤ x v) :
    maxFlowValue N S x =
      maxFlowValue N (S ∩ ↑(activeVertices N))
        (fun v ↦ if v ∈ activeVertices N then x v else 0) := by
  have hfeas : ∀ f : E → ℝ, IsFeasibleFlow N S x f ↔ IsFeasibleFlow N (S ∩ ↑(activeVertices N))
      (fun v ↦ if v ∈ activeVertices N then x v else 0) f := by
    intro f; rw [isFeasibleFlow_iff, isFeasibleFlow_iff]
    refine and_congr Iff.rfl ⟨fun ⟨hsup, hcons⟩ ↦ ⟨fun v ⟨hvS, hv0⟩ ↦ ?_, fun v hvS₀ hvt ↦ ?_⟩,
        fun ⟨hsup₀, hcons₀⟩ ↦ ⟨fun v hvS ↦ ?_, fun v hvS hvt ↦ ?_⟩⟩
    · have hv0' : v ∈ activeVertices N := hv0; simpa [hv0'] using hsup v hvS
    · by_cases hv0 : v ∈ activeVertices N
      · exact hcons v (fun hvS ↦ hvS₀ ⟨hvS, hv0⟩) hvt
      · rw [netFlow_eq_zero_of_notMem_activeVertices N hv0]
    · by_cases hv0 : v ∈ activeVertices N
      · have hv0' : v ∈ activeVertices N := hv0; simpa [hv0'] using hsup₀ v ⟨hvS, hv0⟩
      · rw [netFlow_eq_zero_of_notMem_activeVertices N hv0]; exact neg_nonpos.mpr (hx v hvS)
    · by_cases hv0 : v ∈ activeVertices N
      · exact hcons₀ v (fun ⟨hvS', _⟩ ↦ hvS hvS') hvt
      · rw [netFlow_eq_zero_of_notMem_activeVertices N hv0]
  simp only [maxFlowValue_def, hfeas]

/-- Continuity of `t ↦ maxFlowValue N S (t • x)` on `[0, 1]` whenever `maxFlowValue N S 0 = 0`
and `x` is nonnegative on `S`. -/
theorem continuousOn_maxFlowValue_smul (N : GeneralizedFlowNetwork V E) (S : Set V)
    (hzero : maxFlowValue N S 0 = 0)
    (hbdd : ∀ y, (∀ v ∈ S, 0 ≤ y v) →
      BddAbove {val : ℝ | ∃ f, IsFeasibleFlow N S y f ∧ netFlow N f N.sink = val})
    {x : V → ℝ} (hx : ∀ v ∈ S, 0 ≤ x v) :
    ContinuousOn (fun t : ℝ ↦ maxFlowValue N S (t • x)) (Set.Icc 0 1) := by
  classical
  let φ : ℝ → ℝ := fun t ↦ maxFlowValue N S (t • x)
  have hconc : ConcaveOn ℝ (Set.Icc 0 1) φ := by
    refine ⟨convex_Icc (0 : ℝ) 1, fun t₁ ht₁ t₂ ht₂ a b ha hb hab ↦ ?_⟩
    have hx₁ : ∀ v ∈ S, 0 ≤ (t₁ • x) v := fun v hv ↦ mul_nonneg ht₁.1 (hx v hv)
    have hx₂ : ∀ v ∈ S, 0 ≤ (t₂ • x) v := fun v hv ↦ mul_nonneg ht₂.1 (hx v hv)
    have hle := (concaveOn_maxFlowValue N S hbdd).2 hx₁ hx₂ ha hb hab
    have hcomb : a • (t₁ • x) + b • (t₂ • x) = (a * t₁ + b * t₂) • x := by
      ext v; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    simpa [φ, hcomb] using hle
  let S₀ : Set V := S ∩ ↑(activeVertices N)
  have hS₀_fin : S₀.Finite := (activeVertices N).finite_toSet.subset Set.inter_subset_right
  have hzero₀ : maxFlowValue N S₀ 0 = 0 := by
    have h0 := maxFlowValue_eq_restrict_activeVertices N S (x := 0) (fun _ _ ↦ le_rfl)
    have hzero_fn : (fun v : V ↦ if v ∈ activeVertices N then (0 : V → ℝ) v else 0) = 0 := by
      ext v; simp
    rw [hzero_fn] at h0; exact h0.symm.trans hzero
  obtain ⟨C, _, hC⟩ := @maxFlowValue_le_mul_sum V E _ _ N S₀ hS₀_fin.fintype hzero₀
    fun y _ ↦ bddAbove_flowValues N S₀ y
  have hcont0 : ContinuousWithinAt φ (Set.Ici 0) 0 := by
    rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt]
    have hφ0 : φ 0 = 0 := by simp [φ, hzero]
    rw [hφ0]
    let K : ℝ := C * ∑ v ∈ S₀.toFinset, x v
    have htend_hi : Filter.Tendsto (fun t : ℝ ↦ K * t) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simpa using (tendsto_const_nhds.mul continuousWithinAt_id :
        Filter.Tendsto (fun t : ℝ ↦ K * t) (nhdsWithin 0 (Set.Ioi 0)) (nhds (K * 0)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_hi ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact maxFlowValue_nonneg N fun v hv ↦ mul_nonneg ht.le (hx v hv)
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have htx : ∀ v ∈ S, 0 ≤ (t • x) v := fun v hv ↦ mul_nonneg ht.le (hx v hv)
      dsimp only [φ]; rw [maxFlowValue_eq_restrict_activeVertices N S htx]
      have hy₀ : ∀ v ∈ S₀, 0 ≤ (fun w ↦ if w ∈ activeVertices N then (t • x) w else 0) v := by
        intro v ⟨hvS, hv0⟩; have hv0' : v ∈ activeVertices N := hv0
        simpa [hv0'] using mul_nonneg ht.le (hx v hvS)
      have hle : (maxFlowValue N S₀ fun w ↦ if w ∈ activeVertices N then (t • x) w else 0) ≤
          C * ∑ v ∈ S₀.toFinset, if v ∈ activeVertices N then (t • x) v else 0 := by
        convert @hC _ hy₀
      have hsum : (∑ v ∈ S₀.toFinset, if v ∈ activeVertices N then (t • x) v else 0) =
          t * ∑ v ∈ S₀.toFinset, x v := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v hv ↦ ?_
        have hv0' : v ∈ activeVertices N := (Set.mem_toFinset.mp hv).2; simp [hv0']
      rw [hsum] at hle; rw [mul_comm t, ← mul_assoc] at hle; exact hle
  have hcont1 : ContinuousWithinAt φ (Set.Iic 1) 1 := by
    rw [← continuousWithinAt_Iio_iff_Iic, ContinuousWithinAt]
    obtain ⟨f₁, hf₁, hval₁⟩ := exists_isOptimalFlow N S x hx (hbdd x hx)
    have hφ1 : φ 1 = maxFlowValue N S x := by simp [φ]
    rw [hφ1]
    have htend_lo : Filter.Tendsto (fun t : ℝ ↦ t * maxFlowValue N S x)
        (nhdsWithin 1 (Set.Iio 1)) (nhds (maxFlowValue N S x)) := by
      simpa using Filter.Tendsto.mul
        (continuousWithinAt_id : ContinuousWithinAt id (Set.Iio (1 : ℝ)) 1)
        (tendsto_const_nhds : Filter.Tendsto (fun _ : ℝ ↦ maxFlowValue N S x)
          (nhdsWithin 1 (Set.Iio 1)) (nhds (maxFlowValue N S x)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' htend_lo tendsto_const_nhds ?_ ?_
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
      have htx : ∀ v ∈ S, 0 ≤ (t • x) v := fun v hv ↦ mul_nonneg ht.1.le (hx v hv)
      have htf := (hf₁.smul_unit ht.1.le ht.2.le).netFlow_sink_le_maxFlowValue (hbdd (t • x) htx)
      rwa [netFlow_smul, hval₁] at htf
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
      have htx : ∀ v ∈ S, 0 ≤ (t • x) v := fun v hv ↦ mul_nonneg ht.1.le (hx v hv)
      exact maxFlowValue_mono N htx fun v hv ↦ by
        simpa using mul_le_of_le_one_left (hx v hv) ht.2.le
  exact hconc.continuousOn_Icc hcont0 hcont1

private noncomputable def seqMatrix (N : GeneralizedFlowNetwork V E) (S : Set V) (p : V → ℝ) :
    Matrix ((↥S ⊕ E ⊕ E ⊕ ↥(activeVertices N)) ⊕ Unit ⊕ Unit) (↥S ⊕ E) ℝ :=
  Matrix.of fun r c ↦ match r, c with
    | .inl r₀, c => flowMatrix N S r₀ c
    | .inr (.inl ()), .inl _ => 0
    | .inr (.inl ()), .inr e => -netCoeff N N.sink e
    | .inr (.inr ()), .inl v => p v.1
    | .inr (.inr ()), .inr _ => 0

private noncomputable def seqRhs (N : GeneralizedFlowNetwork V E) (S : Set V) (r_M r_b : ℝ) :
    (↥S ⊕ E ⊕ E ⊕ ↥(activeVertices N)) ⊕ Unit ⊕ Unit → ℝ :=
  Sum.elim (flowRhs N S) (Sum.elim (fun _ ↦ -r_M) (fun _ ↦ r_b))

private lemma seqRhs_dotProduct (N : GeneralizedFlowNetwork V E) (S : Set V) [Fintype S]
    (w : (↥S ⊕ E ⊕ E ⊕ ↥(activeVertices N)) ⊕ Unit ⊕ Unit → ℝ) (r_M r_b : ℝ) :
    w ⬝ᵥ seqRhs N S r_M r_b = (∑ r₀, w (.inl r₀) * flowRhs N S r₀) +
      (w (.inr (.inl ())) * (-r_M) + w (.inr (.inr ())) * r_b) := by
  simp [seqRhs, dotProduct, Fintype.sum_sum_type]

private lemma seqMatrix_mulVec_le_iff (N : GeneralizedFlowNetwork V E) (S : Set V) [Fintype S]
    (p : V → ℝ) (r_M r_b : ℝ) :
    (∃ z : ↥S ⊕ E → ℝ, seqMatrix N S p *ᵥ z ≤ seqRhs N S r_M r_b) ↔
      ∃ (x' : V → ℝ) (f' : E → ℝ), (∀ v ∈ S, 0 ≤ x' v) ∧ IsFeasibleFlow N S x' f' ∧
        r_M ≤ netFlow N f' N.sink ∧ ∑ v ∈ S.toFinset, p v * x' v ≤ r_b := by
  have hrow_M : ∀ (x_S : S → ℝ) (f' : E → ℝ),
      (seqMatrix N S p *ᵥ Sum.elim x_S f') (.inr (.inl ())) = -netFlow N f' N.sink := by
    intro x_S f'
    simp only [seqMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type,
      Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero, zero_add, neg_mul,
      Finset.sum_neg_distrib]
    rw [← dotProduct, netCoeff_dotProduct]
  have hrow_b : ∀ (x_S : S → ℝ) (f' : E → ℝ),
      (seqMatrix N S p *ᵥ Sum.elim x_S f') (.inr (.inr ())) = ∑ v : S, p v.1 * x_S v :=
    fun x_S f' ↦ by simp [seqMatrix, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  constructor
  · rintro ⟨z, hz⟩
    let x_S : S → ℝ := fun v ↦ z (.inl v)
    let f' : E → ℝ := fun e ↦ z (.inr e)
    have hsplit : z = Sum.elim x_S f' := by ext c; rcases c with v | e <;> rfl
    rw [hsplit] at hz
    obtain ⟨hx_pos, hf_feas⟩ := (flowMatrix_mulVec_le_iff N S x_S f').mp fun r₀ ↦ by
      simpa [seqMatrix, seqRhs, Matrix.mulVec, dotProduct] using hz (.inl r₀)
    refine ⟨Function.extend Subtype.val x_S 0, f', fun v hv ↦ ?_, hf_feas, ?_, ?_⟩
    · rw [Subtype.val_injective.extend_apply x_S 0 ⟨v, hv⟩]; exact hx_pos ⟨v, hv⟩
    · have hM := hz (.inr (.inl ())); rw [hrow_M] at hM
      exact neg_le_neg_iff.mp (by simpa [seqRhs] using hM)
    · have hb := hz (.inr (.inr ())); rw [hrow_b] at hb
      have hsum : (∑ v ∈ S.toFinset, p v * Function.extend Subtype.val x_S 0 v) =
          ∑ v : S, p v.1 * x_S v := by
        simp only [Set.toFinset, Finset.sum_map, Function.Embedding.coe_subtype]
        exact Finset.sum_congr rfl fun v _ ↦ by rw [Subtype.val_injective.extend_apply x_S 0 v]
      rw [hsum]; simpa [seqRhs] using hb
  · rintro ⟨x', f', hx', hf', hM, hb⟩
    refine ⟨Sum.elim (fun v : S ↦ x' v.1) f', fun r ↦ ?_⟩
    rcases r with r₀ | ⟨⟨⟩ | ⟨⟩⟩
    · simpa [seqMatrix, seqRhs, Matrix.mulVec, dotProduct] using
        flowMatrix_mulVec_le_of_isFeasibleFlow N S hx' hf' r₀
    · rw [hrow_M]; simpa [seqRhs] using neg_le_neg hM
    · rw [hrow_b]
      have hsum : (∑ v : S, p v.1 * x' v.1) = ∑ v ∈ S.toFinset, p v * x' v := by simp [Set.toFinset]
      rw [hsum]; simpa [seqRhs] using hb

private lemma seqMatrix_dual_nonneg_of_feasible (N : GeneralizedFlowNetwork V E) (S : Set V)
    [Fintype S] (p : V → ℝ) {w : (↥S ⊕ E ⊕ E ⊕ ↥(activeVertices N)) ⊕ Unit ⊕ Unit → ℝ}
    (hw0 : 0 ≤ w) (hDw : (seqMatrix N S p)ᵀ *ᵥ w = 0)
    {x' : V → ℝ} {f' : E → ℝ} (hx' : ∀ v ∈ S, 0 ≤ x' v) (hf' : IsFeasibleFlow N S x' f')
    {r_M r_b : ℝ} (hM : r_M ≤ netFlow N f' N.sink) (hb : ∑ v ∈ S.toFinset, p v * x' v ≤ r_b) :
    0 ≤ w ⬝ᵥ seqRhs N S r_M r_b := by
  obtain ⟨z, hz⟩ := (seqMatrix_mulVec_le_iff N S p r_M r_b).mpr ⟨x', f', hx', hf', hM, hb⟩
  have hle : w ⬝ᵥ (seqMatrix N S p *ᵥ z) ≤ w ⬝ᵥ seqRhs N S r_M r_b :=
    Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hz i) (hw0 i)
  rwa [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hDw, zero_dotProduct] at hle

/-- **Polyhedral sequential attainment for generalized flows**: for any nonnegative weight vector
`p` on `S`, any sequence `x k` nonnegative on `S` whose weighted cost converges to `b` and whose
maximum generalized flow value converges to `M_val` admits a limit-attaining supply `x_star`
nonnegative on `S` with `maxFlowValue N S x_star = M_val` and weighted cost at most `b`. -/
theorem exists_attainment_of_tendsto (N : GeneralizedFlowNetwork V E) (S : Set V) [Fintype S]
    (hzero : maxFlowValue N S 0 = 0)
    (hbdd : ∀ x, (∀ v ∈ S, 0 ≤ x v) →
      BddAbove {val : ℝ | ∃ f, IsFeasibleFlow N S x f ∧ netFlow N f N.sink = val})
    {p : V → ℝ} (hp : ∀ v ∈ S, 0 ≤ p v) {b M_val : ℝ}
    {x : ℕ → V → ℝ} (hx : ∀ k v, v ∈ S → 0 ≤ x k v)
    (hlim_b : Filter.Tendsto (fun k ↦ ∑ v ∈ S.toFinset, p v * x k v) Filter.atTop (nhds b))
    (hlim_M : Filter.Tendsto (fun k ↦ maxFlowValue N S (x k)) Filter.atTop (nhds M_val)) :
    ∃ x_star : V → ℝ, (∀ v ∈ S, 0 ≤ x_star v) ∧
      maxFlowValue N S x_star = M_val ∧ ∑ v ∈ S.toFinset, p v * x_star v ≤ b := by
  have hdual_lim : ∃ z : ↥S ⊕ E → ℝ, seqMatrix N S p *ᵥ z ≤ seqRhs N S M_val b := by
    rw [(seqMatrix N S p).exists_mulVec_le_iff_not_exists_dual (seqRhs N S M_val b)]
    rintro ⟨w, hw0, hDw, hwb⟩
    have hnonneg_k : ∀ k : ℕ,
        0 ≤ w ⬝ᵥ seqRhs N S (maxFlowValue N S (x k)) (∑ v ∈ S.toFinset, p v * x k v) := by
      intro k
      obtain ⟨fk, hfk_feas, hfk_val⟩ := exists_isOptimalFlow N S (x k) (hx k) (hbdd (x k) (hx k))
      exact seqMatrix_dual_nonneg_of_feasible N S p hw0 hDw (hx k) hfk_feas hfk_val.ge le_rfl
    have htend : Filter.Tendsto
        (fun k ↦ w ⬝ᵥ seqRhs N S (maxFlowValue N S (x k)) (∑ v ∈ S.toFinset, p v * x k v))
        Filter.atTop (nhds (w ⬝ᵥ seqRhs N S M_val b)) := by
      simp_rw [seqRhs_dotProduct]
      exact tendsto_const_nhds.add
        ((tendsto_const_nhds.mul hlim_M.neg).add (tendsto_const_nhds.mul hlim_b))
    exact not_le.mpr hwb (ge_of_tendsto htend (Filter.Eventually.of_forall hnonneg_k))
  obtain ⟨x₀, f₀, hx₀, hf₀, hM₀, hb₀⟩ := (seqMatrix_mulVec_le_iff N S p M_val b).mp hdual_lim
  have hM_le : M_val ≤ maxFlowValue N S x₀ :=
    hM₀.trans (hf₀.netFlow_sink_le_maxFlowValue (hbdd x₀ hx₀))
  have hM_nonneg : 0 ≤ M_val :=
    ge_of_tendsto hlim_M (Filter.Eventually.of_forall fun k ↦ maxFlowValue_nonneg N (hx k))
  have hmem : M_val ∈ Set.Icc (maxFlowValue N S ((0 : ℝ) • x₀))
      (maxFlowValue N S ((1 : ℝ) • x₀)) := by simpa [hzero] using ⟨hM_nonneg, hM_le⟩
  obtain ⟨θ, ⟨hθ0, hθ1⟩, hθ_eq⟩ :=
    intermediate_value_Icc zero_le_one (continuousOn_maxFlowValue_smul N S hzero hbdd hx₀) hmem
  refine ⟨θ • x₀, fun v hv ↦ mul_nonneg hθ0 (hx₀ v hv), hθ_eq, ?_⟩
  have hle_sum : (∑ v ∈ S.toFinset, p v * (θ • x₀) v) ≤ ∑ v ∈ S.toFinset, p v * x₀ v := by
    refine Finset.sum_le_sum fun v hv ↦ ?_
    have hvS : v ∈ S := Set.mem_toFinset.mp hv
    simpa [Pi.smul_apply, smul_eq_mul, mul_left_comm] using
      mul_le_of_le_one_left (mul_nonneg (hp v hvS) (hx₀ v hvS)) hθ1
  exact hle_sum.trans hb₀

/-- Indicator-sum variant of `exists_attainment_of_tendsto` on finite vertex types without
requiring decidable membership in `S`. -/
theorem exists_attainment_of_tendsto_indicator [Fintype V] (N : GeneralizedFlowNetwork V E)
    (S : Set V) (hzero : maxFlowValue N S 0 = 0)
    (hbdd : ∀ x, (∀ v ∈ S, 0 ≤ x v) →
      BddAbove {val : ℝ | ∃ f, IsFeasibleFlow N S x f ∧ netFlow N f N.sink = val})
    {p : V → ℝ} (hp : ∀ v ∈ S, 0 ≤ p v) {b M_val : ℝ}
    {x : ℕ → V → ℝ} (hx : ∀ k v, v ∈ S → 0 ≤ x k v)
    (hlim_b : Filter.Tendsto (fun k ↦ ∑ v : V, S.indicator (fun w ↦ p w * x k w) v)
      Filter.atTop (nhds b))
    (hlim_M : Filter.Tendsto (fun k ↦ maxFlowValue N S (x k)) Filter.atTop (nhds M_val)) :
    ∃ x_star : V → ℝ, (∀ v ∈ S, 0 ≤ x_star v) ∧
      maxFlowValue N S x_star = M_val ∧ ∑ v : V, S.indicator (fun w ↦ p w * x_star w) v ≤ b := by
  classical
  have hsum : ∀ y : V → ℝ,
      (∑ v ∈ S.toFinset, p v * y v) = ∑ v : V, S.indicator (fun w ↦ p w * y w) v := fun y ↦ by
    rw [Finset.sum_indicator_eq_sum_filter]
    exact Finset.sum_congr (Finset.ext fun v ↦ by simp) fun _ _ ↦ rfl
  simp_rw [← hsum] at hlim_b ⊢
  exact exists_attainment_of_tendsto N S hzero hbdd hp hx hlim_b hlim_M

/-- Conditional-sum variant of `exists_attainment_of_tendsto` on finite vertex types with decidable
membership in `S`. -/
theorem exists_attainment_of_tendsto_ite [Fintype V] (N : GeneralizedFlowNetwork V E)
    (S : Set V) [DecidablePred (· ∈ S)] (hzero : maxFlowValue N S 0 = 0)
    (hbdd : ∀ x, (∀ v ∈ S, 0 ≤ x v) →
      BddAbove {val : ℝ | ∃ f, IsFeasibleFlow N S x f ∧ netFlow N f N.sink = val})
    {p : V → ℝ} (hp : ∀ v ∈ S, 0 ≤ p v) {b M_val : ℝ}
    {x : ℕ → V → ℝ} (hx : ∀ k v, v ∈ S → 0 ≤ x k v)
    (hlim_b : Filter.Tendsto (fun k ↦ ∑ v : V, if v ∈ S then p v * x k v else 0)
      Filter.atTop (nhds b))
    (hlim_M : Filter.Tendsto (fun k ↦ maxFlowValue N S (x k)) Filter.atTop (nhds M_val)) :
    ∃ x_star : V → ℝ, (∀ v ∈ S, 0 ≤ x_star v) ∧
      maxFlowValue N S x_star = M_val ∧ (∑ v : V, if v ∈ S then p v * x_star v else 0) ≤ b := by
  have hind : ∀ y : V → ℝ, (∑ v : V, if v ∈ S then p v * y v else 0) =
      ∑ v : V, S.indicator (fun w ↦ p w * y w) v :=
    fun y ↦ Finset.sum_congr rfl fun v _ ↦ (Set.indicator_apply S (fun w ↦ p w * y w) v).symm
  simp_rw [hind] at hlim_b ⊢
  exact exists_attainment_of_tendsto_indicator N S hzero hbdd hp hx hlim_b hlim_M

end ContinuityAndAttainment

/-! ### Nontrivial `Fin 3` positive and negative witnesses -/

section Witnesses

/-- Coupled 3-vertex, 3-edge generalized flow network with non-unit edge gains (`2`, `1/2`, `3`),
intermediate relay vertex `1`, and sink `2`. -/
noncomputable def witnessNetwork : GeneralizedFlowNetwork (Fin 3) (Fin 3) where
  src e := match e with | 0 => 0 | 1 => 1 | 2 => 0
  dst e := match e with | 0 => 1 | 1 => 2 | 2 => 2
  sink := 2
  cap e := match e with | 0 => 4 | 1 => 6 | 2 => 1
  gain e := match e with | 0 => 2 | 1 => 1 / 2 | 2 => 3
  cap_nonneg e := by fin_cases e <;> norm_num
  gain_pos e := by fin_cases e <;> norm_num

/-- Supply vector `(3, 0, 0)` on `Fin 3` for `witnessNetwork`. -/
noncomputable def witnessSupply : Fin 3 → ℝ := fun v ↦ if v = 0 then 3 else 0

private noncomputable def witnessFlow : Fin 3 → ℝ := fun e ↦ match e with | 0 => 2 | 1 => 4 | 2 => 1

/-- Positive `Fin 3` witness for `IsFeasibleFlow` on `witnessNetwork` attaining sink inflow `5`. -/
theorem exists_isFeasibleFlow_fin3 :
    ∃ f : Fin 3 → ℝ, IsFeasibleFlow witnessNetwork {0} witnessSupply f ∧
      netFlow witnessNetwork f witnessNetwork.sink = 5 := by
  refine ⟨witnessFlow, ⟨fun e ↦ ?_, fun v hv ↦ ?_, fun v hvS hvt ↦ ?_⟩, ?_⟩
  · fin_cases e <;> norm_num [witnessNetwork, witnessFlow]
  · simp only [Set.mem_singleton_iff] at hv; subst hv
    norm_num [witnessNetwork, witnessSupply, witnessFlow, netFlow_def, Fin.sum_univ_three]
  · fin_cases v
    · exact False.elim (hvS rfl)
    · norm_num [witnessNetwork, witnessFlow, netFlow_def, Fin.sum_univ_three]
    · exact False.elim (hvt rfl)
  · norm_num [witnessNetwork, witnessFlow, netFlow_def, Fin.sum_univ_three]

/-- Exact maximum generalized flow value `= 5` on `witnessNetwork`. -/
theorem maxFlowValue_witness_fin3 : maxFlowValue witnessNetwork {0} witnessSupply = 5 := by
  obtain ⟨f, hf, hval⟩ := exists_isFeasibleFlow_fin3
  refine le_antisymm (csSup_le ⟨5, f, hf, hval⟩ ?_)
    (hval ▸ hf.netFlow_sink_le_maxFlowValue (bddAbove_flowValues witnessNetwork _ _))
  rintro _ ⟨g, hg, rfl⟩
  have hsup : -3 ≤ netFlow witnessNetwork g 0 := hg.supply_le_netFlow rfl
  have hcons : 0 ≤ netFlow witnessNetwork g 1 := hg.zero_le_netFlow (by decide) (by decide)
  have hcap2 : g 2 ≤ 1 := hg.le_cap 2
  norm_num [witnessNetwork, netFlow_def, Fin.sum_univ_three] at hsup hcons ⊢; linarith

/-- Negative `Fin 3` witness for `IsFeasibleFlow` (edge capacity violation on edge `2`, while
satisfying supply and intermediate conservation). -/
theorem exists_not_isFeasibleFlow_cap_fin3 :
    ∃ f : Fin 3 → ℝ,
      (∀ v ∈ ({0} : Set (Fin 3)), -witnessSupply v ≤ netFlow witnessNetwork f v) ∧
      (∀ v, v ∉ ({0} : Set (Fin 3)) → v ≠ witnessNetwork.sink →
        0 ≤ netFlow witnessNetwork f v) ∧
      ¬ (∀ e, 0 ≤ f e ∧ f e ≤ witnessNetwork.cap e) ∧
      ¬ IsFeasibleFlow witnessNetwork {0} witnessSupply f := by
  refine ⟨fun e ↦ match e with | 0 => 0 | 1 => 0 | 2 => 2, fun v hv ↦ ?_,
    fun v hvS hvt ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · simp only [Set.mem_singleton_iff] at hv; subst hv
    norm_num [witnessNetwork, witnessSupply, netFlow_def, Fin.sum_univ_three]
  · fin_cases v
    · exact False.elim (hvS rfl)
    · norm_num [witnessNetwork, netFlow_def, Fin.sum_univ_three]
    · exact False.elim (hvt rfl)
  · have h2 := (h 2).2; norm_num [witnessNetwork] at h2
  · have h2 := h.le_cap 2; norm_num [witnessNetwork] at h2

/-- Negative `Fin 3` witness for `IsFeasibleFlow` (intermediate conservation violation at vertex
`1`, while satisfying capacity and supply bounds). -/
theorem exists_not_isFeasibleFlow_conservation_fin3 :
    ∃ f : Fin 3 → ℝ,
      (∀ e, 0 ≤ f e ∧ f e ≤ witnessNetwork.cap e) ∧
      (∀ v ∈ ({0} : Set (Fin 3)), -witnessSupply v ≤ netFlow witnessNetwork f v) ∧
      netFlow witnessNetwork f 1 < 0 ∧
      ¬ IsFeasibleFlow witnessNetwork {0} witnessSupply f := by
  refine ⟨fun e ↦ match e with | 0 => 1 | 1 => 3 | 2 => 0, fun e ↦ ?_, fun v hv ↦ ?_,
    ?_, fun h ↦ ?_⟩
  · fin_cases e <;> norm_num [witnessNetwork]
  · simp only [Set.mem_singleton_iff] at hv; subst hv
    norm_num [witnessNetwork, witnessSupply, netFlow_def, Fin.sum_univ_three]
  · norm_num [witnessNetwork, netFlow_def, Fin.sum_univ_three]
  · have hcons := h.zero_le_netFlow (v := (1 : Fin 3)) (by decide) (by decide)
    norm_num [witnessNetwork, netFlow_def, Fin.sum_univ_three] at hcons

/-- 3-vertex network containing a positive-capacity gain cycle `(0, 1, 0)` with product gain `4`,
giving positive sink inflow even at zero supply. -/
noncomputable def gainCycleNetwork : GeneralizedFlowNetwork (Fin 3) (Fin 3) where
  src e := match e with | 0 => 0 | 1 => 1 | 2 => 1
  dst e := match e with | 0 => 1 | 1 => 0 | 2 => 2
  sink := 2
  cap _ := 1
  gain e := match e with | 0 => 2 | 1 => 2 | 2 => 1
  cap_nonneg _ := zero_le_one
  gain_pos e := by fin_cases e <;> norm_num

/-- Sharpness witness on `Fin 3`: when `maxFlowValue N S 0 > 0` (via a positive-capacity gain
cycle), no linear bound `maxFlowValue N S x ≤ C * ∑ v ∈ S.toFinset, x v` holds at `x = 0`. -/
theorem exists_not_maxFlowValue_le_mul_sum_of_pos_zero_fin3 :
    ¬ ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Fin 3 → ℝ, (∀ v ∈ ({0} : Set (Fin 3)), 0 ≤ x v) →
      maxFlowValue gainCycleNetwork {0} x ≤ C * ∑ v ∈ ({0} : Set (Fin 3)).toFinset, x v := by
  rintro ⟨C, _, hC⟩
  have hf : IsFeasibleFlow gainCycleNetwork {0} 0 (fun _ ↦ 1 / 2) := by
    refine ⟨fun e ↦ ⟨by norm_num, by norm_num [gainCycleNetwork]⟩, fun v hv ↦ ?_,
      fun v hvS hvt ↦ ?_⟩
    · simp only [Set.mem_singleton_iff] at hv; subst hv
      norm_num [gainCycleNetwork, netFlow_def, Fin.sum_univ_three]
    · fin_cases v
      · exact False.elim (hvS rfl)
      · norm_num [gainCycleNetwork, netFlow_def, Fin.sum_univ_three]
      · exact False.elim (hvt rfl)
  have hval : 1 / 2 ≤ maxFlowValue gainCycleNetwork {0} 0 := by
    have hle := hf.netFlow_sink_le_maxFlowValue (bddAbove_flowValues gainCycleNetwork _ _)
    norm_num [gainCycleNetwork, netFlow_def, Fin.sum_univ_three] at hle; exact hle
  have h0 := hC 0 (fun _ _ ↦ le_rfl); simp at h0; linarith

end Witnesses

end PaperLib.GeneralizedFlow
