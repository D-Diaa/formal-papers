module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import TauCeti.Combinatorics.Network.MixedCapacity

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Vertex-Split Interdiction Networks and Bilinear-Reduced Cut Duals

Bilinear-reduced min-cut dual LP and multi-period phase collapse over
`TauCeti.Combinatorics.Network.MixedCapacity`, verified under standard Lean axioms.

## Main declarations

- **Effective interdiction capacities**: `effectiveArcCap`, `effectiveArcCap_def`,
  `effectiveArcCap_apply`, `effectiveArcCap_nonneg`, `effectiveVertCap`, `effectiveVertCap_def`,
  `effectiveVertCap_apply`, `effectiveVertCap_nonneg`.
- **Bilinear-reduced min-cut dual LP**: `IsReducedDualFeasible`, `isReducedDualFeasible_def`,
  `isReducedDualFeasible_iff`, `reducedDualObj`, `reducedDualObj_def`, `reducedDualObj_apply`,
  `reducedDualObj_nonneg`.
- **Weak duality, strong duality & optimal values**: `interdictionMaxFlow`,
  `interdictionMaxFlow_def`, `interdictionMaxFlow_apply`, `le_interdictionMaxFlow`,
  `interdictionMaxFlow_le`, `reducedDualValue`, `reducedDualValue_def`, `reducedDualValue_apply`,
  `reduced_dual_weak_duality`, `exists_binary_reducedDual_eq`, `reducedDualValue_le`,
  `le_reducedDualValue`, `reducedDualValue_eq_interdictionMaxFlow`.
- **Multi-period phase-collapsed dual equivalence**: `phaseAvgDual`, `phaseAvgDual_def`,
  `phaseAvg_isReducedDualFeasible`, `phaseIndex`, `phaseIndex_mem`, `phaseIndex_eq_of_mem`,
  `phaseExtendDual`, `phaseExtendDual_def`, `phaseExtend_isReducedDualFeasible`,
  `sum_phaseAvg_reducedDualObj`, `sum_phaseExtend_reducedDualObj`,
  `sum_interdictionMaxFlow_eq_sum_phase`.
- **Non-vacuity & sharpness witnesses**: `exists_reducedDual_duality_witness`,
  `exists_reducedDual_sharpness_no_guard`.
-/

public section
namespace Optimization.NetworkInterdiction
open Finset TauCeti
universe u v w

/-! ### 1. Effective interdiction capacities -/
section EffectiveCapacities
variable {V : Type u} {Q : V → V → Type v}
/-- Effective arc capacities `cap e * ζ e` under arc-activation indicators `ζ`. -/
def effectiveArcCap (cap ζ : Assignment Q ℝ) : Assignment Q ℝ := fun _ _ e ↦ cap e * ζ e

lemma effectiveArcCap_def (cap ζ : Assignment Q ℝ) :
    effectiveArcCap cap ζ = fun _ _ e ↦ cap e * ζ e := by rfl

@[simp, grind =] lemma effectiveArcCap_apply (cap ζ : Assignment Q ℝ) {x y : V} (e : Q x y) :
    effectiveArcCap cap ζ e = cap e * ζ e := by rfl

/-- Effective arc capacities are nonnegative when `cap` and `ζ` are nonnegative. -/
lemma effectiveArcCap_nonneg {cap ζ : Assignment Q ℝ} (hcap : 0 ≤ cap) (hζ : 0 ≤ ζ) :
    0 ≤ effectiveArcCap cap ζ := fun _ _ e ↦ mul_nonneg (hcap _ _ e) (hζ _ _ e)

/-- Effective internal-vertex capacities `uVert v * (1 - γ v) + uBoost v * η v`. -/
def effectiveVertCap (uVert uBoost γ η : V → ℝ) (v : V) : ℝ := uVert v * (1 - γ v) + uBoost v * η v

lemma effectiveVertCap_def (uVert uBoost γ η : V → ℝ) :
    effectiveVertCap uVert uBoost γ η = fun v ↦ uVert v * (1 - γ v) + uBoost v * η v := by rfl

@[simp, grind =] lemma effectiveVertCap_apply (uVert uBoost γ η : V → ℝ) (v : V) :
    effectiveVertCap uVert uBoost γ η v = uVert v * (1 - γ v) + uBoost v * η v := by rfl

/-- Effective vertex capacity is nonnegative when `0 ≤ uVert v, uBoost v`, `γ v ≤ 1`, `0 ≤ η v`. -/
lemma effectiveVertCap_nonneg {uVert uBoost γ η : V → ℝ} {v : V} (huV : 0 ≤ uVert v) (huB : 0 ≤
    uBoost v) (hγ : γ v ≤ 1) (hη : 0 ≤ η v) : 0 ≤ effectiveVertCap uVert uBoost γ η v :=
  add_nonneg (mul_nonneg huV (sub_nonneg.mpr hγ)) (mul_nonneg huB hη)
end EffectiveCapacities

/-! ### 2. Bilinear-reduced min-cut dual LP -/
section ReducedDualLP
variable {V : Type u} {Q : V → V → Type v}
/-- Feasibility predicate for the bilinear-reduced min-cut dual LP. -/
def IsReducedDualFeasible (s t : V) (γ : V → ℝ) (ζ : Assignment Q ℝ) (πPos πNeg : V → ℝ)
    (θArc : Assignment Q ℝ) (θVert : V → ℝ) : Prop := πPos s = 1 ∧ πNeg s = 1 ∧ πPos t = 0 ∧
  πNeg t = 0 ∧ (∀ x y (e : Q x y), ζ e - 1 ≤ πPos y - πNeg x + θArc e) ∧ (∀ v, v ≠ s → v ≠ t →
  -γ v ≤ πNeg v - πPos v + θVert v) ∧ 0 ≤ θArc ∧ (∀ v, v ≠ s → v ≠ t → 0 ≤ θVert v)

lemma isReducedDualFeasible_def (s t : V) (γ : V → ℝ) (ζ : Assignment Q ℝ) (πPos πNeg : V → ℝ)
    (θArc : Assignment Q ℝ) (θVert : V → ℝ) : IsReducedDualFeasible s t γ ζ πPos πNeg θArc θVert =
      (πPos s = 1 ∧ πNeg s = 1 ∧ πPos t = 0 ∧ πNeg t = 0 ∧ (∀ x y (e : Q x y), ζ e - 1 ≤ πPos y -
      πNeg x + θArc e) ∧ (∀ v, v ≠ s → v ≠ t → -γ v ≤ πNeg v - πPos v + θVert v) ∧ 0 ≤ θArc ∧
      (∀ v, v ≠ s → v ≠ t → 0 ≤ θVert v)) := by rfl

@[simp, grind =] lemma isReducedDualFeasible_iff {s t : V} {γ : V → ℝ} {ζ : Assignment Q ℝ}
    {πPos πNeg : V → ℝ} {θArc : Assignment Q ℝ} {θVert : V → ℝ} : IsReducedDualFeasible s t γ ζ
      πPos πNeg θArc θVert ↔ πPos s = 1 ∧ πNeg s = 1 ∧ πPos t = 0 ∧ πNeg t = 0 ∧ (∀ x y (e : Q x y),
      ζ e - 1 ≤ πPos y - πNeg x + θArc e) ∧ (∀ v, v ≠ s → v ≠ t → -γ v ≤ πNeg v - πPos v +
      θVert v) ∧ 0 ≤ θArc ∧ (∀ v, v ≠ s → v ≠ t → 0 ≤ θVert v) := Iff.rfl
variable [Fintype V] [DecidableEq V] [∀ x y, Fintype (Q x y)]
/-- Objective value of the bilinear-reduced min-cut dual LP. -/
def reducedDualObj (s t : V) (cap : Assignment Q ℝ) (uVert uBoost η : V → ℝ) (θArc :
    Assignment Q ℝ) (θVert : V → ℝ) : ℝ := (univ.filter fun v : V ↦ v ≠ s ∧ v ≠ t).sum
  (fun v ↦ (uVert v + uBoost v * η v) * θVert v) + arrowSum (Q := Q) (fun _ _ e ↦ cap e * θArc e)
  univ univ

lemma reducedDualObj_def (s t : V) (cap : Assignment Q ℝ) (uVert uBoost η : V → ℝ) (θArc :
    Assignment Q ℝ) (θVert : V → ℝ) : reducedDualObj s t cap uVert uBoost η θArc θVert =
      (univ.filter fun v : V ↦ v ≠ s ∧ v ≠ t).sum (fun v ↦ (uVert v + uBoost v * η v) * θVert v) +
      arrowSum (Q := Q) (fun _ _ e ↦ cap e * θArc e) univ univ := by rfl

@[simp, grind =] lemma reducedDualObj_apply (s t : V) (cap : Assignment Q ℝ) (uVert uBoost η :
    V → ℝ) (θArc : Assignment Q ℝ) (θVert : V → ℝ) : reducedDualObj s t cap uVert uBoost η θArc
      θVert = (univ.filter fun v : V ↦ v ≠ s ∧ v ≠ t).sum (fun v ↦ (uVert v + uBoost v * η v) *
      θVert v) + arrowSum (Q := Q) (fun _ _ e ↦ cap e * θArc e) univ univ := by rfl

/-- Feasible reduced-dual solutions have nonnegative objective under nonnegative parameters. -/
lemma reducedDualObj_nonneg {s t : V} {cap : Assignment Q ℝ} {uVert uBoost γ η : V → ℝ} {ζ :
    Assignment Q ℝ} {πPos πNeg : V → ℝ} {θArc : Assignment Q ℝ} {θVert : V → ℝ} (hcap : 0 ≤ cap)
    (huV : ∀ v, v ≠ s → v ≠ t → 0 ≤ uVert v) (huB : ∀ v, v ≠ s → v ≠ t → 0 ≤ uBoost v) (hη : ∀ v,
      v ≠ s → v ≠ t → 0 ≤ η v) (hD : IsReducedDualFeasible s t γ ζ πPos πNeg θArc θVert) :
    0 ≤ reducedDualObj s t cap uVert uBoost η θArc θVert := by
  rw [reducedDualObj_apply]; refine add_nonneg (sum_nonneg fun v hv ↦ ?_) (arrowSum_nonneg
    (Q := Q) (fun _ _ e ↦ mul_nonneg (hcap _ _ e) (hD.2.2.2.2.2.2.1 _ _ e)) _ _)
  simp only [mem_filter, mem_univ, true_and] at hv; exact mul_nonneg (add_nonneg (huV v hv.1 hv.2)
    (mul_nonneg (huB v hv.1 hv.2) (hη v hv.1 hv.2))) (hD.2.2.2.2.2.2.2 v hv.1 hv.2)
end ReducedDualLP

/-! ### 3. Weak duality, strong duality, and optimal values -/
section Duality
variable {V : Type u} {Q : V → V → Type v} [Fintype V] [∀ x y, Fintype (Q x y)]
/-- Optimal interdiction maximum flow value `F*(γ, ζ, η)`. -/
noncomputable def interdictionMaxFlow (s t : V) (cap : Assignment Q ℝ) (uVert uBoost γ : V → ℝ)
    (ζ : Assignment Q ℝ) (η : V → ℝ) : ℝ := sSup ((fun f : Flow (effectiveArcCap cap ζ) s t ↦
  f.val) '' {f | f.RespectsVertexCapacity (effectiveVertCap uVert uBoost γ η)})

lemma interdictionMaxFlow_def (s t : V) (cap : Assignment Q ℝ) (uVert uBoost γ : V → ℝ) (ζ :
    Assignment Q ℝ) (η : V → ℝ) : interdictionMaxFlow s t cap uVert uBoost γ ζ η = sSup ((fun f :
      Flow (effectiveArcCap cap ζ) s t ↦ f.val) '' {f | f.RespectsVertexCapacity
      (effectiveVertCap uVert uBoost γ η)}) := by rfl

@[simp, grind =] lemma interdictionMaxFlow_apply (s t : V) (cap : Assignment Q ℝ) (uVert uBoost
    γ : V → ℝ) (ζ : Assignment Q ℝ) (η : V → ℝ) : interdictionMaxFlow s t cap uVert uBoost γ ζ η =
      sSup ((fun f : Flow (effectiveArcCap cap ζ) s t ↦ f.val) '' {f | f.RespectsVertexCapacity
      (effectiveVertCap uVert uBoost γ η)}) := by rfl
section
variable {s t : V} {cap : Assignment Q ℝ} {uVert uBoost γ η : V → ℝ} {ζ : Assignment Q ℝ}
/-- Any feasible interdiction flow has value at most `interdictionMaxFlow`. -/
theorem le_interdictionMaxFlow {f : Flow (effectiveArcCap cap ζ) s t} (hf :
    f.RespectsVertexCapacity (effectiveVertCap uVert uBoost γ η)) : f.val ≤ interdictionMaxFlow s t
    cap uVert uBoost γ ζ η := le_csSup ⟨∑ w, ∑ e : Q w t, effectiveArcCap cap ζ e, fun _ ⟨g, _, h⟩
  ↦ h ▸ (BoundedFlow.val_def g.toBoundedFlow).trans_le (excessAt_le_of_mem_Icc g.mem_Icc t)⟩
  ⟨f, hf, rfl⟩

/-- Upper bound for `interdictionMaxFlow` from a feasible flow and a uniform bound. -/
theorem interdictionMaxFlow_le {f₀ : Flow (effectiveArcCap cap ζ) s t} (hf₀ :
    f₀.RespectsVertexCapacity (effectiveVertCap uVert uBoost γ η)) {m : ℝ} (hm : ∀ f : Flow
      (effectiveArcCap cap ζ) s t, f.RespectsVertexCapacity (effectiveVertCap uVert uBoost γ η) →
      f.val ≤ m) : interdictionMaxFlow s t cap uVert uBoost γ ζ η ≤ m :=
  csSup_le ⟨f₀.val, f₀, hf₀, rfl⟩ fun _ ⟨f, hf, h⟩ ↦ h ▸ hm f hf
end
variable [DecidableEq V]
private lemma flow_val_eq_dual_telescope {s t : V} (hst : s ≠ t) {cap : Assignment Q ℝ}
    (f : Flow cap s t) {πPos πNeg : V → ℝ} (hsP : πPos s = 1) (hsN : πNeg s = 1) (htP : πPos t =
      0) (htN : πNeg t = 0) : f.val = (∑ x, ∑ y, ∑ e : Q x y, (πNeg x - πPos y) * f.toFun e) +
      (univ.filter fun v ↦ v ≠ s ∧ v ≠ t).sum (fun v ↦ (πPos v - πNeg v) * arrowSum f.toFun univ
      {v}) := by
  rw [show (∑ x, ∑ y, ∑ e : Q x y, (πNeg x - πPos y) * f.toFun e) = ∑ v, (πNeg v * arrowSum
      f.toFun {v} univ - πPos v * arrowSum f.toFun univ {v}) by
    simp only [sub_mul, sum_sub_distrib, arrowSum_def, sum_singleton, mul_sum]; congr 1
    exact sum_comm, sum_filter, ← sum_add_distrib]; symm; rw [Fintype.sum_eq_single s]
  · simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, add_zero, hsN, hsP, one_mul]
    rw [← neg_sub (arrowSum _ _ _), ← excessAt_eq_arrowSum_sub, f.excessAt_source, neg_neg]
  · intro v hv; rcases eq_or_ne v t with rfl | hvt; · simp [htN, htP]
    have hc := f.conserve v hv hvt; rw [excessAt_eq_arrowSum_sub, sub_eq_zero] at hc
    simp only [hv, hvt, ne_eq, not_false_eq_true, and_self, ↓reduceIte, hc]; ring

/-- Optimal value `D*(γ, ζ, η)` of the bilinear-reduced min-cut dual LP. -/
noncomputable def reducedDualValue (s t : V) (cap : Assignment Q ℝ) (uVert uBoost γ : V → ℝ)
    (ζ : Assignment Q ℝ) (η : V → ℝ) : ℝ := sInf {obj : ℝ | ∃ (πPos πNeg : V → ℝ)
  (θArc : Assignment Q ℝ) (θVert : V → ℝ), IsReducedDualFeasible s t γ ζ πPos πNeg θArc θVert ∧
  reducedDualObj s t cap uVert uBoost η θArc θVert = obj}

lemma reducedDualValue_def (s t : V) (cap : Assignment Q ℝ) (uVert uBoost γ : V → ℝ) (ζ :
    Assignment Q ℝ) (η : V → ℝ) : reducedDualValue s t cap uVert uBoost γ ζ η = sInf {obj : ℝ |
      ∃ (πPos πNeg : V → ℝ) (θArc : Assignment Q ℝ) (θVert : V → ℝ), IsReducedDualFeasible s t γ ζ
      πPos πNeg θArc θVert ∧ reducedDualObj s t cap uVert uBoost η θArc θVert = obj} := by rfl

@[simp, grind =] lemma reducedDualValue_apply (s t : V) (cap : Assignment Q ℝ) (uVert uBoost γ :
    V → ℝ) (ζ : Assignment Q ℝ) (η : V → ℝ) : reducedDualValue s t cap uVert uBoost γ ζ η = sInf
      {obj : ℝ | ∃ (πPos πNeg : V → ℝ) (θArc : Assignment Q ℝ) (θVert : V → ℝ),
      IsReducedDualFeasible s t γ ζ πPos πNeg θArc θVert ∧
      reducedDualObj s t cap uVert uBoost η θArc θVert = obj} := by rfl
section
variable {s t : V} {cap : Assignment Q ℝ} {uVert uBoost γ η : V → ℝ} {ζ : Assignment Q ℝ}
/-- **Weak duality** for the bilinear-reduced min-cut dual LP under `γ v * η v = 0`. -/
theorem reduced_dual_weak_duality (hst : s ≠ t) {πPos πNeg : V → ℝ} {θArc : Assignment Q ℝ}
    {θVert : V → ℝ} (hcap : 0 ≤ cap) (huVert : ∀ v, v ≠ s → v ≠ t → 0 ≤ uVert v) (hζ : ∀ x y
      (e : Q x y), ζ e = 0 ∨ ζ e = 1) (hγ : ∀ v, v ≠ s → v ≠ t → γ v = 0 ∨ γ v = 1) (hGuard : ∀ v,
      v ≠ s → v ≠ t → γ v * η v = 0) {f : Flow (effectiveArcCap cap ζ) s t} (hf :
      f.RespectsVertexCapacity (effectiveVertCap uVert uBoost γ η)) (hDual :
      IsReducedDualFeasible s t γ ζ πPos πNeg θArc θVert) :
    f.val ≤ reducedDualObj s t cap uVert uBoost η θArc θVert := by
  obtain ⟨hsP, hsN, htP, htN, hArc, hVert, hθA, hθV⟩ := hDual
  rw [flow_val_eq_dual_telescope hst f hsP hsN htP htN, reducedDualObj_apply, add_comm]
  refine add_le_add (sum_le_sum fun v hv ↦ ?_) ?_
  · simp only [mem_filter, mem_univ, true_and] at hv
    have hin := hf.le hv.1 hv.2; have hin0 := arrowSum_nonneg f.mem_Icc.1 univ {v}
    rcases hγ v hv.1 hv.2 with h0 | h1
    · have hvt := hVert v hv.1 hv.2; rw [effectiveVertCap_apply, h0, sub_zero, mul_one] at hin
      rw [h0, neg_zero] at hvt; exact (mul_le_mul_of_nonneg_right (by linarith) hin0).trans
        ((mul_le_mul_of_nonneg_left hin (hθV v hv.1 hv.2)).trans_eq (mul_comm _ _))
    · have hg := hGuard v hv.1 hv.2; rw [h1, one_mul] at hg; simp [h1, hg] at hin
      simpa [le_antisymm hin hin0, hg] using mul_nonneg (huVert v hv.1 hv.2) (hθV v hv.1 hv.2)
  · rw [arrowSum_def]; refine sum_le_sum fun x _ ↦ sum_le_sum fun y _ ↦ sum_le_sum fun e _ ↦ ?_
    have hle := f.le_upper e; rw [effectiveArcCap_apply] at hle; have h0 := f.lower_le e
    rcases hζ x y e with h | h
    · rw [h, mul_zero] at hle; simpa [le_antisymm hle h0] using mul_nonneg (hcap _ _ e) (hθA _ _ e)
    · have ha := hArc x y e; rw [h, mul_one] at hle; rw [h, sub_self] at ha
      exact (mul_le_mul_of_nonneg_right (by linarith) h0).trans ((mul_le_mul_of_nonneg_left hle
        (hθA _ _ e)).trans_eq (mul_comm _ _))

/-- **Strong duality and binary attainment** under `γ v * η v = 0`. -/
theorem exists_binary_reducedDual_eq (hst : s ≠ t) (hcap : 0 ≤ cap) (huVert : ∀ v, v ≠ s → v ≠ t →
    0 ≤ uVert v) (huBoost : ∀ v, v ≠ s → v ≠ t → 0 ≤ uBoost v) (hζ : ∀ x y (e : Q x y), ζ e = 0 ∨
    ζ e = 1) (hγ : ∀ v, v ≠ s → v ≠ t → γ v = 0 ∨ γ v = 1) (hη : ∀ v, v ≠ s → v ≠ t → η v = 0 ∨
    η v = 1) (hGuard : ∀ v, v ≠ s → v ≠ t → γ v * η v = 0) : ∃ (f : Flow (effectiveArcCap cap ζ)
      s t) (πPos πNeg : V → ℝ) (θArc : Assignment Q ℝ) (θVert : V → ℝ), f.RespectsVertexCapacity
      (effectiveVertCap uVert uBoost γ η) ∧ IsReducedDualFeasible s t γ ζ πPos πNeg θArc θVert ∧
      (∀ v, πPos v = 0 ∨ πPos v = 1) ∧ (∀ v, πNeg v = 0 ∨ πNeg v = 1) ∧ (∀ x y (e : Q x y), θArc e =
      0 ∨ θArc e = 1) ∧ (∀ v, θVert v = 0 ∨ θVert v = 1) ∧ f.val = reducedDualObj s t cap uVert
      uBoost η θArc θVert ∧ (∀ g : Flow (effectiveArcCap cap ζ) s t, g.RespectsVertexCapacity
      (effectiveVertCap uVert uBoost γ η) → g.val ≤ f.val) ∧ (∀ πPos' πNeg' θArc' θVert',
      IsReducedDualFeasible s t γ ζ πPos' πNeg' θArc' θVert' → reducedDualObj s t cap uVert uBoost η
      θArc θVert ≤ reducedDualObj s t cap uVert uBoost η θArc' θVert') := by
  have hcA : 0 ≤ effectiveArcCap cap ζ := effectiveArcCap_nonneg hcap fun x y e ↦ by
    rcases hζ x y e with h | h <;> simp [h]
  have hcV : ∀ v, v ≠ s → v ≠ t → 0 ≤ effectiveVertCap uVert uBoost γ η v := fun v h1 h2 ↦
    effectiveVertCap_nonneg (huVert v h1 h2) (huBoost v h1 h2) (by rcases hγ v h1 h2 with h | h
      <;> simp [h]) (by rcases hη v h1 h2 with h | h <;> simp [h])
  obtain ⟨f, hf, X, F, hXF, hval⟩ := Flow.exists_respectsVertexCapacity_val_eq hst hcA hcV
  obtain ⟨S₀, hs₀, ht₀, hX₀, hF₀⟩ := hXF.exists_cutVertices_subset
  let S : Finset (V × Bool) := (insert (s, false) S₀).erase (t, true)
  have hsT : (s, true) ∈ S := by simp [S, hst, hs₀]
  have htF : (t, false) ∉ S := by simp [S, ht₀, hst.symm]
  have hcutV : SplitHom.cutVertices S ⊆ X := fun v hv ↦ by
    rw [SplitHom.mem_cutVertices] at hv; have h1 := hv.1; simp only [S, mem_erase, mem_insert] at h1
    exact hX₀ ((SplitHom.mem_cutVertices S₀).2 ⟨h1.2.resolve_left fun h ↦ hv.2 ((Prod.mk.inj
      h).1.symm ▸ hsT), fun hm ↦ hv.2 (mem_erase.2 ⟨fun h ↦ htF ((Prod.mk.inj h).1 ▸ hv.1),
      mem_insert_of_mem hm⟩)⟩)
  have hcutA : SplitHom.cutArrows Q S ⊆ F := fun a ha ↦ by
    rw [SplitHom.mem_cutArrows] at ha; have h1 := ha.1; simp only [S, mem_erase, mem_insert] at h1
    exact hF₀ ((SplitHom.mem_cutArrows Q S₀).2 ⟨h1.2.resolve_left (by simp), fun hm ↦ ha.2
      (mem_erase.2 ⟨by simp, mem_insert_of_mem hm⟩)⟩)
  have hvalS : f.val = ∑ v ∈ SplitHom.cutVertices S, effectiveVertCap uVert uBoost γ η v + ∑ a ∈
      SplitHom.cutArrows Q S, effectiveArcCap cap ζ a.2.2 := le_antisymm (hf.val_le
    (SplitHom.isMixedSeparator_cutVertices_cutArrows hst hsT htF)) (hval ▸ add_le_add
    (sum_le_sum_of_subset_of_nonneg hcutV fun v hv _ ↦ hcV v (fun h ↦ hXF.source_notMem (h ▸ hv))
      (fun h ↦ hXF.target_notMem (h ▸ hv))) (sum_le_sum_of_subset_of_nonneg hcutA fun a _ _ ↦ hcA
      _ _ a.2.2))
  let πPos : V → ℝ := fun v ↦ if (v, false) ∈ S then 1 else 0
  let πNeg : V → ℝ := fun v ↦ if (v, true) ∈ S then 1 else 0
  let θArc : Assignment Q ℝ := fun x y e ↦ if (x, true) ∈ S ∧ (y, false) ∉ S ∧ ζ e = 1 then 1 else 0
  let θVert : V → ℝ := fun v ↦ if (v, false) ∈ S ∧ (v, true) ∉ S ∧ γ v = 0 then 1 else 0
  have hFeas : IsReducedDualFeasible s t γ ζ πPos πNeg θArc θVert := ⟨by simp [πPos, S],
    by simp [πNeg, hsT], by simp [πPos, htF], by simp [πNeg, S], fun x y e ↦ by rcases hζ x y e
      with h | h <;> dsimp [πPos, πNeg, θArc] <;> split_ifs <;> simp_all, fun v h1 h2 ↦ by
      rcases hγ v h1 h2 with h | h <;> dsimp [πPos, πNeg, θVert] <;> split_ifs <;> simp_all,
    fun _ _ _ ↦ by dsimp [θArc]; positivity, fun _ _ _ ↦ by dsimp [θVert]; positivity⟩
  have hObj : reducedDualObj s t cap uVert uBoost η θArc θVert = f.val := by
    rw [hvalS, reducedDualObj_apply]; congr 1
    · rw [← sum_subset (s₁ := SplitHom.cutVertices S) fun v hv ↦ mem_filter.2 ⟨mem_univ v, fun h ↦
        ((SplitHom.mem_cutVertices S).1 hv).2 (h.symm ▸ hsT), fun h ↦ htF (h.symm ▸
        ((SplitHom.mem_cutVertices S).1 hv).1)⟩]
      · refine sum_congr rfl fun v hv ↦ ?_; rw [SplitHom.mem_cutVertices] at hv
        rcases hγ v (fun h ↦ hv.2 (h.symm ▸ hsT)) (fun h ↦ htF (h.symm ▸ hv.1)) with h0 | h1
        · simp [θVert, hv.1, hv.2, h0]
        · have hg := hGuard v (fun h ↦ hv.2 (h.symm ▸ hsT)) (fun h ↦ htF (h.symm ▸ hv.1))
          rw [h1, one_mul] at hg; simp [θVert, h1, hg]
      · exact fun v _ hn ↦ by simp [θVert, show ¬((v, false) ∈ S ∧ (v, true) ∉ S ∧ γ v = 0) from
          fun h ↦ hn ((SplitHom.mem_cutVertices S).2 ⟨h.1, h.2.1⟩)]
    · rw [show arrowSum (Q := Q) (fun _ _ e ↦ cap e * θArc e) univ univ = ∑ a : (Σ v w, Q v w),
          cap a.2.2 * θArc a.2.2 by simp [arrowSum_def, Fintype.sum_sigma],
        ← sum_subset (subset_univ (SplitHom.cutArrows Q S))]
      · refine sum_congr rfl fun a ha ↦ ?_; rw [SplitHom.mem_cutArrows] at ha
        rcases hζ a.1 a.2.1 a.2.2 with hζv | hζv <;> simp [θArc, ha.1, ha.2, hζv]
      · exact fun a _ hn ↦ by simp [θArc, show ¬((a.1, true) ∈ S ∧ (a.2.1, false) ∉ S ∧
          ζ a.2.2 = 1) from fun h ↦ hn ((SplitHom.mem_cutArrows Q S).2 ⟨h.1, h.2.1⟩)]
  refine ⟨f, πPos, πNeg, θArc, θVert, hf, hFeas, fun _ ↦ by dsimp [πPos]; split_ifs <;> simp,
    fun _ ↦ by dsimp [πNeg]; split_ifs <;> simp, fun _ _ _ ↦ by dsimp [θArc]; split_ifs <;> simp,
    fun _ ↦ by dsimp [θVert]; split_ifs <;> simp, hObj.symm, fun g hg ↦ hObj ▸
    reduced_dual_weak_duality hst hcap huVert hζ hγ hGuard hg hFeas, fun _ _ _ _ hD' ↦ hObj.symm ▸
    reduced_dual_weak_duality hst hcap huVert hζ hγ hGuard hf hD'⟩

/-- Any feasible reduced-dual solution upper-bounds `reducedDualValue`. -/
theorem reducedDualValue_le {πPos πNeg : V → ℝ} {θArc : Assignment Q ℝ} {θVert : V → ℝ}
    (hcap : 0 ≤ cap) (huV : ∀ v, v ≠ s → v ≠ t → 0 ≤ uVert v) (huB : ∀ v, v ≠ s → v ≠ t →
      0 ≤ uBoost v) (hη : ∀ v, v ≠ s → v ≠ t → 0 ≤ η v) (hD : IsReducedDualFeasible s t γ ζ
      πPos πNeg θArc θVert) : reducedDualValue s t cap uVert uBoost γ ζ η ≤
      reducedDualObj s t cap uVert uBoost η θArc θVert :=
  csInf_le ⟨0, by rintro _ ⟨_, _, _, _, h, rfl⟩; exact reducedDualObj_nonneg hcap huV huB hη h⟩
    ⟨πPos, πNeg, θArc, θVert, hD, rfl⟩

/-- Lower bound for `reducedDualValue` from a feasible dual solution and a uniform bound. -/
theorem le_reducedDualValue {πPos₀ πNeg₀ : V → ℝ} {θArc₀ : Assignment Q ℝ} {θVert₀ : V → ℝ}
    (hD₀ : IsReducedDualFeasible s t γ ζ πPos₀ πNeg₀ θArc₀ θVert₀) {m : ℝ} (hm : ∀ πPos πNeg θArc
      θVert, IsReducedDualFeasible s t γ ζ πPos πNeg θArc θVert → m ≤ reducedDualObj s t cap uVert
      uBoost η θArc θVert) : m ≤ reducedDualValue s t cap uVert uBoost γ ζ η :=
  le_csInf ⟨_, πPos₀, πNeg₀, θArc₀, θVert₀, hD₀, rfl⟩ fun _ ⟨_, _, _, _, h, e⟩ ↦ e ▸ hm _ _ _ _ h

/-- Exact strong duality `D*(γ, ζ, η) = F*(γ, ζ, η)` under `γ v * η v = 0`. -/
theorem reducedDualValue_eq_interdictionMaxFlow (hst : s ≠ t) (hcap : 0 ≤ cap) (huVert : ∀ v,
    v ≠ s → v ≠ t → 0 ≤ uVert v) (huBoost : ∀ v, v ≠ s → v ≠ t → 0 ≤ uBoost v) (hζ : ∀ x y
    (e : Q x y), ζ e = 0 ∨ ζ e = 1) (hγ : ∀ v, v ≠ s → v ≠ t → γ v = 0 ∨ γ v = 1) (hη : ∀ v,
    v ≠ s → v ≠ t → η v = 0 ∨ η v = 1) (hGuard : ∀ v, v ≠ s → v ≠ t → γ v * η v = 0) :
    reducedDualValue s t cap uVert uBoost γ ζ η =
      interdictionMaxFlow s t cap uVert uBoost γ ζ η := by
  obtain ⟨f, _, _, _, _, hf, hDual, -, -, -, -, hEq, hMax, hMin⟩ :=
    exists_binary_reducedDual_eq hst hcap huVert huBoost hζ hγ hη hGuard
  exact le_antisymm ((reducedDualValue_le hcap huVert huBoost (fun v h1 h2 ↦ (hη v h1 h2).elim
    (fun h ↦ h.ge) (fun h ↦ h ▸ zero_le_one)) hDual).trans (hEq ▸ le_interdictionMaxFlow hf))
    ((interdictionMaxFlow_le hf hMax).trans (hEq ▸ le_reducedDualValue hDual hMin))
end
end Duality

/-! ### 4. Multi-period phase-collapsed dual equivalence -/
section PhaseCollapse
variable {V : Type u} {Q : V → V → Type v} {τ ι : Type w}
/-- Phase-averaged dual tuple over each phase `P i`. -/
noncomputable def phaseAvgDual (P : ι → Finset τ) (πPos πNeg : τ → V → ℝ) (θArc : τ →
    Assignment Q ℝ) (θVert : τ → V → ℝ) : (ι → V → ℝ) × (ι → V → ℝ) × (ι → Assignment Q ℝ) ×
    (ι → V → ℝ) := (fun i v ↦ (∑ p ∈ P i, πPos p v) / (P i).card, fun i v ↦ (∑ p ∈ P i, πNeg p v)
  / (P i).card, fun i _ _ e ↦ (∑ p ∈ P i, θArc p e) / (P i).card, fun i v ↦ (∑ p ∈ P i, θVert p v)
  / (P i).card)

lemma phaseAvgDual_def (P : ι → Finset τ) (πPos πNeg : τ → V → ℝ) (θArc : τ → Assignment Q ℝ)
    (θVert : τ → V → ℝ) : phaseAvgDual P πPos πNeg θArc θVert = (fun i v ↦ (∑ p ∈ P i, πPos p v) /
      (P i).card, fun i v ↦ (∑ p ∈ P i, πNeg p v) / (P i).card, fun i _ _ e ↦ (∑ p ∈ P i,
      θArc p e) / (P i).card, fun i v ↦ (∑ p ∈ P i, θVert p v) / (P i).card) := by rfl

/-- Phase averaging over nonempty phases preserves `IsReducedDualFeasible`. -/
theorem phaseAvg_isReducedDualFeasible {s t : V} {P : ι → Finset τ} (hNe : ∀ i : ι,
    (P i).Nonempty) {γBar : ι → V → ℝ} {ζBar : ι → Assignment Q ℝ} {γ : τ → V → ℝ} {ζ : τ →
    Assignment Q ℝ} (hConst : ∀ i p, p ∈ P i → γ p = γBar i ∧ ζ p = ζBar i) {πPos πNeg : τ → V →
    ℝ} {θArc : τ → Assignment Q ℝ} {θVert : τ → V → ℝ} (hFeas : ∀ p, IsReducedDualFeasible s t
    (γ p) (ζ p) (πPos p) (πNeg p) (θArc p) (θVert p)) :
    let avg := phaseAvgDual P πPos πNeg θArc θVert
    ∀ i, IsReducedDualFeasible s t (γBar i) (ζBar i) (avg.1 i) (avg.2.1 i) (avg.2.2.1 i)
      (avg.2.2.2 i) := by
  intro avg i; dsimp only [avg]; rw [phaseAvgDual_def]
  have hc : (0 : ℝ) < (P i).card := Nat.cast_pos.mpr (hNe i).card_pos
  have hdiv : ∀ a b : ℝ, ∑ _ ∈ P i, a ≤ b → a ≤ b / (P i).card := fun a b h ↦
    (le_div_iff₀ hc).2 (by rwa [sum_const, nsmul_eq_mul, mul_comm] at h)
  refine ⟨by simp [fun p ↦ (hFeas p).1, hc.ne'], by simp [fun p ↦ (hFeas p).2.1, hc.ne'],
    by simp [fun p ↦ (hFeas p).2.2.1], by simp [fun p ↦ (hFeas p).2.2.2.1], fun x y e ↦ ?_,
    fun v h1 h2 ↦ ?_, fun x y e ↦ div_nonneg (sum_nonneg fun p _ ↦ (hFeas p).2.2.2.2.2.2.1 x y e)
      hc.le, fun v h1 h2 ↦ div_nonneg (sum_nonneg fun p _ ↦ (hFeas p).2.2.2.2.2.2.2 v h1 h2) hc.le⟩
  · simp only [← sub_div, ← add_div, ← sum_sub_distrib, ← sum_add_distrib]
    exact hdiv _ _ (sum_le_sum fun p hp ↦ (hConst i p hp).2 ▸ (hFeas p).2.2.2.2.1 x y e)
  · simp only [← sub_div, ← add_div, ← sum_sub_distrib, ← sum_add_distrib]
    exact hdiv _ _ (sum_le_sum fun p hp ↦ (hConst i p hp).1 ▸ (hFeas p).2.2.2.2.2.1 v h1 h2)

private lemma sum_eq_sum_phase [Fintype τ] [Fintype ι] {M : Type*} [AddCommMonoid M]
    (P : ι → Finset τ) (hPart : ∀ p : τ, ∃! i : ι, p ∈ P i) (g : τ → M) :
    ∑ p : τ, g p = ∑ i : ι, ∑ p ∈ P i, g p := by
  classical
  exact (congrArg (Finset.sum · g) (by ext p; simpa using (hPart p).exists)).trans (sum_biUnion
    fun i _ j _ hij ↦ disjoint_left.mpr fun p hpi hpj ↦ hij ((hPart p).unique hpi hpj))

/-- Unique phase index `i : ι` containing period `p : τ` under a partition `P`. -/
noncomputable def phaseIndex (P : ι → Finset τ) (hPart : ∀ p : τ, ∃! i : ι, p ∈ P i) (p : τ) : ι :=
  (hPart p).exists.choose

lemma phaseIndex_mem (P : ι → Finset τ) (hPart : ∀ p : τ, ∃! i : ι, p ∈ P i) (p : τ) :
    p ∈ P (phaseIndex P hPart p) := (hPart p).exists.choose_spec

lemma phaseIndex_eq_of_mem {P : ι → Finset τ} (hPart : ∀ p : τ, ∃! i : ι, p ∈ P i) {p : τ} {i : ι}
    (hp : p ∈ P i) : phaseIndex P hPart p = i := (hPart p).unique (phaseIndex_mem P hPart p) hp

/-- Constant extension of phase-indexed dual solutions across periods `p ∈ P i`. -/
noncomputable def phaseExtendDual (P : ι → Finset τ) (hPart : ∀ p : τ, ∃! i : ι, p ∈ P i)
    (πPos πNeg : ι → V → ℝ) (θArc : ι → Assignment Q ℝ) (θVert : ι → V → ℝ) : (τ → V → ℝ) ×
    (τ → V → ℝ) × (τ → Assignment Q ℝ) × (τ → V → ℝ) := (fun p ↦ πPos (phaseIndex P hPart p),
  fun p ↦ πNeg (phaseIndex P hPart p), fun p ↦ θArc (phaseIndex P hPart p),
  fun p ↦ θVert (phaseIndex P hPart p))

lemma phaseExtendDual_def (P : ι → Finset τ) (hPart : ∀ p : τ, ∃! i : ι, p ∈ P i) (πPos πNeg :
    ι → V → ℝ) (θArc : ι → Assignment Q ℝ) (θVert : ι → V → ℝ) : phaseExtendDual P hPart πPos
      πNeg θArc θVert = (fun p ↦ πPos (phaseIndex P hPart p), fun p ↦ πNeg (phaseIndex P hPart p),
      fun p ↦ θArc (phaseIndex P hPart p), fun p ↦ θVert (phaseIndex P hPart p)) := by rfl

/-- Constant extension from phase-indexed dual solutions preserves `IsReducedDualFeasible`. -/
theorem phaseExtend_isReducedDualFeasible {s t : V} {P : ι → Finset τ} (hPart : ∀ p : τ, ∃! i : ι,
    p ∈ P i) {γBar : ι → V → ℝ} {ζBar : ι → Assignment Q ℝ} {γ : τ → V → ℝ} {ζ : τ → Assignment
    Q ℝ} (hConst : ∀ i p, p ∈ P i → γ p = γBar i ∧ ζ p = ζBar i) {πPos πNeg : ι → V → ℝ} {θArc :
    ι → Assignment Q ℝ} {θVert : ι → V → ℝ} (hFeas : ∀ i, IsReducedDualFeasible s t (γBar i)
    (ζBar i) (πPos i) (πNeg i) (θArc i) (θVert i)) :
    let ext := phaseExtendDual P hPart πPos πNeg θArc θVert
    ∀ p, IsReducedDualFeasible s t (γ p) (ζ p) (ext.1 p) (ext.2.1 p) (ext.2.2.1 p)
      (ext.2.2.2 p) := by
  intro ext p; have hp := phaseIndex_mem P hPart p
  rw [(hConst _ p hp).1, (hConst _ p hp).2]; exact hFeas (phaseIndex P hPart p)
section
variable [Fintype V] [DecidableEq V] [∀ x y, Fintype (Q x y)] [Fintype τ] [Fintype ι]
/-- Phase-weighted sum of `reducedDualObj` at `phaseAvgDual` equals the period-by-period sum. -/
theorem sum_phaseAvg_reducedDualObj {s t : V} {cap : Assignment Q ℝ} {uVert uBoost : V → ℝ}
    {P : ι → Finset τ} (hPart : ∀ p : τ, ∃! i : ι, p ∈ P i) {ηBar : ι → V → ℝ} {η : τ → V → ℝ}
    (hηC : ∀ i p, p ∈ P i → η p = ηBar i) (πPos πNeg : τ → V → ℝ) (θArc : τ → Assignment Q ℝ)
    (θVert : τ → V → ℝ) :
    let avg := phaseAvgDual P πPos πNeg θArc θVert
    ∑ i : ι, ((P i).card : ℝ) * reducedDualObj s t cap uVert uBoost (ηBar i) (avg.2.2.1 i)
      (avg.2.2.2 i) = ∑ p : τ, reducedDualObj s t cap uVert uBoost (η p) (θArc p) (θVert p) := by
  intro avg; rw [sum_eq_sum_phase P hPart]; refine sum_congr rfl fun i _ ↦ ?_
  by_cases hne : (P i).Nonempty
  · have hc0 : ((P i).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hne.card_pos.ne'
    have hm (a : ℝ) (g : τ → ℝ) : ((P i).card : ℝ) * (a * ((∑ p ∈ P i, g p) / (P i).card)) =
        ∑ p ∈ P i, a * g p := by rw [mul_left_comm, mul_div_cancel₀ _ hc0, mul_sum]
    simp only [reducedDualObj_apply, arrowSum_def, mul_add, mul_sum, sum_add_distrib, avg,
      phaseAvgDual_def, hm]; congr 1
    · rw [sum_comm]; exact sum_congr rfl fun p hp ↦ sum_congr rfl fun v _ ↦ by rw [hηC i p hp]
    · simp_rw [sum_comm (s := P i)]
  · rw [not_nonempty_iff_eq_empty] at hne; simp [hne]

/-- Constant extension of phase-indexed dual solutions preserves the weighted objective sum. -/
theorem sum_phaseExtend_reducedDualObj {s t : V} {cap : Assignment Q ℝ} {uVert uBoost : V → ℝ}
    {P : ι → Finset τ} (hPart : ∀ p : τ, ∃! i : ι, p ∈ P i) {ηBar : ι → V → ℝ} {η : τ → V → ℝ}
    (hηC : ∀ i p, p ∈ P i → η p = ηBar i) (πPos πNeg : ι → V → ℝ) (θArc : ι → Assignment Q ℝ)
    (θVert : ι → V → ℝ) :
    let ext := phaseExtendDual P hPart πPos πNeg θArc θVert
    ∑ p : τ, reducedDualObj s t cap uVert uBoost (η p) (ext.2.2.1 p) (ext.2.2.2 p) = ∑ i : ι,
      ((P i).card : ℝ) * reducedDualObj s t cap uVert uBoost (ηBar i) (θArc i) (θVert i) := by
  intro ext; rw [sum_eq_sum_phase P hPart]; refine sum_congr rfl fun i _ ↦ ?_
  have hterm : ∑ p ∈ P i, reducedDualObj s t cap uVert uBoost (η p) (ext.2.2.1 p) (ext.2.2.2 p) =
      ∑ _ ∈ P i, reducedDualObj s t cap uVert uBoost (ηBar i) (θArc i) (θVert i) := sum_congr rfl
    fun p hp ↦ by dsimp [ext, phaseExtendDual]; rw [hηC i p hp, phaseIndex_eq_of_mem hPart hp]
  rw [hterm, sum_const, nsmul_eq_mul]

/-- Multi-period identity equating period and phase-collapsed max flows and dual values. -/
theorem sum_interdictionMaxFlow_eq_sum_phase {s t : V} (hst : s ≠ t) {cap : Assignment Q ℝ}
    {uVert uBoost : V → ℝ} {P : ι → Finset τ} (hPart : ∀ p : τ, ∃! i : ι, p ∈ P i) {γBar : ι →
    V → ℝ} {ζBar : ι → Assignment Q ℝ} {ηBar : ι → V → ℝ} {γ : τ → V → ℝ} {ζ : τ → Assignment Q ℝ}
    {η : τ → V → ℝ} (hConst : ∀ i p, p ∈ P i → γ p = γBar i ∧ ζ p = ζBar i ∧ η p = ηBar i)
    (hcap : 0 ≤ cap) (huV : ∀ v, v ≠ s → v ≠ t → 0 ≤ uVert v) (huB : ∀ v, v ≠ s → v ≠ t →
      0 ≤ uBoost v) (hζB : ∀ i x y (e : Q x y), ζBar i e = 0 ∨ ζBar i e = 1) (hγB : ∀ i v, v ≠ s →
      v ≠ t → γBar i v = 0 ∨ γBar i v = 1) (hηB : ∀ i v, v ≠ s → v ≠ t → ηBar i v = 0 ∨
      ηBar i v = 1) (hGB : ∀ i v, v ≠ s → v ≠ t → γBar i v * ηBar i v = 0) :
    ∑ p : τ, interdictionMaxFlow s t cap uVert uBoost (γ p) (ζ p) (η p) = ∑ p : τ,
      reducedDualValue s t cap uVert uBoost (γ p) (ζ p) (η p) ∧ ∑ p : τ, reducedDualValue s t cap
      uVert uBoost (γ p) (ζ p) (η p) = ∑ i : ι, ((P i).card : ℝ) * interdictionMaxFlow s t cap
      uVert uBoost (γBar i) (ζBar i) (ηBar i) ∧ ∑ i : ι, ((P i).card : ℝ) * interdictionMaxFlow s t
      cap uVert uBoost (γBar i) (ζBar i) (ηBar i) = ∑ i : ι, ((P i).card : ℝ) * reducedDualValue s t
      cap uVert uBoost (γBar i) (ζBar i) (ηBar i) := by
  have hp : ∀ i : ι, reducedDualValue s t cap uVert uBoost (γBar i) (ζBar i) (ηBar i) =
      interdictionMaxFlow s t cap uVert uBoost (γBar i) (ζBar i) (ηBar i) := fun i ↦
    reducedDualValue_eq_interdictionMaxFlow hst hcap huV huB (hζB i) (hγB i) (hηB i) (hGB i)
  have hF : ∑ p : τ, interdictionMaxFlow s t cap uVert uBoost (γ p) (ζ p) (η p) = ∑ i : ι,
      ((P i).card : ℝ) * interdictionMaxFlow s t cap uVert uBoost (γBar i) (ζBar i) (ηBar i) :=
    (sum_eq_sum_phase P hPart _).trans (sum_congr rfl fun i _ ↦ (sum_congr rfl fun p hp ↦ by
      have h := hConst i p hp; rw [h.1, h.2.1, h.2.2]).trans (by simp [nsmul_eq_mul]))
  have hD : ∑ p : τ, reducedDualValue s t cap uVert uBoost (γ p) (ζ p) (η p) = ∑ p : τ,
      interdictionMaxFlow s t cap uVert uBoost (γ p) (ζ p) (η p) := sum_congr rfl fun p _ ↦ by
    have h := hConst _ p (phaseIndex_mem P hPart p); rw [h.1, h.2.1, h.2.2, hp]
  exact ⟨hD.symm, hD.trans hF, sum_congr rfl fun i _ ↦ by rw [hp i]⟩
end
end PhaseCollapse

/-! ### 5. Non-vacuity and sharpness witnesses -/
section Witnesses
private abbrev P3 (x y : Fin 3) : Type := {_u : Unit // (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2)}

private lemma cP3 (x y : Fin 3) : Fintype.card (P3 x y) = if (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2)
    then 1 else 0 := by by_cases h : (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2) <;> simp [P3, h]

private abbrev uCap : Assignment P3 ℝ := fun _ _ _ ↦ 5

private abbrev zOne : Assignment P3 ℝ := fun _ _ _ ↦ 1

private lemma f3 {v : Fin 3} (h0 : v ≠ 0) (h2 : v ≠ 2) : v = 1 := by fin_cases v <;> simp_all

private lemma p3Fl {γ η : Fin 3 → ℝ} {r : ℝ} (h0 : 0 ≤ r) (h5 : r ≤ 5) (hV : r ≤
    2 * (1 - γ 1) + 3 * η 1) : ∃ f : Flow (effectiveArcCap uCap zOne) (0 : Fin 3) 2, f.val = r ∧
    f.RespectsVertexCapacity (effectiveVertCap 2 3 γ η) :=
  let f : Flow (effectiveArcCap uCap zOne) (0 : Fin 3) 2 :=
    { toFun := fun _ _ _ ↦ r, mem_Icc := ⟨fun _ _ _ ↦ h0, fun _ _ _ ↦ by simpa⟩
      conserve := fun _ a b ↦ by obtain rfl := f3 a b; simp [excessAt_def, cP3]
      excessAt_sink_nonneg := by simpa [excessAt_def, cP3] using h0 }
  ⟨f, by simp [BoundedFlow.val_def, f, excessAt_def, cP3], Flow.respectsVertexCapacity_iff.2 fun _
    a b ↦ by obtain rfl := f3 a b; simpa [f, arrowSum_def, cP3, effectiveVertCap_apply] using hV⟩

private lemma p3DF (γ θV : Fin 3 → ℝ) (h1 : 0 ≤ θV 1) (h2 : -γ 1 ≤ -1 + θV 1) :
    IsReducedDualFeasible (Q := P3) (0 : Fin 3) 2 γ zOne ![1, 1, 0] ![1, 0, 0] 0 θV :=
  ⟨rfl, rfl, rfl, rfl, fun _ _ ⟨_, h⟩ ↦ by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num,
    fun _ a b ↦ by obtain rfl := f3 a b; simpa using h2, le_rfl, fun _ a b ↦ (f3 a b).symm ▸ h1⟩

private lemma p3Le (γ η : Fin 3 → ℝ) {θV : Fin 3 → ℝ} (r : ℝ) (hη : ∀ v, v ≠ 0 → v ≠ 2 → 0 ≤ η v)
    (hD : IsReducedDualFeasible (Q := P3) (0 : Fin 3) 2 γ zOne ![1, 1, 0] ![1, 0, 0] 0 θV)
    (hB : (2 + 3 * η 1) * θV 1 ≤ r) : reducedDualValue (0 : Fin 3) 2 uCap 2 3 γ zOne η ≤ r :=
  ((show reducedDualObj (Q := P3) (0 : Fin 3) 2 uCap 2 3 η 0 θV = (2 + 3 * η 1) * θV 1 by
    simp [reducedDualObj_apply, show (univ.filter fun v : Fin 3 ↦ v ≠ 0 ∧ v ≠ 2) = {1} by
      decide, arrowSum_def]) ▸ reducedDualValue_le (fun _ _ _ ↦ by norm_num)
    (fun _ _ _ ↦ by norm_num) (fun _ _ _ ↦ by norm_num) hη hD).trans hB

private lemma p3Eq (γ η : Fin 3 → ℝ) (hγ : ∀ v, v ≠ 0 → v ≠ 2 → γ v = 0 ∨ γ v = 1) (hη : ∀ v,
    v ≠ 0 → v ≠ 2 → η v = 0 ∨ η v = 1) (hg : ∀ v, v ≠ 0 → v ≠ 2 → γ v * η v = 0) :
    reducedDualValue (0 : Fin 3) 2 uCap 2 3 γ zOne η = interdictionMaxFlow (0 : Fin 3) 2 uCap 2 3
      γ zOne η := reducedDualValue_eq_interdictionMaxFlow (by decide) (fun _ _ _ ↦ by norm_num)
  (fun _ _ _ ↦ by norm_num) (fun _ _ _ ↦ by norm_num) (fun _ _ _ ↦ .inr rfl) hγ hη hg

/-- Duality witness on `0 → 1 → 2`: `F* = D* = 5` at `(0, 1)` and `F* = D* = 0` at `(1, 0)`. -/
theorem exists_reducedDual_duality_witness : ∃ (Q : Fin 3 → Fin 3 → Type)
    (_ : ∀ x y, Fintype (Q x y)) (cap : Assignment Q ℝ) (uVert uBoost γ₀ γ₁ η₀ η₁ : Fin 3 → ℝ)
    (ζ : Assignment Q ℝ), 0 ≤ cap ∧ (∀ v, v ≠ 0 → v ≠ 2 → 0 ≤ uVert v) ∧ (∀ v, v ≠ 0 → v ≠ 2 →
    0 ≤ uBoost v) ∧ (∀ x y (e : Q x y), ζ e = 0 ∨ ζ e = 1) ∧ (∀ v, v ≠ 0 → v ≠ 2 → γ₀ v = 0 ∨
    γ₀ v = 1) ∧ (∀ v, v ≠ 0 → v ≠ 2 → γ₁ v = 0 ∨ γ₁ v = 1) ∧ (∀ v, v ≠ 0 → v ≠ 2 → η₀ v = 0 ∨
    η₀ v = 1) ∧ (∀ v, v ≠ 0 → v ≠ 2 → η₁ v = 0 ∨ η₁ v = 1) ∧ (∀ v, v ≠ 0 → v ≠ 2 → γ₀ v * η₀ v =
    0) ∧ (∀ v, v ≠ 0 → v ≠ 2 → γ₁ v * η₁ v = 0) ∧ γ₀ 1 = 0 ∧ η₀ 1 = 1 ∧ interdictionMaxFlow
    (0 : Fin 3) 2 cap uVert uBoost γ₀ ζ η₀ = 5 ∧ reducedDualValue (0 : Fin 3) 2 cap uVert uBoost
    γ₀ ζ η₀ = 5 ∧ γ₁ 1 = 1 ∧ η₁ 1 = 0 ∧ interdictionMaxFlow (0 : Fin 3) 2 cap uVert uBoost γ₁ ζ
    η₁ = 0 ∧ reducedDualValue (0 : Fin 3) 2 cap uVert uBoost γ₁ ζ η₁ = 0 := by
  obtain ⟨f₅, hv₅, hc₅⟩ := p3Fl (γ := 0) (η := 1) (r := 5) (by norm_num) le_rfl (by simp; norm_num)
  obtain ⟨f₀, hv₀, hc₀⟩ := p3Fl (γ := 1) (η := 0) (r := 0) le_rfl (by norm_num) (by simp)
  have hE₅ := p3Eq 0 1 (fun _ _ _ ↦ .inl rfl) (fun _ _ _ ↦ .inr rfl) (fun _ _ _ ↦ by simp)
  have hE₀ := p3Eq 1 0 (fun _ _ _ ↦ .inr rfl) (fun _ _ _ ↦ .inl rfl) (fun _ _ _ ↦ by simp)
  have hD₅ := le_antisymm (p3Le 0 1 5 (fun _ _ _ ↦ zero_le_one) (p3DF 0 1 zero_le_one
    (by norm_num)) (by simp; norm_num)) (hE₅ ▸ hv₅ ▸ le_interdictionMaxFlow hc₅)
  have hD₀ := le_antisymm (p3Le 1 0 0 (fun _ _ _ ↦ le_rfl) (p3DF 1 0 le_rfl (by simp)) (by simp))
    (by rw [hE₀, ← hv₀]; exact le_interdictionMaxFlow hc₀)
  exact ⟨P3, inferInstance, uCap, 2, 3, 0, 1, 1, 0, zOne, fun _ _ _ ↦ by norm_num,
    fun _ _ _ ↦ by norm_num, fun _ _ _ ↦ by norm_num, fun _ _ _ ↦ .inr rfl, fun _ _ _ ↦ .inl rfl,
    fun _ _ _ ↦ .inr rfl, fun _ _ _ ↦ .inr rfl, fun _ _ _ ↦ .inl rfl, fun _ _ _ ↦ by simp,
    fun _ _ _ ↦ by simp, rfl, rfl, hE₅.symm.trans hD₅, hD₅, rfl, rfl, hE₀.symm.trans hD₀, hD₀⟩

/-- Sharpness witness for `γ 1 = η 1 = 1`: flow `3` is feasible while `reducedDualValue ≤ 0`. -/
theorem exists_reducedDual_sharpness_no_guard : ∃ (Q : Fin 3 → Fin 3 → Type)
    (_ : ∀ x y, Fintype (Q x y)) (cap : Assignment Q ℝ) (uVert uBoost γ η : Fin 3 → ℝ)
    (ζ : Assignment Q ℝ) (f : Flow (effectiveArcCap cap ζ) 0 2) (πPos πNeg : Fin 3 → ℝ)
    (θArc : Assignment Q ℝ) (θVert : Fin 3 → ℝ), 0 ≤ cap ∧ (∀ v, v ≠ 0 → v ≠ 2 → 0 ≤ uVert v) ∧
    (∀ v, v ≠ 0 → v ≠ 2 → 0 ≤ uBoost v) ∧ (∀ x y (e : Q x y), ζ e = 0 ∨ ζ e = 1) ∧ (∀ v, v ≠ 0 →
    v ≠ 2 → γ v = 0 ∨ γ v = 1) ∧ (∀ v, v ≠ 0 → v ≠ 2 → η v = 0 ∨ η v = 1) ∧ γ 1 = 1 ∧ η 1 = 1 ∧
    f.RespectsVertexCapacity (effectiveVertCap uVert uBoost γ η) ∧ IsReducedDualFeasible
    (0 : Fin 3) 2 γ ζ πPos πNeg θArc θVert ∧ f.val = 3 ∧ reducedDualObj (0 : Fin 3) 2 cap uVert
    uBoost η θArc θVert = 0 ∧ reducedDualValue (0 : Fin 3) 2 cap uVert uBoost γ ζ η ≤ 0 ∧
    reducedDualValue (0 : Fin 3) 2 cap uVert uBoost γ ζ η < f.val := by
  obtain ⟨f, hv, hc⟩ := p3Fl (γ := 1) (η := 1) (r := 3) (by norm_num) (by norm_num) (by simp)
  have hL := p3Le 1 1 0 (fun _ _ _ ↦ zero_le_one) (p3DF 1 0 le_rfl (by simp)) (by simp)
  exact ⟨P3, inferInstance, uCap, 2, 3, 1, 1, zOne, f, ![1, 1, 0], ![1, 0, 0], 0, 0,
    fun _ _ _ ↦ by norm_num, fun _ _ _ ↦ by norm_num, fun _ _ _ ↦ by norm_num, fun _ _ _ ↦ .inr
    rfl, fun _ _ _ ↦ .inr rfl, fun _ _ _ ↦ .inr rfl, rfl, rfl, hc, p3DF 1 0 le_rfl (by simp), hv,
    by simp [reducedDualObj_apply, arrowSum_def], hL, lt_of_le_of_lt hL (by linarith)⟩
end Witnesses
end Optimization.NetworkInterdiction
