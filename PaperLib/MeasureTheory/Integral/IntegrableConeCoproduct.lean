module

public import PaperLib.Order.Domain.ConeLimits
public import PaperLib.MeasureTheory.Integral.IntegrableCone
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.Data.Set.Countable
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # Countable Coproducts of Measurable and Integrable Cones

Given a measurability context `Ctx : MeasurabilityBase.{u}` and an arbitrary family of measurable
cones `C : I → MeasurableCone Ctx` (`I : Type u`), this module equips the `ℓ¹`-sum positive cone
`Order.ConeSum (fun i ↦ (C i : Type u))` with its canonical measurability structure
`coneSumMeasurabilityStructure C` and measurable cone `coneSumMeasurableCone C`.

The measurability tests of `coneSumMeasurableCone C` at arity `X` are the dual-cone maps obtained
via the isomorphism `(Order.ConeSum P)' ≅ Order.ConePi (fun i ↦ Order.ConeDual (P i))` from
families `(m i, c i)` with `m i = 0 ∨ m i ∈ (C i).ms.tests X` and uniform dual-norm bound
`c i * Order.coneDualNorm (m i r) ≤ 1`. Allowing `m i = 0` handles cones with empty test sets
(such as `zeroMeasurableCone Ctx`) uniformly without additional assumptions.

Main results (all proved under standard Lean axioms):
- `coneSumMeasurableCone`: the measurable cone on `Order.ConeSum` for any index type `I : Type u`.
- `coneSumMeasurableInj`: canonical measurable cone injections `C j ⟶ coneSumMeasurableCone C`
  for arbitrary `I : Type u`.
- `coneSumMeasurableDesc`, `coneSumMeasurableCofanIsColimit`,
  `instHasCoproductsOfShapeMeasurableCone`: countable coproducts in `MeasurableCone Ctx`.
- `isIntegrableCone_coneSum`, `coneSumIntegrableCone`, `coneSumIntegrableCone_coneIntegral_apply`:
  integrability of countable coproducts of integrable cones, with coordinatewise cone integrals.
- `coneSumIntegrableInj`, `coneSumIntegrableDesc`, `coneSumIntegrableCofanIsColimit`,
  `instHasCoproductsOfShapeIntegrableCone`: countable coproducts in `IntegrableCone Ctx`.
- Concrete non-vacuity witnesses on `ULift.{u} Bool` and `ULift.{u} ℕ`.
-/

public section

open CategoryTheory CategoryTheory.Limits Order.PositiveCone
open scoped NNReal ENNReal

namespace MeasureTheory

universe u

/-! ### 1. Auxiliary Dual-Evaluation and Summability Lemmas -/

section AuxLemmas

variable {I : Type u} {P : I → Type u} [∀ i, Order.PositiveCone (P i)]
variable {Q : Type u} [Order.PositiveCone Q]

/-- Evaluating a continuous dual functional `ℓ : Order.ConeDual Q` on a copairing
`Order.ConeSum.desc f x` expands as the `tsum` of coordinate evaluations
`∑' i, ℓ (f i (x.toFun i))`. -/
theorem coneDual_coneSum_desc_apply (f : ∀ i : I, Order.ConeHom (P i) Q)
    (ℓ : Order.ConeDual Q) (x : Order.ConeSum P) :
    ℓ (Order.ConeSum.desc f x) = ∑' i : I, ℓ (f i (x.toFun i)) := by
  let g : Order.ConeDual (Order.ConeSum P) := ℓ.comp (Order.ConeSum.desc f).toConeLinearMap
  have h1 : g x = ∑' i : I, (Order.coneLinearMapSumToPi P ℝ≥0 g).toFun i (x.toFun i) := by
    conv_lhs => rw [← Order.coneLinearMapPiToSum_sumToPi P ℝ≥0 g]
    exact Order.coneDualSum_apply (Order.coneLinearMapSumToPi P ℝ≥0 g) x
  have hterm : ∀ i : I,
      (Order.coneLinearMapSumToPi P ℝ≥0 g).toFun i (x.toFun i) = ℓ (f i (x.toFun i)) := by
    intro i
    change ℓ (Order.ConeSum.desc f (Order.ConeSum.inj i (x.toFun i))) = ℓ (f i (x.toFun i))
    have hcomp := DFunLike.congr_fun (Order.ConeSum.desc_comp_inj f i) (x.toFun i)
    exact congrArg ℓ hcomp
  simpa only [g, Order.ConeLinearMap.comp_apply, Order.ConeHom.coe_toConeLinearMap,
    hterm] using h1

/-- An `ℝ≥0`-valued family with uniformly bounded finite partial sums is summable. -/
private theorem summable_nnreal_of_sum_le {ι : Type*} {f : ι → ℝ≥0} {M : ℝ≥0}
    (h : ∀ s : Finset ι, ∑ i ∈ s, f i ≤ M) : Summable f := by
  rw [← ENNReal.tsum_coe_ne_top_iff_summable]
  have hle : (∑' i : ι, (f i : ℝ≥0∞)) ≤ (M : ℝ≥0∞) := by
    rw [tsum_eq_iSup_sum]
    refine iSup_le fun s ↦ ?_
    have hcast : (∑ i ∈ s, (f i : ℝ≥0∞)) = ((∑ i ∈ s, f i : ℝ≥0) : ℝ≥0∞) := by
      push_cast; rfl
    rw [hcast]
    exact ENNReal.coe_le_coe.mpr (h s)
  exact ne_top_of_le_ne_top ENNReal.coe_ne_top hle

/-- Finite additivity of the Lebesgue integral for measurable functions. -/
private theorem lintegral_finset_sum_meas {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} (s : Finset ι) {f : ι → α → ℝ≥0∞}
    (hf : ∀ i ∈ s, Measurable (f i)) :
    ∫⁻ a, ∑ i ∈ s, f i a ∂μ = ∑ i ∈ s, ∫⁻ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hfi : Measurable (f i) := hf i (Finset.mem_insert_self i s)
    have hfs : ∀ j ∈ s, Measurable (f j) := fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simp only [Finset.sum_insert hi]
    rw [lintegral_add_left hfi, ih hfs]

/-- Geometric series identity `∑' n : ℕ, ((2⁻¹ : ℝ≥0) ^ (n + 1) : ℝ≥0∞) = 1`. -/
private theorem ennreal_tsum_half_pow_succ :
    ∑' n : ℕ, (((2⁻¹ : ℝ≥0) ^ (n + 1) : ℝ≥0) : ℝ≥0∞) = 1 := by
  have hhalf : ((2⁻¹ : ℝ≥0) : ℝ≥0∞) = (2 : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.coe_inv two_ne_zero, ENNReal.coe_ofNat]
  have hcast : ∀ n : ℕ, (((2⁻¹ : ℝ≥0) ^ (n + 1) : ℝ≥0) : ℝ≥0∞) =
      (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ ^ n := by
    intro n
    rw [pow_succ', ENNReal.coe_mul, ENNReal.coe_pow, hhalf]
  simp_rw [hcast]
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  have hsub : (1 : ℝ≥0∞) - (2 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
    rw [← ENNReal.coe_one, ← hhalf, ← ENNReal.coe_sub]
    congr 1
    exact tsub_eq_of_eq_add (by norm_num)
  rw [hsub, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]

/-- Measurability of a countable `NNReal` `tsum` of measurable functions that is pointwise
summable. -/
private theorem measurable_tsum_nnreal {α : Type*} [MeasurableSpace α] {ι : Type*} [Countable ι]
    {f : ι → α → ℝ≥0} (hf : ∀ i : ι, Measurable (f i))
    (hsum : ∀ a : α, Summable fun i : ι ↦ f i a) :
    Measurable fun a : α ↦ ∑' i : ι, f i a := by
  have henn : Measurable fun a : α ↦ ∑' i : ι, (f i a : ℝ≥0∞) :=
    Measurable.tsum fun i ↦ (hf i).coe_nnreal_ennreal
  have hEq : (fun a : α ↦ ∑' i : ι, f i a) =
      fun a : α ↦ (∑' i : ι, (f i a : ℝ≥0∞)).toNNReal := by
    funext a
    rw [← ENNReal.coe_tsum (hsum a), ENNReal.toNNReal_coe]
  rw [hEq]
  exact henn.ennreal_toNNReal

/-- Restriction of an `ENNReal` `tsum` to a subtype containing its support. -/
private theorem tsum_subtype_ennreal_eq {ι : Type*} {f : ι → ℝ≥0∞}
    (S : Set ι) (hS : ∀ i : ι, i ∉ S → f i = 0) :
    ∑' i : S, f i.1 = ∑' i : ι, f i :=
  tsum_subtype_eq_of_support_subset (f := f) (s := S) fun i hi ↦ by
    by_contra hni
    exact hi (hS i hni)

end AuxLemmas

/-! ### 2. Measurability Structure on `Order.ConeSum` -/

section MeasurableConeSum

variable {Ctx : MeasurabilityBase.{u}} {I : Type u}

/-- The dual-cone test on `Order.ConeSum (fun i ↦ (C i : Type u))` built from a family of
coordinate tests `m i` scaled by coefficients `c i : ℝ≥0` satisfying the uniform dual-norm bound
`c i * Order.coneDualNorm (m i r) ≤ 1`. -/
noncomputable def coneSumTest (C : I → MeasurableCone Ctx) {X : Ctx.Obj}
    (m : ∀ i : I, Ctx.Carrier X → Order.ConeDual (C i))
    (c : I → ℝ≥0)
    (hbound : ∀ (r : Ctx.Carrier X) (i : I), c i * Order.coneDualNorm (m i r) ≤ 1) :
    Ctx.Carrier X → Order.ConeDual (Order.ConeSum fun i : I ↦ (C i : Type u)) :=
  fun r ↦ Order.coneLinearMapPiToSum (fun i : I ↦ (C i : Type u)) ℝ≥0
    (Order.ConePi.mk' (fun i ↦ c i • m i r) ⟨1, fun i ↦ by
      rw [coneNorm_smul, Order.coneNorm_coneDual_eq]
      exact hbound r i⟩)

/-- Unfolding identity for `coneSumTest`. -/
theorem coneSumTest_def (C : I → MeasurableCone Ctx) {X : Ctx.Obj}
    (m : ∀ i : I, Ctx.Carrier X → Order.ConeDual (C i))
    (c : I → ℝ≥0)
    (hbound : ∀ (r : Ctx.Carrier X) (i : I), c i * Order.coneDualNorm (m i r) ≤ 1) :
    coneSumTest C m c hbound =
      fun r ↦ Order.coneLinearMapPiToSum (fun i : I ↦ (C i : Type u)) ℝ≥0
        (Order.ConePi.mk' (fun i ↦ c i • m i r) ⟨1, fun i ↦ by
          rw [coneNorm_smul, Order.coneNorm_coneDual_eq]
          exact hbound r i⟩) := by
  rfl

/-- Evaluation formula for `coneSumTest`. -/
@[simp]
theorem coneSumTest_apply (C : I → MeasurableCone Ctx) {X : Ctx.Obj}
    (m : ∀ i : I, Ctx.Carrier X → Order.ConeDual (C i))
    (c : I → ℝ≥0)
    (hbound : ∀ (r : Ctx.Carrier X) (i : I), c i * Order.coneDualNorm (m i r) ≤ 1)
    (r : Ctx.Carrier X) (x : Order.ConeSum fun i : I ↦ (C i : Type u)) :
    coneSumTest C m c hbound r x = ∑' i : I, c i * m i r (x.toFun i) := by
  change Order.coneLinearMapPiToSum (fun i : I ↦ (C i : Type u)) ℝ≥0 _ x = _
  rw [Order.coneDualSum_apply]
  rfl

/-- Summability of coordinate evaluations for `coneSumTest`. -/
private theorem summable_coneSumTest_term (C : I → MeasurableCone Ctx) {X : Ctx.Obj}
    (m : ∀ i : I, Ctx.Carrier X → Order.ConeDual (C i))
    (c : I → ℝ≥0)
    (hbound : ∀ (r : Ctx.Carrier X) (i : I), c i * Order.coneDualNorm (m i r) ≤ 1)
    (r : Ctx.Carrier X) (x : Order.ConeSum fun i : I ↦ (C i : Type u)) :
    Summable fun i : I ↦ c i * m i r (x.toFun i) := by
  refine NNReal.summable_of_le (fun i ↦ ?_) x.summable
  calc
    c i * m i r (x.toFun i)
        ≤ c i * (Order.coneDualNorm (m i r) * coneNorm (x.toFun i)) := by
          refine mul_le_mul_of_nonneg_left ?_ zero_le
          have h := (m i r).coneNorm_apply_le (x.toFun i)
          simpa only [Order.coneNorm_nnreal, Order.coneNorm_coneDual_eq] using h
    _ = (c i * Order.coneDualNorm (m i r)) * coneNorm (x.toFun i) := by ring
    _ ≤ 1 * coneNorm (x.toFun i) :=
          mul_le_mul_of_nonneg_right (hbound r i) zero_le
    _ = coneNorm (x.toFun i) := one_mul _

/-- Norm bound for `coneSumTest`: `coneSumTest C m c hbound r x ≤ coneNorm x`. -/
theorem coneSumTest_le_coneNorm (C : I → MeasurableCone Ctx) {X : Ctx.Obj}
    (m : ∀ i : I, Ctx.Carrier X → Order.ConeDual (C i))
    (c : I → ℝ≥0)
    (hbound : ∀ (r : Ctx.Carrier X) (i : I), c i * Order.coneDualNorm (m i r) ≤ 1)
    (r : Ctx.Carrier X) (x : Order.ConeSum fun i : I ↦ (C i : Type u)) :
    coneSumTest C m c hbound r x ≤ coneNorm x := by
  let F : Order.ConePi fun i : I ↦ Order.ConeDual (C i) :=
    Order.ConePi.mk' (fun i ↦ c i • m i r) ⟨1, fun i ↦ by
      rw [coneNorm_smul, Order.coneNorm_coneDual_eq]
      exact hbound r i⟩
  have hF : coneNorm F ≤ 1 :=
    (Order.ConePi.coneNorm_le_iff F 1).mpr fun i ↦ by
      change coneNorm (c i • m i r) ≤ 1
      rw [coneNorm_smul, Order.coneNorm_coneDual_eq]
      exact hbound r i
  calc
    coneSumTest C m c hbound r x
        = Order.coneLinearMapPiToSum (fun i : I ↦ (C i : Type u)) ℝ≥0 F x := by rfl
    _ ≤ coneNorm F * coneNorm x := Order.coneDualSum_apply_le F x
    _ ≤ 1 * coneNorm x := mul_le_mul_of_nonneg_right hF zero_le
    _ = coneNorm x := one_mul _

/-- Unit-ball bound for `coneSumTest`. -/
theorem coneSumTest_le_one_of_mem_unitBall (C : I → MeasurableCone Ctx) {X : Ctx.Obj}
    (m : ∀ i : I, Ctx.Carrier X → Order.ConeDual (C i))
    (c : I → ℝ≥0)
    (hbound : ∀ (r : Ctx.Carrier X) (i : I), c i * Order.coneDualNorm (m i r) ≤ 1)
    (r : Ctx.Carrier X) {x : Order.ConeSum fun i : I ↦ (C i : Type u)}
    (hx : x ∈ Order.unitBall (Order.ConeSum fun i : I ↦ (C i : Type u))) :
    coneSumTest C m c hbound r x ≤ 1 :=
  (coneSumTest_le_coneNorm C m c hbound r x).trans (Order.mem_unitBall_iff.mp hx)

/-- The set of arity-`X` measurability tests on `Order.ConeSum (fun i ↦ (C i : Type u))`.
Each coordinate test satisfies `m i = 0 ∨ m i ∈ (C i).ms.tests X`, handling cones with empty
test sets uniformly. -/
def coneSumTests (C : I → MeasurableCone Ctx) (X : Ctx.Obj) :
    Set (Ctx.Carrier X → Order.ConeDual (Order.ConeSum fun i : I ↦ (C i : Type u))) :=
  { p | ∃ (m : ∀ i : I, Ctx.Carrier X → Order.ConeDual (C i)) (c : I → ℝ≥0)
      (hbound : ∀ (r : Ctx.Carrier X) (i : I), c i * Order.coneDualNorm (m i r) ≤ 1),
      (∀ i : I, m i = 0 ∨ m i ∈ (C i).ms.tests X) ∧ p = coneSumTest C m c hbound }

/-- Unfolding identity for `coneSumTests`. -/
theorem coneSumTests_def (C : I → MeasurableCone Ctx) (X : Ctx.Obj) :
    coneSumTests C X =
      { p | ∃ (m : ∀ i : I, Ctx.Carrier X → Order.ConeDual (C i)) (c : I → ℝ≥0)
          (hbound : ∀ (r : Ctx.Carrier X) (i : I), c i * Order.coneDualNorm (m i r) ≤ 1),
          (∀ i : I, m i = 0 ∨ m i ∈ (C i).ms.tests X) ∧ p = coneSumTest C m c hbound } := by
  rfl

/-- Membership characterization for `coneSumTests`. -/
theorem mem_coneSumTests_iff (C : I → MeasurableCone Ctx) {X : Ctx.Obj}
    {p : Ctx.Carrier X → Order.ConeDual (Order.ConeSum fun i : I ↦ (C i : Type u))} :
    p ∈ coneSumTests C X ↔
      ∃ (m : ∀ i : I, Ctx.Carrier X → Order.ConeDual (C i)) (c : I → ℝ≥0)
        (hbound : ∀ (r : Ctx.Carrier X) (i : I), c i * Order.coneDualNorm (m i r) ≤ 1),
        (∀ i : I, m i = 0 ∨ m i ∈ (C i).ms.tests X) ∧ p = coneSumTest C m c hbound := by
  rfl

/-- Any `coneSumTest` built from valid coordinate tests belongs to `coneSumTests`. -/
theorem coneSumTest_mem_coneSumTests (C : I → MeasurableCone Ctx) {X : Ctx.Obj}
    (m : ∀ i : I, Ctx.Carrier X → Order.ConeDual (C i))
    (c : I → ℝ≥0)
    (hbound : ∀ (r : Ctx.Carrier X) (i : I), c i * Order.coneDualNorm (m i r) ≤ 1)
    (hm : ∀ i : I, m i = 0 ∨ m i ∈ (C i).ms.tests X) :
    coneSumTest C m c hbound ∈ coneSumTests C X :=
  ⟨m, c, hbound, hm, rfl⟩

/-- Single-coordinate measurability test on `Order.ConeSum (fun i ↦ (C i : Type u))` induced by
a test `m₀ ∈ (C j).ms.tests X` at coordinate `j`. -/
noncomputable def coneSumSingleTest (C : I → MeasurableCone Ctx) (j : I) {X : Ctx.Obj}
    (m₀ : Ctx.Carrier X → Order.ConeDual (C j)) (hm₀ : m₀ ∈ (C j).ms.tests X) :
    Ctx.Carrier X → Order.ConeDual (Order.ConeSum fun i : I ↦ (C i : Type u)) := by
  classical
  refine coneSumTest C
    (fun i ↦ if h : i = j then h ▸ m₀ else 0)
    (fun _ ↦ 1)
    (fun r i ↦ ?_)
  by_cases h : i = j
  · subst h
    simpa only [↓reduceDIte, one_mul] using (C i).ms.coneDualNorm_le_one hm₀ r
  · simp [h]

/-- Evaluation formula for `coneSumSingleTest`. -/
@[simp]
theorem coneSumSingleTest_apply (C : I → MeasurableCone Ctx) (j : I) {X : Ctx.Obj}
    (m₀ : Ctx.Carrier X → Order.ConeDual (C j)) (hm₀ : m₀ ∈ (C j).ms.tests X)
    (r : Ctx.Carrier X) (x : Order.ConeSum fun i : I ↦ (C i : Type u)) :
    coneSumSingleTest C j m₀ hm₀ r x = m₀ r (x.toFun j) := by
  classical
  unfold coneSumSingleTest
  rw [coneSumTest_apply, tsum_eq_single j]
  · simp
  · intro i hij
    simp [hij]

/-- Every `coneSumSingleTest` belongs to `coneSumTests`. -/
theorem coneSumSingleTest_mem_coneSumTests (C : I → MeasurableCone Ctx) (j : I) {X : Ctx.Obj}
    (m₀ : Ctx.Carrier X → Order.ConeDual (C j)) (hm₀ : m₀ ∈ (C j).ms.tests X) :
    coneSumSingleTest C j m₀ hm₀ ∈ coneSumTests C X := by
  classical
  refine ⟨fun i ↦ if h : i = j then h ▸ m₀ else 0, fun _ ↦ 1, ?_, ?_, rfl⟩
  · intro r i
    by_cases h : i = j
    · subst h
      simpa only [↓reduceDIte, one_mul] using (C i).ms.coneDualNorm_le_one hm₀ r
    · simp [h]
  · intro i
    by_cases h : i = j
    · subst h
      exact Or.inr (by simpa only [↓reduceDIte] using hm₀)
    · exact Or.inl (by simp [h])

/-- Evaluating any `coneSumTest` built from valid coordinate tests at an arbitrary `x : ConeSum`
yields a measurable function (using countable support of `x`). -/
private theorem measurable_eval_coneSumTest (C : I → MeasurableCone Ctx) {X : Ctx.Obj}
    (m : ∀ i : I, Ctx.Carrier X → Order.ConeDual (C i))
    (c : I → ℝ≥0)
    (hbound : ∀ (r : Ctx.Carrier X) (i : I), c i * Order.coneDualNorm (m i r) ≤ 1)
    (hm : ∀ i : I, m i = 0 ∨ m i ∈ (C i).ms.tests X)
    (x : Order.ConeSum fun i : I ↦ (C i : Type u)) :
    Measurable fun r : Ctx.Carrier X ↦ coneSumTest C m c hbound r x := by
  let S : Set I := { i : I | x.toFun i ≠ 0 }
  have : Countable S := (Order.ConeSum.countable_support x).to_subtype
  have henn : Measurable fun r : Ctx.Carrier X ↦
      ∑' i : S, ((c i.1 * m i.1 r (x.toFun i.1) : ℝ≥0) : ℝ≥0∞) := by
    refine Measurable.tsum fun i ↦ ?_
    rcases hm i.1 with h0 | hmem
    · have hzero : (fun r : Ctx.Carrier X ↦
          ((c i.1 * m i.1 r (x.toFun i.1) : ℝ≥0) : ℝ≥0∞)) = fun _ ↦ 0 := by
        funext r
        rw [h0]
        change ((c i.1 * (0 : Order.ConeDual (C i.1)) (x.toFun i.1) : ℝ≥0) : ℝ≥0∞) = 0
        rw [Order.ConeLinearMap.zero_coe_apply, mul_zero, ENNReal.coe_zero]
      rw [hzero]
      exact measurable_const
    · exact (((C i.1).ms.measurable_eval hmem (x.toFun i.1)).const_mul (c i.1)).coe_nnreal_ennreal
  have hEq : (fun r : Ctx.Carrier X ↦ coneSumTest C m c hbound r x) =
      fun r : Ctx.Carrier X ↦
        (∑' i : S, ((c i.1 * m i.1 r (x.toFun i.1) : ℝ≥0) : ℝ≥0∞)).toNNReal := by
    funext r
    have hsub : ∑' i : S, ((c i.1 * m i.1 r (x.toFun i.1) : ℝ≥0) : ℝ≥0∞) =
        ∑' i : I, ((c i * m i r (x.toFun i) : ℝ≥0) : ℝ≥0∞) :=
      tsum_subtype_ennreal_eq (f := fun i ↦ ((c i * m i r (x.toFun i) : ℝ≥0) : ℝ≥0∞)) S
        fun i hni ↦ by
          have hx0 : x.toFun i = 0 := not_not.mp hni
          rw [hx0, Order.ConeLinearMap.map_zero, mul_zero, ENNReal.coe_zero]
    rw [hsub, ← ENNReal.coe_tsum (summable_coneSumTest_term C m c hbound r x),
      ENNReal.toNNReal_coe, coneSumTest_apply]
  rw [hEq]
  exact henn.ennreal_toNNReal

/-- Non-vanishing of a `coneSumTest` whenever one coordinate has nonzero coefficient and test. -/
private theorem coneSumTest_ne_zero_of_coord (C : I → MeasurableCone Ctx)
    (m : ∀ i : I, Ctx.Carrier Ctx.zero → Order.ConeDual (C i))
    (c : I → ℝ≥0)
    (hbound : ∀ (r : Ctx.Carrier Ctx.zero) (i : I), c i * Order.coneDualNorm (m i r) ≤ 1)
    {i₀ : I} (hc : c i₀ ≠ 0) (hm : m i₀ default ≠ 0) :
    coneSumTest C m c hbound default ≠ 0 := by
  have hex : ∃ y : C i₀, m i₀ default y ≠ 0 := by
    by_contra h
    push Not at h
    exact hm (Order.ConeLinearMap.ext fun y ↦ h y)
  rcases hex with ⟨y, hy⟩
  intro hp0
  have hval : coneSumTest C m c hbound default
      (Order.ConeSum.inj (P := fun i : I ↦ (C i : Type u)) i₀ y) = 0 := by
    rw [hp0]
    rfl
  have hcalc : coneSumTest C m c hbound default
      (Order.ConeSum.inj (P := fun i : I ↦ (C i : Type u)) i₀ y) = c i₀ * m i₀ default y := by
    rw [coneSumTest_apply, tsum_eq_single i₀]
    · rw [Order.ConeSum.inj_apply_self]
    · intro i hij
      have h0 : (Order.ConeSum.inj (P := fun k : I ↦ (C k : Type u)) i₀ y).toFun i = 0 :=
        Order.ConeSum.inj_apply_of_ne (P := fun k : I ↦ (C k : Type u)) i₀ y hij
      rw [h0, Order.ConeLinearMap.map_zero, mul_zero]
  rw [hcalc] at hval
  exact mul_ne_zero hc hy hval

/-- Summing coordinatewise norm approximations over a countable support in `ℝ≥0∞`. -/
private theorem coneNorm_le_coneSumTest_add_eps (C : I → MeasurableCone Ctx)
    (m : ∀ i : I, Ctx.Carrier Ctx.zero → Order.ConeDual (C i))
    (c : I → ℝ≥0)
    (hbound : ∀ (r : Ctx.Carrier Ctx.zero) (i : I), c i * Order.coneDualNorm (m i r) ≤ 1)
    (x : Order.ConeSum fun i : I ↦ (C i : Type u)) {ε : ℝ≥0}
    (e : { i : I | x.toFun i ≠ 0 } → ℕ) (he_inj : Function.Injective e)
    (hle : ∀ (i : I) (hi : x.toFun i ≠ 0),
      coneNorm (x.toFun i) ≤
        c i * m i default (x.toFun i) + ε * (2⁻¹ : ℝ≥0) ^ (e ⟨i, hi⟩ + 1)) :
    coneNorm x ≤ coneSumTest C m c hbound default x + ε := by
  let S : Set I := { i : I | x.toFun i ≠ 0 }
  have hsum_term := summable_coneSumTest_term C m c hbound default x
  refine ENNReal.coe_le_coe.mp ?_
  rw [Order.ConeSum.coneNorm_def, coneSumTest_apply, ENNReal.coe_add,
    ENNReal.coe_tsum x.summable, ENNReal.coe_tsum hsum_term]
  have hL : ∑' i : I, (coneNorm (x.toFun i) : ℝ≥0∞) =
      ∑' i : S, (coneNorm (x.toFun i.1) : ℝ≥0∞) :=
    (tsum_subtype_ennreal_eq (f := fun i ↦ (coneNorm (x.toFun i) : ℝ≥0∞)) S fun i hni ↦ by
      have hx0 : x.toFun i = 0 := not_not.mp hni
      rw [hx0, Order.coneNorm_zero, ENNReal.coe_zero]).symm
  have hR : ∑' i : I, ((c i * m i default (x.toFun i) : ℝ≥0) : ℝ≥0∞) =
      ∑' i : S, ((c i.1 * m i.1 default (x.toFun i.1) : ℝ≥0) : ℝ≥0∞) :=
    (tsum_subtype_ennreal_eq (f := fun i ↦ ((c i * m i default (x.toFun i) : ℝ≥0) : ℝ≥0∞)) S
      fun i hni ↦ by
        have hx0 : x.toFun i = 0 := not_not.mp hni
        rw [hx0, Order.ConeLinearMap.map_zero, mul_zero, ENNReal.coe_zero]).symm
  rw [hL, hR]
  have htail : ∑' i : S, ((ε * (2⁻¹ : ℝ≥0) ^ (e i + 1) : ℝ≥0) : ℝ≥0∞) ≤ (ε : ℝ≥0∞) := by
    calc
      ∑' i : S, ((ε * (2⁻¹ : ℝ≥0) ^ (e i + 1) : ℝ≥0) : ℝ≥0∞)
          ≤ ∑' n : ℕ, ((ε * (2⁻¹ : ℝ≥0) ^ (n + 1) : ℝ≥0) : ℝ≥0∞) :=
            tsum_comp_le_tsum_of_injective he_inj
              (fun n : ℕ ↦ ((ε * (2⁻¹ : ℝ≥0) ^ (n + 1) : ℝ≥0) : ℝ≥0∞))
      _ = ∑' n : ℕ, (ε : ℝ≥0∞) * (((2⁻¹ : ℝ≥0) ^ (n + 1) : ℝ≥0) : ℝ≥0∞) := by
            simp_rw [ENNReal.coe_mul]
      _ = (ε : ℝ≥0∞) * ∑' n : ℕ, (((2⁻¹ : ℝ≥0) ^ (n + 1) : ℝ≥0) : ℝ≥0∞) :=
            ENNReal.tsum_mul_left
      _ = (ε : ℝ≥0∞) := by rw [ennreal_tsum_half_pow_succ, mul_one]
  calc
    ∑' i : S, (coneNorm (x.toFun i.1) : ℝ≥0∞)
        ≤ ∑' i : S, (((c i.1 * m i.1 default (x.toFun i.1) : ℝ≥0) : ℝ≥0∞) +
            ((ε * (2⁻¹ : ℝ≥0) ^ (e i + 1) : ℝ≥0) : ℝ≥0∞)) :=
          tsum_le_tsum fun i ↦ by
            simpa only [ENNReal.coe_add] using ENNReal.coe_le_coe.mpr (hle i.1 i.2)
    _ = (∑' i : S, ((c i.1 * m i.1 default (x.toFun i.1) : ℝ≥0) : ℝ≥0∞)) +
          ∑' i : S, ((ε * (2⁻¹ : ℝ≥0) ^ (e i + 1) : ℝ≥0) : ℝ≥0∞) := tsum_add
    _ ≤ (∑' i : S, ((c i.1 * m i.1 default (x.toFun i.1) : ℝ≥0) : ℝ≥0∞)) + (ε : ℝ≥0∞) :=
          add_le_add_right htail _

/-- Norm approximation property `Msnormr` for `coneSumTests C Ctx.zero`. -/
private theorem coneSumTests_approx_norm (C : I → MeasurableCone Ctx)
    (x : Order.ConeSum fun i : I ↦ (C i : Type u)) (hx : x ≠ 0) {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ p ∈ coneSumTests C Ctx.zero, p default ≠ 0 ∧
      coneNorm x ≤ p default x / Order.coneDualNorm (p default) + ε := by
  classical
  let S : Set I := { i : I | x.toFun i ≠ 0 }
  have hS_ne : S.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    apply hx
    refine Order.ConeSum.ext (funext fun i ↦ ?_)
    by_contra hi
    have hmem : i ∈ S := hi
    rw [h] at hmem
    exact hmem
  have : Countable S := (Order.ConeSum.countable_support x).to_subtype
  obtain ⟨e, he_inj⟩ := Countable.exists_injective_nat S
  have hchoice : ∀ i : I, ∃ m : Ctx.Carrier Ctx.zero → Order.ConeDual (C i),
      ∃ c : ℝ≥0,
        (m = 0 ∨ m ∈ (C i).ms.tests Ctx.zero) ∧
        (∀ r : Ctx.Carrier Ctx.zero, c * Order.coneDualNorm (m r) ≤ 1) ∧
        (∀ hi : x.toFun i ≠ 0,
          c ≠ 0 ∧ m default ≠ 0 ∧
            coneNorm (x.toFun i) ≤ c * m default (x.toFun i) +
              ε * (2⁻¹ : ℝ≥0) ^ (e ⟨i, hi⟩ + 1)) := by
    intro i
    by_cases hi : x.toFun i ≠ 0
    · have hδ : 0 < ε * (2⁻¹ : ℝ≥0) ^ (e ⟨i, hi⟩ + 1) :=
        mul_pos hε (pow_pos (by norm_num) _)
      obtain ⟨mi, hmi_mem, hmi_ne, hmi_le⟩ := (C i).ms.norm_le_div_add_of_pos hi hδ
      have hpos : 0 < Order.coneDualNorm (mi default) :=
        Order.coneDualNorm_pos_of_ne_zero
          ((C i).ms.bddAbove_image_unitBall hmi_mem default) hmi_ne
      refine ⟨mi, (Order.coneDualNorm (mi default))⁻¹, Or.inr hmi_mem, fun r ↦ ?_,
        fun _ ↦ ⟨inv_ne_zero hpos.ne', hmi_ne,
          by simpa only [div_eq_inv_mul] using hmi_le⟩⟩
      have hr : r = default := Subsingleton.elim r default
      subst hr
      rw [inv_mul_cancel₀ hpos.ne']
    · exact ⟨0, 0, Or.inl rfl, fun _ ↦ by simp, fun h ↦ (hi h).elim⟩
  choose m c hm_mem hbound hcoord using hchoice
  let p := coneSumTest C m c (fun r i ↦ hbound i r)
  have hp_mem : p ∈ coneSumTests C Ctx.zero :=
    coneSumTest_mem_coneSumTests C m c (fun r i ↦ hbound i r) hm_mem
  rcases hS_ne with ⟨i₀, hi₀⟩
  have hp_ne : p default ≠ 0 :=
    coneSumTest_ne_zero_of_coord C m c (fun r i ↦ hbound i r)
      (hcoord i₀ hi₀).1 (hcoord i₀ hi₀).2.1
  have hnorm_le_p_add : coneNorm x ≤ p default x + ε :=
    coneNorm_le_coneSumTest_add_eps C m c (fun r i ↦ hbound i r) x e he_inj
      fun i hi ↦ (hcoord i hi).2.2
  have hp_norm_le_one : Order.coneDualNorm (p default) ≤ 1 :=
    Order.coneDualNorm_le_of_forall_unitBall fun y hy ↦
      coneSumTest_le_one_of_mem_unitBall C m c (fun r i ↦ hbound i r) default hy
  have hp_bdd : BddAbove ((p default) '' Order.unitBall
      (Order.ConeSum fun i : I ↦ (C i : Type u))) :=
    ⟨1, by
      rintro _ ⟨y, hy, rfl⟩
      exact coneSumTest_le_one_of_mem_unitBall C m c (fun r i ↦ hbound i r) default hy⟩
  have hp_norm_pos : 0 < Order.coneDualNorm (p default) :=
    Order.coneDualNorm_pos_of_ne_zero hp_bdd hp_ne
  have hp_le_div : p default x ≤ p default x / Order.coneDualNorm (p default) := by
    rw [le_div_iff₀ hp_norm_pos]
    calc
      p default x * Order.coneDualNorm (p default) ≤ p default x * 1 :=
        mul_le_mul_of_nonneg_left hp_norm_le_one zero_le
      _ = p default x := mul_one _
  exact ⟨p, hp_mem, hp_ne, hnorm_le_p_add.trans (add_le_add_left hp_le_div ε)⟩

/-- The canonical measurability structure on `Order.ConeSum (fun i ↦ (C i : Type u))` for an
arbitrary family `C : I → MeasurableCone Ctx`. -/
noncomputable def coneSumMeasurabilityStructure (C : I → MeasurableCone Ctx) :
    MeasurabilityStructure Ctx (Order.ConeSum fun i : I ↦ (C i : Type u)) where
  tests := coneSumTests C
  le_one_of_mem_unitBall := by
    rintro X p ⟨m, c, hbound, _, rfl⟩ r x hx
    exact coneSumTest_le_one_of_mem_unitBall C m c hbound r hx
  measurable_eval_of_mem_unitBall := by
    rintro X p ⟨m, c, hbound, hm, rfl⟩ x _
    exact measurable_eval_coneSumTest C m c hbound hm x
  comp_mem := by
    rintro X Y p ⟨m, c, hbound, hm, rfl⟩ φ hφ
    refine ⟨fun i s ↦ m i (φ s), c, fun s i ↦ hbound (φ s) i, fun i ↦ ?_, ?_⟩
    · rcases hm i with h0 | hmem
      · exact Or.inl (by funext s; simp [h0])
      · exact Or.inr ((C i).ms.comp_mem hmem hφ)
    · funext s
      ext x
      simp [coneSumTest_apply]
  sep := by
    intro x₁ x₂ h
    refine Order.ConeSum.ext (funext fun j ↦ (C j).ms.sep _ _ fun m₀ hm₀ ↦ ?_)
    have hp := h (coneSumSingleTest C j m₀ hm₀) (coneSumSingleTest_mem_coneSumTests C j m₀ hm₀)
    simpa only [coneSumSingleTest_apply] using hp
  norm_eq_sSup := MeasurabilityStructure.norm_eq_sSup_of_forall_pos
    (fun p hp y hy ↦ by
      rcases hp with ⟨m, c, hbound, _, rfl⟩
      exact coneSumTest_le_one_of_mem_unitBall C m c hbound default hy)
    (fun x hx ε hε ↦ coneSumTests_approx_norm C x hx hε)

/-- Unfolding identity for the test sets of `coneSumMeasurabilityStructure`. -/
@[simp]
theorem coneSumMeasurabilityStructure_tests (C : I → MeasurableCone Ctx) (X : Ctx.Obj) :
    (coneSumMeasurabilityStructure C).tests X = coneSumTests C X := by
  rfl

/-- The coproduct measurable cone on `Order.ConeSum (fun i ↦ (C i : Type u))` for an arbitrary
family `C : I → MeasurableCone Ctx`. -/
@[expose] noncomputable def coneSumMeasurableCone (C : I → MeasurableCone Ctx) :
    MeasurableCone Ctx :=
  MeasurableCone.of (Order.ConeSum fun i : I ↦ (C i : Type u))
    (coneSumMeasurabilityStructure C)

/-- Unfolding identity for `coneSumMeasurableCone`. -/
theorem coneSumMeasurableCone_def (C : I → MeasurableCone Ctx) :
    coneSumMeasurableCone C =
      MeasurableCone.of (Order.ConeSum fun i : I ↦ (C i : Type u))
        (coneSumMeasurabilityStructure C) := by
  rfl

/-- Carrier of `coneSumMeasurableCone`. -/
@[simp]
theorem coneSumMeasurableCone_carrier (C : I → MeasurableCone Ctx) :
    (coneSumMeasurableCone C : Type u) = Order.ConeSum fun i : I ↦ (C i : Type u) := by
  rfl

/-- Measurability tests of `coneSumMeasurableCone`. -/
@[simp]
theorem coneSumMeasurableCone_tests (C : I → MeasurableCone Ctx) (X : Ctx.Obj) :
    (coneSumMeasurableCone C).ms.tests X = coneSumTests C X := by
  rfl

/-! ### 3. Canonical Injections, Path Projections, and Countable Coproducts in `MeasurableCone` -/

/-- Canonical measurable cone injection `C j ⟶ coneSumMeasurableCone C` for any index type
`I : Type u`. -/
noncomputable def coneSumMeasurableInj (C : I → MeasurableCone Ctx) (j : I) :
    MeasurableConeHom (C j) (coneSumMeasurableCone C) where
  toConeHom := Order.ConeSum.inj (P := fun i : I ↦ (C i : Type u)) j
  map_measurablePath' X γ hγ := by
    rw [isMeasurablePath_iff]
    refine ⟨?_, ?_⟩
    · rw [Order.isConeBounded_iff]
      rcases Order.isConeBounded_iff.mp hγ.isConeBounded with ⟨M, hM⟩
      refine ⟨M, ?_⟩
      rintro _ ⟨r, rfl⟩
      change coneNorm (Order.ConeSum.inj (P := fun i : I ↦ (C i : Type u)) j (γ r)) ≤ M
      rw [Order.ConeSum.coneNorm_inj]
      exact hM (γ r) ⟨r, rfl⟩
    · intro Y p hp
      rcases hp with ⟨m, c, hbound, hm, rfl⟩
      have hEq : (fun q : Ctx.Carrier Y × Ctx.Carrier X ↦
          coneSumTest C m c hbound q.1
            (((Order.ConeSum.inj (P := fun i : I ↦ (C i : Type u)) j).toFun ∘ γ) q.2)) =
          fun q : Ctx.Carrier Y × Ctx.Carrier X ↦ c j * m j q.1 (γ q.2) := by
        funext q
        change coneSumTest C m c hbound q.1
          (Order.ConeSum.inj (P := fun i : I ↦ (C i : Type u)) j (γ q.2)) = _
        rw [coneSumTest_apply, tsum_eq_single j]
        · rw [Order.ConeSum.inj_apply_self]
        · intro i hij
          have h0 : (Order.ConeSum.inj (P := fun k : I ↦ (C k : Type u)) j (γ q.2)).toFun i = 0 :=
            Order.ConeSum.inj_apply_of_ne (P := fun k : I ↦ (C k : Type u)) j (γ q.2) hij
          rw [h0, Order.ConeLinearMap.map_zero, mul_zero]
      have hmeas : Measurable fun q : Ctx.Carrier Y × Ctx.Carrier X ↦ c j * m j q.1 (γ q.2) := by
        rcases hm j with h0 | hmem
        · have hzero : (fun q : Ctx.Carrier Y × Ctx.Carrier X ↦ c j * m j q.1 (γ q.2)) =
              fun _ ↦ 0 := by
            funext q
            rw [h0]
            change c j * (0 : Order.ConeDual (C j)) (γ q.2) = 0
            rw [Order.ConeLinearMap.zero_coe_apply, mul_zero]
          rw [hzero]
          exact measurable_const
        · exact (hγ.measurable_pair hmem).const_mul (c j)
      exact hEq.symm ▸ hmeas

/-- Unfolding identity for `coneSumMeasurableInj`. -/
theorem coneSumMeasurableInj_def (C : I → MeasurableCone Ctx) (j : I) :
    (coneSumMeasurableInj C j).toConeHom =
      Order.ConeSum.inj (P := fun i : I ↦ (C i : Type u)) j := by
  rfl

/-- Evaluation of `coneSumMeasurableInj`. -/
@[simp]
theorem coneSumMeasurableInj_apply (C : I → MeasurableCone Ctx) (j : I) (y : C j) :
    coneSumMeasurableInj C j y =
      Order.ConeSum.inj (P := fun i : I ↦ (C i : Type u)) j y := by
  rfl

/-- Self-coordinate of `coneSumMeasurableInj`. -/
theorem coneSumMeasurableInj_toFun_self (C : I → MeasurableCone Ctx) (j : I) (y : C j) :
    (coneSumMeasurableInj C j y).toFun j = y := by
  rw [coneSumMeasurableInj_apply]
  exact Order.ConeSum.inj_apply_self (P := fun i : I ↦ (C i : Type u)) j y

/-- Off-diagonal coordinate of `coneSumMeasurableInj`. -/
theorem coneSumMeasurableInj_toFun_of_ne (C : I → MeasurableCone Ctx) (j : I) (y : C j)
    {i : I} (h : i ≠ j) :
    (coneSumMeasurableInj C j y).toFun i = 0 := by
  rw [coneSumMeasurableInj_apply]
  exact Order.ConeSum.inj_apply_of_ne (P := fun k : I ↦ (C k : Type u)) j y h

/-- Every coordinate projection of a measurable path in `coneSumMeasurableCone C` is a measurable
path in `C j`. -/
theorem isMeasurablePath_coneSum_proj (C : I → MeasurableCone Ctx) {X : Ctx.Obj}
    {γ : Ctx.Carrier X → coneSumMeasurableCone C}
    (hγ : IsMeasurablePath (coneSumMeasurableCone C) X γ) (j : I) :
    IsMeasurablePath (C j) X (fun r ↦ (γ r).toFun j) := by
  rw [isMeasurablePath_iff]
  refine ⟨?_, ?_⟩
  · rw [Order.isConeBounded_iff]
    rcases Order.isConeBounded_iff.mp hγ.isConeBounded with ⟨M, hM⟩
    refine ⟨M, ?_⟩
    rintro _ ⟨r, rfl⟩
    exact (Order.ConeSum.coneNorm_apply_le (γ r) j).trans (hM (γ r) ⟨r, rfl⟩)
  · intro Y m₀ hm₀
    have hpair : Measurable fun p : Ctx.Carrier Y × Ctx.Carrier X ↦
        coneSumSingleTest C j m₀ hm₀ p.1 (γ p.2) :=
      hγ.measurable_pair (coneSumSingleTest_mem_coneSumTests C j m₀ hm₀)
    have hEq : (fun p : Ctx.Carrier Y × Ctx.Carrier X ↦ coneSumSingleTest C j m₀ hm₀ p.1 (γ p.2)) =
        fun p : Ctx.Carrier Y × Ctx.Carrier X ↦ m₀ p.1 ((γ p.2).toFun j) := by
      funext p
      exact coneSumSingleTest_apply C j m₀ hm₀ p.1 (γ p.2)
    rwa [hEq] at hpair

/-- Coordinate projection of a bundled `MeasurablePath` in `coneSumMeasurableCone C`. -/
noncomputable def MeasurablePath.coneSumProj {C : I → MeasurableCone Ctx} {X : Ctx.Obj}
    (γ : MeasurablePath (coneSumMeasurableCone C) X) (j : I) : MeasurablePath (C j) X :=
  ⟨fun r ↦ (γ r).toFun j, isMeasurablePath_coneSum_proj C γ.isMeasurablePath j⟩

/-- Unfolding identity for `MeasurablePath.coneSumProj`. -/
theorem MeasurablePath.coneSumProj_def {C : I → MeasurableCone Ctx} {X : Ctx.Obj}
    (γ : MeasurablePath (coneSumMeasurableCone C) X) (j : I) :
    γ.coneSumProj j =
      ⟨fun r ↦ (γ r).toFun j, isMeasurablePath_coneSum_proj C γ.isMeasurablePath j⟩ := by
  rfl

/-- Evaluation of `MeasurablePath.coneSumProj`. -/
@[simp]
theorem MeasurablePath.coneSumProj_apply {C : I → MeasurableCone Ctx} {X : Ctx.Obj}
    (γ : MeasurablePath (coneSumMeasurableCone C) X) (j : I) (r : Ctx.Carrier X) :
    γ.coneSumProj j r = (γ r).toFun j := by
  rfl

/-- Copairing morphism `coneSumMeasurableCone C ⟶ D` in `MeasurableCone Ctx` for a countable
index type `I`. -/
noncomputable def coneSumMeasurableDesc [Countable I] {C : I → MeasurableCone Ctx}
    {D : MeasurableCone Ctx} (f : ∀ i : I, MeasurableConeHom (C i) D) :
    MeasurableConeHom (coneSumMeasurableCone C) D where
  toConeHom := Order.ConeSum.desc (P := fun i : I ↦ (C i : Type u)) fun i ↦ (f i).toConeHom
  map_measurablePath' X γ hγ := by
    rw [isMeasurablePath_iff]
    refine ⟨?_, ?_⟩
    · rw [Order.isConeBounded_iff]
      rcases Order.isConeBounded_iff.mp hγ.isConeBounded with ⟨M, hM⟩
      refine ⟨M, ?_⟩
      rintro _ ⟨r, rfl⟩
      exact ((Order.ConeSum.desc (P := fun i : I ↦ (C i : Type u))
        fun i ↦ (f i).toConeHom).coneNorm_le (γ r)).trans (hM (γ r) ⟨r, rfl⟩)
    · intro Y q hq
      have hEq : (fun p : Ctx.Carrier Y × Ctx.Carrier X ↦
          q p.1 (((Order.ConeSum.desc (P := fun i : I ↦ (C i : Type u))
            (fun i ↦ (f i).toConeHom)).toFun ∘ γ) p.2)) =
          fun p : Ctx.Carrier Y × Ctx.Carrier X ↦ ∑' i : I, q p.1 (f i ((γ p.2).toFun i)) := by
        funext p
        exact coneDual_coneSum_desc_apply (fun i ↦ (f i).toConeHom) (q p.1) (γ p.2)
      have hmeas : Measurable fun p : Ctx.Carrier Y × Ctx.Carrier X ↦
          ∑' i : I, q p.1 (f i ((γ p.2).toFun i)) := by
        refine measurable_tsum_nnreal (fun i ↦ ?_) (fun p ↦ ?_)
        · have hproj := isMeasurablePath_coneSum_proj C hγ i
          have hcomp := (f i).map_isMeasurablePath hproj
          exact hcomp.measurable_pair hq
        · refine NNReal.summable_of_le (fun i ↦ ?_) (γ p.2).summable
          exact (D.ms.apply_le_coneNorm hq p.1 _).trans ((f i).coneNorm_le _)
      exact hEq.symm ▸ hmeas

/-- Unfolding identity for `coneSumMeasurableDesc`. -/
theorem coneSumMeasurableDesc_def [Countable I] {C : I → MeasurableCone Ctx}
    {D : MeasurableCone Ctx} (f : ∀ i : I, MeasurableConeHom (C i) D) :
    (coneSumMeasurableDesc f).toConeHom =
      Order.ConeSum.desc (P := fun i : I ↦ (C i : Type u)) fun i ↦ (f i).toConeHom := by
  rfl

/-- Evaluation of `coneSumMeasurableDesc`. -/
@[simp]
theorem coneSumMeasurableDesc_apply [Countable I] {C : I → MeasurableCone Ctx}
    {D : MeasurableCone Ctx} (f : ∀ i : I, MeasurableConeHom (C i) D)
    (x : coneSumMeasurableCone C) :
    coneSumMeasurableDesc f x =
      Order.ConeSum.desc (P := fun i : I ↦ (C i : Type u)) (fun i ↦ (f i).toConeHom) x := by
  rfl

/-- Factoring identity for `coneSumMeasurableDesc` along `coneSumMeasurableInj`. -/
@[simp]
theorem coneSumMeasurableDesc_comp_inj [Countable I] {C : I → MeasurableCone Ctx}
    {D : MeasurableCone Ctx} (f : ∀ i : I, MeasurableConeHom (C i) D) (j : I) :
    (coneSumMeasurableDesc f).comp (coneSumMeasurableInj C j) = f j := by
  ext y
  exact DFunLike.congr_fun
    (Order.ConeSum.desc_comp_inj (P := fun i : I ↦ (C i : Type u)) (fun i ↦ (f i).toConeHom) j) y

/-- Uniqueness of the copairing `coneSumMeasurableDesc` in `MeasurableCone Ctx`. -/
theorem eq_coneSumMeasurableDesc_of_comp_inj [Countable I] {C : I → MeasurableCone Ctx}
    {D : MeasurableCone Ctx} (f : ∀ i : I, MeasurableConeHom (C i) D)
    {g : MeasurableConeHom (coneSumMeasurableCone C) D}
    (hg : ∀ i : I, g.comp (coneSumMeasurableInj C i) = f i) :
    g = coneSumMeasurableDesc f := by
  ext x
  have hcone : g.toConeHom =
      Order.ConeSum.desc (P := fun i : I ↦ (C i : Type u)) fun i ↦ (f i).toConeHom :=
    Order.ConeSum.eq_desc_of_comp_inj (P := fun i : I ↦ (C i : Type u))
      (fun i ↦ (f i).toConeHom) fun i ↦ congrArg MeasurableConeHom.toConeHom (hg i)
  exact DFunLike.congr_fun hcone x

/-- The coproduct cofan on `coneSumMeasurableCone C` in `MeasurableCone Ctx`. -/
@[expose] noncomputable def coneSumMeasurableCofan (C : I → MeasurableCone Ctx) : Cofan C :=
  Cofan.mk (coneSumMeasurableCone C) (coneSumMeasurableInj C)

/-- Point of `coneSumMeasurableCofan`. -/
@[simp]
theorem coneSumMeasurableCofan_pt (C : I → MeasurableCone Ctx) :
    (coneSumMeasurableCofan C).pt = coneSumMeasurableCone C := by
  rfl

/-- Canonical injections of `coneSumMeasurableCofan`. -/
@[simp]
theorem coneSumMeasurableCofan_inj (C : I → MeasurableCone Ctx) (j : I) :
    (coneSumMeasurableCofan C).inj j = coneSumMeasurableInj C j := by
  rfl

/-- When `I` is countable, `coneSumMeasurableCofan C` is a colimit cofan in
`MeasurableCone Ctx`. -/
noncomputable def coneSumMeasurableCofanIsColimit [Countable I] (C : I → MeasurableCone Ctx) :
    IsColimit (coneSumMeasurableCofan C) :=
  Cofan.IsColimit.mk _
    (fun s ↦ coneSumMeasurableDesc fun i ↦ s.inj i)
    (fun s j ↦ coneSumMeasurableDesc_comp_inj (fun i ↦ s.inj i) j)
    (fun s _ hm ↦ eq_coneSumMeasurableDesc_of_comp_inj (fun i ↦ s.inj i) hm)

/-- Every countable index type `I : Type u` admits `I`-indexed coproducts in
`MeasurableCone Ctx`. -/
noncomputable instance instHasCoproductsOfShapeMeasurableCone (Ctx : MeasurabilityBase.{u})
    (I : Type u) [Countable I] : HasCoproductsOfShape I (MeasurableCone Ctx) := by
  refine ⟨fun F ↦ ?_⟩
  have : HasColimit (Discrete.functor (F.obj ∘ Discrete.mk)) :=
    HasColimit.mk ⟨coneSumMeasurableCofan (F.obj ∘ Discrete.mk),
      coneSumMeasurableCofanIsColimit (F.obj ∘ Discrete.mk)⟩
  exact hasColimit_of_iso Discrete.natIsoFunctor

end MeasurableConeSum

/-! ### 4. Integrability and Countable Coproducts in `IntegrableCone` -/

section IntegrableConeSum

variable {Ctx : MeasurabilityBase.{u}} {I : Type u}

/-- Finite-sum norm bound for coordinatewise cone integrals of a measurable path in
`coneSumMeasurableCone (fun i ↦ (C i).toMeasurableCone)`. -/
private theorem sum_coneNorm_coneIntegral_proj_le (C : I → IntegrableCone Ctx) {X : Ctx.Obj}
    (γ : MeasurablePath (coneSumMeasurableCone fun i ↦ (C i).toMeasurableCone) X)
    (μ : Measure (Ctx.Carrier X)) [IsFiniteMeasure μ] (s : Finset I) :
    ∑ i ∈ s, coneNorm ((C i).coneIntegral (γ.coneSumProj i) μ) ≤
      γ.pathNorm * (μ Set.univ).toNNReal := by
  classical
  let CM : I → MeasurableCone Ctx := fun i ↦ (C i).toMeasurableCone
  let x : ∀ i : I, C i := fun i ↦ (C i).coneIntegral (γ.coneSumProj i) μ
  by_cases hs : s = ∅
  · subst hs
    simp
  have hs_ne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr hs
  have hs_pos : (0 : ℝ≥0) < (s.card : ℝ≥0) := Nat.cast_pos.mpr hs_ne.card_pos
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let δ : ℝ≥0 := ε / (s.card : ℝ≥0)
  have hδ : 0 < δ := div_pos hε hs_pos
  have hchoice : ∀ i : I, ∃ m : Ctx.Carrier Ctx.zero → Order.ConeDual (C i),
      ∃ c : ℝ≥0,
        (m = 0 ∨ m ∈ (C i).ms.tests Ctx.zero) ∧
        (∀ r : Ctx.Carrier Ctx.zero, c * Order.coneDualNorm (m r) ≤ 1) ∧
        (i ∈ s → coneNorm (x i) ≤ c * m default (x i) + δ) ∧
        (i ∉ s → c = 0) := by
    intro i
    by_cases his : i ∈ s
    · by_cases hx0 : x i = 0
      · refine ⟨0, 0, Or.inl rfl, fun _ ↦ by simp, fun _ ↦ ?_, fun hni ↦ (hni his).elim⟩
        rw [hx0, Order.coneNorm_zero]
        exact zero_le
      · obtain ⟨mi, hmi_mem, hmi_ne, hmi_le⟩ := (C i).ms.norm_le_div_add_of_pos hx0 hδ
        have hpos : 0 < Order.coneDualNorm (mi default) :=
          Order.coneDualNorm_pos_of_ne_zero
            ((C i).ms.bddAbove_image_unitBall hmi_mem default) hmi_ne
        refine ⟨mi, (Order.coneDualNorm (mi default))⁻¹, Or.inr hmi_mem, fun r ↦ ?_,
          fun _ ↦ by simpa only [div_eq_inv_mul] using hmi_le, fun hni ↦ (hni his).elim⟩
        have hr : r = default := Subsingleton.elim r default
        subst hr
        rw [inv_mul_cancel₀ hpos.ne']
    · exact ⟨0, 0, Or.inl rfl, fun _ ↦ by simp, fun hi ↦ (his hi).elim, fun _ ↦ rfl⟩
  choose m c hm_mem hbound hle_s hc_out using hchoice
  let p := coneSumTest CM m c (fun r i ↦ hbound i r)
  have hsum_le_add : ∑ i ∈ s, coneNorm (x i) ≤
      (∑ i ∈ s, c i * m i default (x i)) + ε := by
    calc
      ∑ i ∈ s, coneNorm (x i)
          ≤ ∑ i ∈ s, (c i * m i default (x i) + δ) :=
            Finset.sum_le_sum fun i hi ↦ hle_s i hi
      _ = (∑ i ∈ s, c i * m i default (x i)) + ∑ _i ∈ s, δ := Finset.sum_add_distrib
      _ = (∑ i ∈ s, c i * m i default (x i)) + ε := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hs_pos.ne']
  have hterm_int : ∀ i : I,
      ((c i * m i default (x i) : ℝ≥0) : ℝ≥0∞) =
        ∫⁻ r, ((c i * m i default ((γ r).toFun i) : ℝ≥0) : ℝ≥0∞) ∂μ := by
    intro i
    rcases hm_mem i with h0 | hmem
    · have hzeroL : c i * m i default (x i) = 0 := by
        rw [h0]
        change c i * (0 : Order.ConeDual (C i)) (x i) = 0
        rw [Order.ConeLinearMap.zero_coe_apply, mul_zero]
      have hzeroR : ∀ r : Ctx.Carrier X, c i * m i default ((γ r).toFun i) = 0 := by
        intro r
        rw [h0]
        change c i * (0 : Order.ConeDual (C i)) ((γ r).toFun i) = 0
        rw [Order.ConeLinearMap.zero_coe_apply, mul_zero]
      simp [hzeroL, hzeroR]
    · rw [ENNReal.coe_mul, (C i).test_coneIntegral (γ.coneSumProj i) μ hmem]
      rw [← lintegral_const_mul (c i : ℝ≥0∞)
        (((γ.coneSumProj i).measurable_test_comp hmem).coe_nnreal_ennreal)]
      simp only [MeasurablePath.coneSumProj_apply, ENNReal.coe_mul]
  have hterm_meas : ∀ i : I,
      Measurable fun r : Ctx.Carrier X ↦ ((c i * m i default ((γ r).toFun i) : ℝ≥0) : ℝ≥0∞) := by
    intro i
    rcases hm_mem i with h0 | hmem
    · have hzero : (fun r : Ctx.Carrier X ↦
          ((c i * m i default ((γ r).toFun i) : ℝ≥0) : ℝ≥0∞)) = fun _ ↦ 0 := by
        funext r
        rw [h0]
        change ((c i * (0 : Order.ConeDual (C i)) ((γ r).toFun i) : ℝ≥0) : ℝ≥0∞) = 0
        rw [Order.ConeLinearMap.zero_coe_apply, mul_zero, ENNReal.coe_zero]
      rw [hzero]
      exact measurable_const
    · exact (((γ.coneSumProj i).measurable_test_comp hmem).const_mul (c i)).coe_nnreal_ennreal
  have hsum_le_M : ∑ i ∈ s, c i * m i default (x i) ≤ γ.pathNorm * (μ Set.univ).toNNReal := by
    refine ENNReal.coe_le_coe.mp ?_
    calc
      ((∑ i ∈ s, c i * m i default (x i) : ℝ≥0) : ℝ≥0∞)
          = ∑ i ∈ s, ((c i * m i default (x i) : ℝ≥0) : ℝ≥0∞) := by push_cast; rfl
      _ = ∑ i ∈ s, ∫⁻ r, ((c i * m i default ((γ r).toFun i) : ℝ≥0) : ℝ≥0∞) ∂μ :=
            Finset.sum_congr rfl fun i _ ↦ hterm_int i
      _ = ∫⁻ r, (∑ i ∈ s, ((c i * m i default ((γ r).toFun i) : ℝ≥0) : ℝ≥0∞)) ∂μ :=
            (lintegral_finset_sum_meas s fun i _ ↦ hterm_meas i).symm
      _ = ∫⁻ r, (p default (γ r) : ℝ≥0∞) ∂μ := by
            refine lintegral_congr fun r ↦ ?_
            let yr : Order.ConeSum fun i : I ↦ (CM i : Type u) := γ r
            have hp_r : p default yr = ∑ i ∈ s, c i * m i default (yr.toFun i) := by
              rw [coneSumTest_apply CM m c (fun r' i ↦ hbound i r') default yr, tsum_eq_sum (s :=
                s)]
              intro i hi
              rw [hc_out i hi, zero_mul]
            have hcast : (∑ i ∈ s, ((c i * m i default (yr.toFun i) : ℝ≥0) : ℝ≥0∞)) =
                ((∑ i ∈ s, c i * m i default (yr.toFun i) : ℝ≥0) : ℝ≥0∞) := by
              push_cast; rfl
            change (∑ i ∈ s, ((c i * m i default (yr.toFun i) : ℝ≥0) : ℝ≥0∞)) =
              (p default yr : ℝ≥0∞)
            rw [hcast, hp_r]
      _ ≤ ∫⁻ _r, (γ.pathNorm : ℝ≥0∞) ∂μ := by
            refine lintegral_mono fun r ↦ ENNReal.coe_le_coe.mpr ?_
            exact (coneSumTest_le_coneNorm CM m c (fun r' i ↦ hbound i r') default (γ r)).trans
              (γ.coneNorm_apply_le_pathNorm r)
      _ = (γ.pathNorm : ℝ≥0∞) * μ Set.univ := by rw [lintegral_const]
      _ = ((γ.pathNorm * (μ Set.univ).toNNReal : ℝ≥0) : ℝ≥0∞) := by
            rw [ENNReal.coe_mul, ENNReal.coe_toNNReal (measure_ne_top μ Set.univ)]
  exact hsum_le_add.trans (add_le_add_left hsum_le_M ε)

/-- The coordinatewise integral element satisfies `HasConeIntegral` in the countable coproduct
measurable cone. -/
private theorem hasConeIntegral_coneSum_coord [Countable I] (C : I → IntegrableCone Ctx)
    {X : Ctx.Obj}
    (γ : MeasurablePath (coneSumMeasurableCone fun i ↦ (C i).toMeasurableCone) X)
    (μ : Measure (Ctx.Carrier X)) [IsFiniteMeasure μ] :
    let xFun : ∀ i : I, C i := fun i ↦ (C i).coneIntegral (γ.coneSumProj i) μ
    let hx_sum : Summable fun i : I ↦ coneNorm (xFun i) :=
      summable_nnreal_of_sum_le fun s ↦ sum_coneNorm_coneIntegral_proj_le C γ μ s
    HasConeIntegral (coneSumMeasurableCone fun i : I ↦ (C i).toMeasurableCone) γ μ
      (Order.ConeSum.mk' xFun hx_sum) := by
  intro xFun hx_sum
  let CM : I → MeasurableCone Ctx := fun i ↦ (C i).toMeasurableCone
  let x : Order.ConeSum fun i : I ↦ (C i : Type u) := Order.ConeSum.mk' xFun hx_sum
  refine hasConeIntegral_iff.mpr ?_
  intro p hp
  rcases hp with ⟨m, c, hbound, hm, rfl⟩
  have hx_term_sum : Summable fun i : I ↦ c i * m i default (x.toFun i) :=
    summable_coneSumTest_term CM m c hbound default x
  have hterm_meas : ∀ i : I,
      AEMeasurable (fun r : Ctx.Carrier X ↦
        ((c i * m i default ((γ r).toFun i) : ℝ≥0) : ℝ≥0∞)) μ := by
    intro i
    rcases hm i with h0 | hmem
    · have hzero : (fun r : Ctx.Carrier X ↦
          ((c i * m i default ((γ r).toFun i) : ℝ≥0) : ℝ≥0∞)) = fun _ ↦ 0 := by
        funext r
        rw [h0]
        change ((c i * (0 : Order.ConeDual (C i)) ((γ r).toFun i) : ℝ≥0) : ℝ≥0∞) = 0
        rw [Order.ConeLinearMap.zero_coe_apply, mul_zero, ENNReal.coe_zero]
      rw [hzero]
      exact measurable_const.aemeasurable
    · have hm' := ((γ.coneSumProj i).measurable_test_comp hmem).const_mul (c i)
      exact hm'.coe_nnreal_ennreal.aemeasurable
  calc
    (coneSumTest CM m c hbound default x : ℝ≥0∞)
        = ((∑' i : I, c i * m i default (x.toFun i) : ℝ≥0) : ℝ≥0∞) := by
          rw [coneSumTest_apply]
    _ = ∑' i : I, ((c i * m i default (x.toFun i) : ℝ≥0) : ℝ≥0∞) :=
          ENNReal.coe_tsum hx_term_sum
    _ = ∑' i : I, ∫⁻ r, ((c i * m i default ((γ r).toFun i) : ℝ≥0) : ℝ≥0∞) ∂μ := by
          congr 1
          funext i
          rcases hm i with h0 | hmem
          · have hzeroL : c i * m i default (x.toFun i) = 0 := by
              rw [h0]
              change c i * (0 : Order.ConeDual (C i)) (x.toFun i) = 0
              rw [Order.ConeLinearMap.zero_coe_apply, mul_zero]
            have hzeroR : ∀ r : Ctx.Carrier X, c i * m i default ((γ r).toFun i) = 0 := by
              intro r
              rw [h0]
              change c i * (0 : Order.ConeDual (C i)) ((γ r).toFun i) = 0
              rw [Order.ConeLinearMap.zero_coe_apply, mul_zero]
            simp [hzeroL, hzeroR]
          · change ((c i * m i default ((C i).coneIntegral (γ.coneSumProj i) μ) : ℝ≥0) :
              ℝ≥0∞) = _
            rw [ENNReal.coe_mul, (C i).test_coneIntegral (γ.coneSumProj i) μ hmem]
            rw [← lintegral_const_mul (c i : ℝ≥0∞)
              (((γ.coneSumProj i).measurable_test_comp hmem).coe_nnreal_ennreal)]
            simp only [MeasurablePath.coneSumProj_apply, ENNReal.coe_mul]
    _ = ∫⁻ r, ∑' i : I, ((c i * m i default ((γ r).toFun i) : ℝ≥0) : ℝ≥0∞) ∂μ :=
          (lintegral_tsum hterm_meas).symm
    _ = ∫⁻ r, (coneSumTest CM m c hbound default (γ r) : ℝ≥0∞) ∂μ := by
          refine lintegral_congr fun r ↦ ?_
          let yr : Order.ConeSum fun i : I ↦ (CM i : Type u) := γ r
          change ∑' i : I, ((c i * m i default (yr.toFun i) : ℝ≥0) : ℝ≥0∞) =
            (coneSumTest CM m c hbound default yr : ℝ≥0∞)
          rw [coneSumTest_apply CM m c hbound default yr,
            ENNReal.coe_tsum (summable_coneSumTest_term CM m c hbound default yr)]

/-- Countable coproducts of integrable cones are integrable. -/
theorem isIntegrableCone_coneSum [Countable I] (C : I → IntegrableCone Ctx) :
    IsIntegrableCone (coneSumMeasurableCone fun i : I ↦ (C i).toMeasurableCone) := by
  rw [isIntegrableCone_iff]
  intro X γ μ _
  exact ⟨_, hasConeIntegral_coneSum_coord C γ μ⟩

/-- The countable coproduct integrable cone `coneSumIntegrableCone C` for a countable family
`C : I → IntegrableCone Ctx`. -/
@[expose] noncomputable def coneSumIntegrableCone [Countable I] (C : I → IntegrableCone Ctx) :
    IntegrableCone Ctx :=
  IntegrableCone.of (coneSumMeasurableCone fun i : I ↦ (C i).toMeasurableCone)
    (isIntegrableCone_coneSum C)

/-- Unfolding identity for `coneSumIntegrableCone`. -/
theorem coneSumIntegrableCone_def [Countable I] (C : I → IntegrableCone Ctx) :
    coneSumIntegrableCone C =
      IntegrableCone.of (coneSumMeasurableCone fun i : I ↦ (C i).toMeasurableCone)
        (isIntegrableCone_coneSum C) := by
  rfl

/-- Carrier of `coneSumIntegrableCone`. -/
theorem coneSumIntegrableCone_carrier [Countable I] (C : I → IntegrableCone Ctx) :
    (coneSumIntegrableCone C : Type u) = Order.ConeSum fun i : I ↦ (C i : Type u) := by
  rfl

/-- Underlying measurable cone of `coneSumIntegrableCone`. -/
@[simp]
theorem coneSumIntegrableCone_toMeasurableCone [Countable I] (C : I → IntegrableCone Ctx) :
    (coneSumIntegrableCone C).toMeasurableCone =
      coneSumMeasurableCone fun i : I ↦ (C i).toMeasurableCone := by
  rfl

/-- Cone integrals in `coneSumIntegrableCone C` are computed coordinatewise. -/
theorem coneSumIntegrableCone_coneIntegral_apply [Countable I] (C : I → IntegrableCone Ctx)
    {X : Ctx.Obj}
    (γ : MeasurablePath (coneSumIntegrableCone C).toMeasurableCone X)
    (μ : Measure (Ctx.Carrier X)) [IsFiniteMeasure μ] (i : I) :
    ((coneSumIntegrableCone C).coneIntegral γ μ).toFun i =
      (C i).coneIntegral (γ.coneSumProj i) μ := by
  have hx_int := hasConeIntegral_coneSum_coord C γ μ
  have heq := (coneSumIntegrableCone C).coneIntegral_eq_of_hasConeIntegral hx_int
  exact congrArg (fun z : Order.ConeSum (fun j : I ↦ (C j : Type u)) ↦ z.toFun i) heq

/-- Canonical integrable cone injection `C j ⟶ coneSumIntegrableCone C`. -/
noncomputable def coneSumIntegrableInj [Countable I] (C : I → IntegrableCone Ctx) (j : I) :
    IntegrableConeHom (C j) (coneSumIntegrableCone C) where
  toMeasurableConeHom := coneSumMeasurableInj (fun i ↦ (C i).toMeasurableCone) j
  map_coneIntegral' X β μ _ := by
    let injJ : MeasurableConeHom (C j).toMeasurableCone
        (coneSumIntegrableCone C).toMeasurableCone :=
      coneSumMeasurableInj (fun k ↦ (C k).toMeasurableCone) j
    refine Order.ConeSum.ext (funext fun i ↦ ?_)
    rw [coneSumIntegrableCone_coneIntegral_apply C (injJ.mapPath β) μ i]
    by_cases hij : i = j
    · subst hij
      have hproj : (injJ.mapPath β).coneSumProj i = β := MeasurablePath.ext fun r ↦ by
        change (coneSumMeasurableInj (fun k ↦ (C k).toMeasurableCone) i (β r)).toFun i = β r
        exact coneSumMeasurableInj_toFun_self (fun k ↦ (C k).toMeasurableCone) i (β r)
      rw [hproj]
      exact coneSumMeasurableInj_toFun_self (fun k ↦ (C k).toMeasurableCone) i _
    · have hproj : (injJ.mapPath β).coneSumProj i =
          MeasurablePath.const (C i).toMeasurableCone X 0 := MeasurablePath.ext fun r ↦ by
        change (coneSumMeasurableInj (fun k ↦ (C k).toMeasurableCone) j (β r)).toFun i = 0
        exact coneSumMeasurableInj_toFun_of_ne (fun k ↦ (C k).toMeasurableCone) j (β r) hij
      rw [hproj, (C i).coneIntegral_const, smul_zero]
      exact coneSumMeasurableInj_toFun_of_ne (fun k ↦ (C k).toMeasurableCone) j _ hij

/-- Unfolding identity for `coneSumIntegrableInj`. -/
theorem coneSumIntegrableInj_def [Countable I] (C : I → IntegrableCone Ctx) (j : I) :
    (coneSumIntegrableInj C j).toMeasurableConeHom =
      coneSumMeasurableInj (fun i ↦ (C i).toMeasurableCone) j := by
  rfl

/-- Evaluation of `coneSumIntegrableInj`. -/
@[simp]
theorem coneSumIntegrableInj_apply [Countable I] (C : I → IntegrableCone Ctx) (j : I) (y : C j) :
    coneSumIntegrableInj C j y =
      Order.ConeSum.inj (P := fun i : I ↦ (C i : Type u)) j y := by
  rfl

/-- Copairing morphism `coneSumIntegrableCone C ⟶ D` in `IntegrableCone Ctx` for a countable
index type `I`. -/
noncomputable def coneSumIntegrableDesc [Countable I] {C : I → IntegrableCone Ctx}
    {D : IntegrableCone Ctx} (f : ∀ i : I, IntegrableConeHom (C i) D) :
    IntegrableConeHom (coneSumIntegrableCone C) D where
  toMeasurableConeHom := coneSumMeasurableDesc fun i ↦ (f i).toMeasurableConeHom
  map_coneIntegral' X γ μ _ := by
    let g : MeasurableConeHom (coneSumIntegrableCone C).toMeasurableCone D.toMeasurableCone :=
      coneSumMeasurableDesc fun i ↦ (f i).toMeasurableConeHom
    let x : Order.ConeSum fun i : I ↦ (C i : Type u) := (coneSumIntegrableCone C).coneIntegral γ μ
    symm
    refine D.coneIntegral_eq_of_hasConeIntegral (hasConeIntegral_iff.mpr fun q hq ↦ ?_)
    have hx_sum : Summable fun i : I ↦ q default (f i (x.toFun i)) :=
      NNReal.summable_of_le (fun i ↦ (D.ms.apply_le_coneNorm hq default _).trans
        ((f i).coneNorm_le _)) x.summable
    have hγ_sum : ∀ r : Ctx.Carrier X, Summable fun i : I ↦ q default (f i ((γ r).toFun i)) :=
      fun r ↦ NNReal.summable_of_le (fun i ↦ (D.ms.apply_le_coneNorm hq default _).trans
        ((f i).coneNorm_le _)) (γ r).summable
    have hmeas : ∀ i : I,
        AEMeasurable (fun r : Ctx.Carrier X ↦ (q default (f i ((γ r).toFun i)) : ℝ≥0∞)) μ := by
      intro i
      have hp := ((f i).toMeasurableConeHom.mapPath (γ.coneSumProj i)).measurable_test_comp hq
      exact hp.coe_nnreal_ennreal.aemeasurable
    calc
      (q default (g x) : ℝ≥0∞)
          = ((∑' i : I, q default (f i (x.toFun i)) : ℝ≥0) : ℝ≥0∞) := by
            congr 1
            exact coneDual_coneSum_desc_apply
              (fun i ↦ (f i).toMeasurableConeHom.toConeHom) (q default) x
      _ = ∑' i : I, (q default (f i (x.toFun i)) : ℝ≥0∞) := ENNReal.coe_tsum hx_sum
      _ = ∑' i : I, ∫⁻ r, (q default (f i ((γ r).toFun i)) : ℝ≥0∞) ∂μ := by
            congr 1
            funext i
            change (q default (f i (((coneSumIntegrableCone C).coneIntegral γ μ).toFun i)) :
              ℝ≥0∞) = _
            rw [coneSumIntegrableCone_coneIntegral_apply C γ μ i,
              (f i).map_coneIntegral (γ.coneSumProj i) μ,
              D.test_coneIntegral ((f i).toMeasurableConeHom.mapPath (γ.coneSumProj i)) μ hq]
            rfl
      _ = ∫⁻ r, ∑' i : I, (q default (f i ((γ r).toFun i)) : ℝ≥0∞) ∂μ :=
            (lintegral_tsum hmeas).symm
      _ = ∫⁻ r, (q default (g.mapPath γ r) : ℝ≥0∞) ∂μ := by
            refine lintegral_congr fun r ↦ ?_
            rw [← ENNReal.coe_tsum (hγ_sum r)]
            congr 1
            exact (coneDual_coneSum_desc_apply
              (fun i ↦ (f i).toMeasurableConeHom.toConeHom) (q default) (γ r)).symm

/-- Unfolding identity for `coneSumIntegrableDesc`. -/
theorem coneSumIntegrableDesc_def [Countable I] {C : I → IntegrableCone Ctx}
    {D : IntegrableCone Ctx} (f : ∀ i : I, IntegrableConeHom (C i) D) :
    (coneSumIntegrableDesc f).toMeasurableConeHom =
      coneSumMeasurableDesc fun i ↦ (f i).toMeasurableConeHom := by
  rfl

/-- Evaluation of `coneSumIntegrableDesc`. -/
@[simp]
theorem coneSumIntegrableDesc_apply [Countable I] {C : I → IntegrableCone Ctx}
    {D : IntegrableCone Ctx} (f : ∀ i : I, IntegrableConeHom (C i) D)
    (x : coneSumIntegrableCone C) :
    coneSumIntegrableDesc f x =
      Order.ConeSum.desc (P := fun i : I ↦ (C i : Type u))
        (fun i ↦ (f i).toMeasurableConeHom.toConeHom) x := by
  rfl

/-- Factoring identity for `coneSumIntegrableDesc` along `coneSumIntegrableInj`. -/
@[simp]
theorem coneSumIntegrableDesc_comp_inj [Countable I] {C : I → IntegrableCone Ctx}
    {D : IntegrableCone Ctx} (f : ∀ i : I, IntegrableConeHom (C i) D) (j : I) :
    (coneSumIntegrableDesc f).comp (coneSumIntegrableInj C j) = f j := by
  ext y
  exact DFunLike.congr_fun
    (Order.ConeSum.desc_comp_inj (P := fun i : I ↦ (C i : Type u))
      (fun i ↦ (f i).toMeasurableConeHom.toConeHom) j) y

/-- Uniqueness of the copairing `coneSumIntegrableDesc` in `IntegrableCone Ctx`. -/
theorem eq_coneSumIntegrableDesc_of_comp_inj [Countable I] {C : I → IntegrableCone Ctx}
    {D : IntegrableCone Ctx} (f : ∀ i : I, IntegrableConeHom (C i) D)
    {g : IntegrableConeHom (coneSumIntegrableCone C) D}
    (hg : ∀ i : I, g.comp (coneSumIntegrableInj C i) = f i) :
    g = coneSumIntegrableDesc f := by
  ext x
  have hcone : g.toMeasurableConeHom.toConeHom =
      Order.ConeSum.desc (P := fun i : I ↦ (C i : Type u))
        fun i ↦ (f i).toMeasurableConeHom.toConeHom :=
    Order.ConeSum.eq_desc_of_comp_inj (P := fun i : I ↦ (C i : Type u))
      (fun i ↦ (f i).toMeasurableConeHom.toConeHom) fun i ↦
        congrArg (fun h ↦ h.toMeasurableConeHom.toConeHom) (hg i)
  exact DFunLike.congr_fun hcone x

/-- The coproduct cofan on `coneSumIntegrableCone C` in `IntegrableCone Ctx`. -/
@[expose] noncomputable def coneSumIntegrableCofan [Countable I] (C : I → IntegrableCone Ctx) :
    Cofan C :=
  Cofan.mk (coneSumIntegrableCone C) (coneSumIntegrableInj C)

/-- Point of `coneSumIntegrableCofan`. -/
@[simp]
theorem coneSumIntegrableCofan_pt [Countable I] (C : I → IntegrableCone Ctx) :
    (coneSumIntegrableCofan C).pt = coneSumIntegrableCone C := by
  rfl

/-- Canonical injections of `coneSumIntegrableCofan`. -/
@[simp]
theorem coneSumIntegrableCofan_inj [Countable I] (C : I → IntegrableCone Ctx) (j : I) :
    (coneSumIntegrableCofan C).inj j = coneSumIntegrableInj C j := by
  rfl

/-- When `I` is countable, `coneSumIntegrableCofan C` is a colimit cofan in
`IntegrableCone Ctx`. -/
noncomputable def coneSumIntegrableCofanIsColimit [Countable I] (C : I → IntegrableCone Ctx) :
    IsColimit (coneSumIntegrableCofan C) :=
  Cofan.IsColimit.mk _
    (fun s ↦ coneSumIntegrableDesc fun i ↦ s.inj i)
    (fun s j ↦ coneSumIntegrableDesc_comp_inj (fun i ↦ s.inj i) j)
    (fun s _ hm ↦ eq_coneSumIntegrableDesc_of_comp_inj (fun i ↦ s.inj i) hm)

/-- Every countable index type `I : Type u` admits `I`-indexed coproducts in
`IntegrableCone Ctx`. -/
noncomputable instance instHasCoproductsOfShapeIntegrableCone (Ctx : MeasurabilityBase.{u})
    (I : Type u) [Countable I] : HasCoproductsOfShape I (IntegrableCone Ctx) := by
  refine ⟨fun F ↦ ?_⟩
  have : HasColimit (Discrete.functor (F.obj ∘ Discrete.mk)) :=
    HasColimit.mk ⟨coneSumIntegrableCofan (F.obj ∘ Discrete.mk),
      coneSumIntegrableCofanIsColimit (F.obj ∘ Discrete.mk)⟩
  exact hasColimit_of_iso Discrete.natIsoFunctor

end IntegrableConeSum

/-! ### 5. Concrete Non-Vacuity Witnesses -/

section Witnesses

/-- Summability of the lifted dyadic sequence in `ULiftCone ℝ≥0`. -/
private theorem summable_ulift_half_pow_succ :
    Summable (fun n : ULift.{u} ℕ ↦
      coneNorm (Order.ULiftCone.up.{u} ((2⁻¹ : ℝ≥0) ^ (n.down + 1)))) := by
  rw [← ENNReal.tsum_coe_ne_top_iff_summable]
  have hEq : (fun n : ULift.{u} ℕ ↦
      (coneNorm (Order.ULiftCone.up.{u} ((2⁻¹ : ℝ≥0) ^ (n.down + 1))) : ℝ≥0∞)) =
      fun n : ULift.{u} ℕ ↦ (((2⁻¹ : ℝ≥0) ^ (Equiv.ulift n + 1) : ℝ≥0) : ℝ≥0∞) := by
    funext n
    rw [Order.ULiftCone.coneNorm_eq, Order.coneNorm_nnreal]
    rfl
  rw [hEq, Equiv.tsum_eq (Equiv.ulift (α := ℕ))
    (fun n : ℕ ↦ (((2⁻¹ : ℝ≥0) ^ (n + 1) : ℝ≥0) : ℝ≥0∞)), ennreal_tsum_half_pow_succ]
  exact ENNReal.one_ne_top

/-- Non-vacuity witness on a two-point index set `ULift.{u} Bool`: the coproduct of two copies of
`unitIntegrableCone Ctx` contains a nonzero element of norm `3` whose cone integral against a
Dirac measure recovers the element coordinatewise. -/
theorem coneSumIntegrableCone_bool_witness (Ctx : MeasurabilityBase.{u}) (X : Ctx.Obj)
    (r₀ : Ctx.Carrier X) :
    let C : ULift.{u} Bool → IntegrableCone Ctx := fun _ ↦ unitIntegrableCone Ctx
    let x : coneSumIntegrableCone C :=
      Order.ConeSum.mk'
        (fun b : ULift.{u} Bool ↦ Order.ULiftCone.up.{u} (if b.down then (1 : ℝ≥0) else 2))
        Summable.of_finite
    x ≠ 0 ∧ coneNorm x = 3 ∧
      (coneSumIntegrableCone C).coneIntegral
        (MeasurablePath.const (coneSumIntegrableCone C).toMeasurableCone X x)
        (Measure.dirac r₀) = x := by
  intro C x
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    have htrue := congrArg (fun z : coneSumIntegrableCone C ↦ z.toFun (ULift.up true)) h0
    have h10 : (1 : ℝ≥0) = 0 := congrArg Order.ULiftCone.down htrue
    exact one_ne_zero h10
  · let x' : Order.ConeSum (fun _ : ULift.{u} Bool ↦ Order.ULiftCone.{u} ℝ≥0) := x
    change coneNorm x' = 3
    rw [Order.ConeSum.coneNorm_def, tsum_fintype]
    have huniv : (Finset.univ : Finset (ULift.{u} Bool)) = {ULift.up true, ULift.up false} := by
      ext ⟨b⟩
      cases b <;> simp
    rw [huniv, Finset.sum_pair (by intro h; cases h)]
    change coneNorm (Order.ULiftCone.up.{u} (1 : ℝ≥0)) +
      coneNorm (Order.ULiftCone.up.{u} (2 : ℝ≥0)) = 3
    rw [Order.ULiftCone.coneNorm_eq, Order.ULiftCone.coneNorm_eq,
      Order.coneNorm_nnreal, Order.coneNorm_nnreal]
    norm_num
  · rw [(coneSumIntegrableCone C).coneIntegral_dirac, MeasurablePath.const_apply]

/-- Non-vacuity witness on the countably infinite index set `ULift.{u} ℕ`: the coproduct of
countably many copies of `unitIntegrableCone Ctx` contains a strictly positive geometric sequence
of total norm `1` whose cone integral against a Dirac measure recovers the element. -/
theorem coneSumIntegrableCone_nat_witness (Ctx : MeasurabilityBase.{u}) (X : Ctx.Obj)
    (r₀ : Ctx.Carrier X) :
    let C : ULift.{u} ℕ → IntegrableCone Ctx := fun _ ↦ unitIntegrableCone Ctx
    ∃ y : coneSumIntegrableCone C,
      (∀ n : ULift.{u} ℕ, y.toFun n = Order.ULiftCone.up.{u} ((2⁻¹ : ℝ≥0) ^ (n.down + 1))) ∧
      y ≠ 0 ∧ coneNorm y = 1 ∧
      (coneSumIntegrableCone C).coneIntegral
        (MeasurablePath.const (coneSumIntegrableCone C).toMeasurableCone X y)
        (Measure.dirac r₀) = y := by
  intro C
  let y : Order.ConeSum (fun _ : ULift.{u} ℕ ↦ Order.ULiftCone.{u} ℝ≥0) :=
    Order.ConeSum.mk'
      (fun n : ULift.{u} ℕ ↦ Order.ULiftCone.up.{u} ((2⁻¹ : ℝ≥0) ^ (n.down + 1)))
      summable_ulift_half_pow_succ
  refine ⟨y, fun _ ↦ rfl, ?_, ?_, ?_⟩
  · intro h0
    have hzero := congrArg (fun z : coneSumIntegrableCone C ↦ z.toFun (ULift.up 0)) h0
    have hhalf : (2⁻¹ : ℝ≥0) ^ (0 + 1) = 0 := congrArg Order.ULiftCone.down hzero
    exact pow_ne_zero 1 (inv_ne_zero (by norm_num)) hhalf
  · change coneNorm y = 1
    rw [Order.ConeSum.coneNorm_def]
    refine ENNReal.coe_injective ?_
    rw [ENNReal.coe_tsum y.summable, ENNReal.coe_one]
    have hEq : (fun n : ULift.{u} ℕ ↦ (coneNorm (y.toFun n) : ℝ≥0∞)) =
        fun n : ULift.{u} ℕ ↦ (((2⁻¹ : ℝ≥0) ^ (Equiv.ulift n + 1) : ℝ≥0) : ℝ≥0∞) := by
      funext n
      change (coneNorm (Order.ULiftCone.up.{u} ((2⁻¹ : ℝ≥0) ^ (n.down + 1))) : ℝ≥0∞) = _
      rw [Order.ULiftCone.coneNorm_eq, Order.coneNorm_nnreal]
      rfl
    rw [hEq, Equiv.tsum_eq (Equiv.ulift (α := ℕ))
      (fun n : ℕ ↦ (((2⁻¹ : ℝ≥0) ^ (n + 1) : ℝ≥0) : ℝ≥0∞)), ennreal_tsum_half_pow_succ]
  · rw [(coneSumIntegrableCone C).coneIntegral_dirac]
    rfl

end Witnesses

end MeasureTheory
