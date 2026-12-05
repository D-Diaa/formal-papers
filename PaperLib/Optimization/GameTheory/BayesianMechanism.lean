module

public import PaperLib.Optimization.GameTheory.SingleItemAuction
public import PaperLib.Statistics.Survival.Defs
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Defs.Unbundled

import Mathlib.Analysis.Convex.Combination
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Single-Parameter Bayesian Mechanisms and Myerson's Characterization

Single-parameter direct revelation mechanisms, downward-closed feasibility, Bayesian incentive
compatibility, and Myerson's characterization and expected-revenue decomposition for arbitrary
monotone allocation rules without differentiability assumptions (under standard Lean axioms).

## Main declarations

- `MechanismDesign.singleParamUtility`, `MechanismDesign.IsSingleParamDSICOn`,
  `MechanismDesign.IsSingleParamDSIC`, `MechanismDesign.IsSingleParamExPostIROn`,
  `MechanismDesign.IsSingleParamExPostIR`, `MechanismDesign.singleItemAlloc`,
  `MechanismDesign.SingleParamMechanism`, `MechanismDesign.IsSingleItemFeasible`,
  `MechanismDesign.singleItemSystem`, `MechanismDesign.IsDownwardClosedFeasible`.
- `MechanismDesign.interimAlloc`, `MechanismDesign.interimPay`,
  `MechanismDesign.expectedRevenue`, `MechanismDesign.expectedRevenue_eq_sum_interimPay`,
  `MechanismDesign.IsBayesianICOn`, `MechanismDesign.IsBayesianIROn`,
  `MechanismDesign.monotoneOn_of_icOn`, `MechanismDesign.myerson_payment_identity`,
  `MechanismDesign.expected_payment_eq_integral_sub_survivalFun`,
  `MechanismDesign.expectedRevenue_eq_sum_integral_sub_survivalFun`,
  `MechanismDesign.postedPriceMech`, `MechanismDesign.expectedRevenue_postedPriceMech`.
-/

public section

open Filter Function MeasureTheory Set
open scoped BigOperators

namespace MechanismDesign

/-! ### Single-parameter utility, DSIC, ex-post IR, and single-item bridge -/

section SingleParam
variable {ι : Type*}

private lemma update_mem_pi [DecidableEq ι] {D : ι → Set ℝ} {b : ι → ℝ} (hb : ∀ j, b j ∈ D j)
    {i : ι} {r : ℝ} (hr : r ∈ D i) : ∀ j, Function.update b i r j ∈ D j := fun j ↦ by
  rcases eq_or_ne j i with rfl | hne <;> simp [Function.update_of_ne, *]

/-- Quasilinear single-parameter utility $v_i x_i(b) - p_i(b)$ of agent $i$. -/
def singleParamUtility (x p : (ι → ℝ) → ι → ℝ) (v_i : ℝ) (b : ι → ℝ) (i : ι) : ℝ :=
  v_i * x b i - p b i

theorem singleParamUtility_def (x p : (ι → ℝ) → ι → ℝ) (v_i : ℝ) (b : ι → ℝ) (i : ι) :
    singleParamUtility x p v_i b i = v_i * x b i - p b i := by rfl

@[simp, grind =]
theorem singleParamUtility_apply (x p : (ι → ℝ) → ι → ℝ) (v_i : ℝ) (b : ι → ℝ) (i : ι) :
    singleParamUtility x p v_i b i = v_i * x b i - p b i := by rfl

/-- Dominant-strategy incentive compatibility (DSIC) on $\prod_i D_i$. -/
def IsSingleParamDSICOn (x p : (ι → ℝ) → ι → ℝ) (D : ι → Set ℝ) : Prop := by
  classical exact ∀ i v_i, v_i ∈ D i → ∀ b, (∀ j, b j ∈ D j) → ∀ b'_i ∈ D i,
    singleParamUtility x p v_i (Function.update b i b'_i) i ≤
      singleParamUtility x p v_i (Function.update b i v_i) i

theorem isSingleParamDSICOn_def [DecidableEq ι] (x p : (ι → ℝ) → ι → ℝ) (D : ι → Set ℝ) :
    IsSingleParamDSICOn x p D = (∀ i v_i, v_i ∈ D i → ∀ b, (∀ j, b j ∈ D j) → ∀ b'_i ∈ D i,
      singleParamUtility x p v_i (Function.update b i b'_i) i ≤
        singleParamUtility x p v_i (Function.update b i v_i) i) := by
  unfold IsSingleParamDSICOn; congr!

@[grind =]
theorem isSingleParamDSICOn_iff [DecidableEq ι] {x p : (ι → ℝ) → ι → ℝ} {D : ι → Set ℝ} :
    IsSingleParamDSICOn x p D ↔ ∀ i v_i, v_i ∈ D i → ∀ b, (∀ j, b j ∈ D j) → ∀ b'_i ∈ D i,
      singleParamUtility x p v_i (Function.update b i b'_i) i ≤
        singleParamUtility x p v_i (Function.update b i v_i) i :=
  Eq.to_iff (isSingleParamDSICOn_def x p D)

/-- Truthful-profile reformulation of `IsSingleParamDSICOn`. -/
theorem isSingleParamDSICOn_iff_forall_profile [DecidableEq ι] {x p : (ι → ℝ) → ι → ℝ}
    {D : ι → Set ℝ} : IsSingleParamDSICOn x p D ↔ ∀ v, (∀ j, v j ∈ D j) → ∀ i, ∀ b'_i ∈ D i,
      singleParamUtility x p (v i) (Function.update v i b'_i) i ≤
        singleParamUtility x p (v i) v i := by
  rw [isSingleParamDSICOn_iff]
  refine ⟨fun h v hv i b' hb' ↦ ?_, fun h i v hv b hb b' hb' ↦ ?_⟩
  · simpa only [Function.update_eq_self] using h i (v i) (hv i) v hv b' hb'
  · simpa only [Function.update_self, Function.update_idem] using
      h (Function.update b i v) (update_mem_pi hb hv) i b' hb'

/-- Domain monotonicity of `IsSingleParamDSICOn`. -/
theorem IsSingleParamDSICOn.mono {x p : (ι → ℝ) → ι → ℝ} {D₁ D₂ : ι → Set ℝ}
    (h : IsSingleParamDSICOn x p D₂) (hsub : ∀ i, D₁ i ⊆ D₂ i) : IsSingleParamDSICOn x p D₁ := by
  classical
  rw [isSingleParamDSICOn_iff] at h ⊢
  exact fun i v hv b hb b' hb' ↦ h i v (hsub i hv) b (fun j ↦ hsub j (hb j)) b' (hsub i hb')

/-- Unrestricted single-parameter DSIC across $\mathbb{R}^\iota$. -/
def IsSingleParamDSIC (x p : (ι → ℝ) → ι → ℝ) : Prop := by
  classical exact ∀ i v_i b b'_i, singleParamUtility x p v_i (Function.update b i b'_i) i ≤
    singleParamUtility x p v_i (Function.update b i v_i) i

theorem isSingleParamDSIC_def [DecidableEq ι] (x p : (ι → ℝ) → ι → ℝ) :
    IsSingleParamDSIC x p = (∀ i v_i b b'_i,
      singleParamUtility x p v_i (Function.update b i b'_i) i ≤
        singleParamUtility x p v_i (Function.update b i v_i) i) := by
  unfold IsSingleParamDSIC; congr!

@[grind =]
theorem isSingleParamDSIC_iff [DecidableEq ι] {x p : (ι → ℝ) → ι → ℝ} :
    IsSingleParamDSIC x p ↔ ∀ i v_i b b'_i,
      singleParamUtility x p v_i (Function.update b i b'_i) i ≤
        singleParamUtility x p v_i (Function.update b i v_i) i :=
  Eq.to_iff (isSingleParamDSIC_def x p)

@[simp]
theorem isSingleParamDSICOn_univ_iff {x p : (ι → ℝ) → ι → ℝ} :
    IsSingleParamDSICOn x p (fun _ ↦ Set.univ) ↔ IsSingleParamDSIC x p := by
  classical simp only [isSingleParamDSICOn_iff, Set.mem_univ, forall_const, isSingleParamDSIC_iff]

/-- Truthful-profile reformulation of unrestricted `IsSingleParamDSIC`. -/
theorem isSingleParamDSIC_iff_forall_profile [DecidableEq ι] {x p : (ι → ℝ) → ι → ℝ} :
    IsSingleParamDSIC x p ↔ ∀ v i b'_i,
      singleParamUtility x p (v i) (Function.update v i b'_i) i ≤
        singleParamUtility x p (v i) v i := by
  rw [← isSingleParamDSICOn_univ_iff, isSingleParamDSICOn_iff_forall_profile]; simp

/-- Unrestricted `IsSingleParamDSIC` implies `IsSingleParamDSICOn` on every domain. -/
theorem IsSingleParamDSIC.isSingleParamDSICOn {x p : (ι → ℝ) → ι → ℝ}
    (h : IsSingleParamDSIC x p) (D : ι → Set ℝ) : IsSingleParamDSICOn x p D :=
  (isSingleParamDSICOn_univ_iff.mpr h).mono fun _ _ _ ↦ trivial

/-- Ex-post individual rationality on the product domain $\prod_i D_i$. -/
def IsSingleParamExPostIROn (x p : (ι → ℝ) → ι → ℝ) (D : ι → Set ℝ) : Prop := by
  classical exact ∀ i v_i, v_i ∈ D i → ∀ b, (∀ j, b j ∈ D j) →
    0 ≤ singleParamUtility x p v_i (Function.update b i v_i) i

theorem isSingleParamExPostIROn_def [DecidableEq ι] (x p : (ι → ℝ) → ι → ℝ) (D : ι → Set ℝ) :
    IsSingleParamExPostIROn x p D = (∀ i v_i, v_i ∈ D i → ∀ b, (∀ j, b j ∈ D j) →
      0 ≤ singleParamUtility x p v_i (Function.update b i v_i) i) := by
  unfold IsSingleParamExPostIROn; congr!

@[grind =]
theorem isSingleParamExPostIROn_iff [DecidableEq ι] {x p : (ι → ℝ) → ι → ℝ} {D : ι → Set ℝ} :
    IsSingleParamExPostIROn x p D ↔ ∀ i v_i, v_i ∈ D i → ∀ b, (∀ j, b j ∈ D j) →
      0 ≤ singleParamUtility x p v_i (Function.update b i v_i) i :=
  Eq.to_iff (isSingleParamExPostIROn_def x p D)

/-- Truthful-profile reformulation of `IsSingleParamExPostIROn`. -/
theorem isSingleParamExPostIROn_iff_forall_profile {x p : (ι → ℝ) → ι → ℝ} {D : ι → Set ℝ} :
    IsSingleParamExPostIROn x p D ↔
      ∀ v, (∀ j, v j ∈ D j) → ∀ i, 0 ≤ singleParamUtility x p (v i) v i := by
  classical
  rw [isSingleParamExPostIROn_iff]
  refine ⟨fun h v hv i ↦ ?_, fun h i v hv b hb ↦ ?_⟩
  · simpa only [Function.update_eq_self] using h i (v i) (hv i) v hv
  · simpa only [Function.update_self] using h (Function.update b i v) (update_mem_pi hb hv) i

/-- Domain monotonicity of `IsSingleParamExPostIROn`. -/
theorem IsSingleParamExPostIROn.mono {x p : (ι → ℝ) → ι → ℝ} {D₁ D₂ : ι → Set ℝ}
    (h : IsSingleParamExPostIROn x p D₂) (hsub : ∀ i, D₁ i ⊆ D₂ i) :
    IsSingleParamExPostIROn x p D₁ := by
  rw [isSingleParamExPostIROn_iff_forall_profile] at h ⊢
  exact fun v hv i ↦ h v (fun j ↦ hsub j (hv j)) i

/-- Unrestricted ex-post individual rationality across $\mathbb{R}^\iota$. -/
def IsSingleParamExPostIR (x p : (ι → ℝ) → ι → ℝ) : Prop := by
  classical exact ∀ i v_i b, 0 ≤ singleParamUtility x p v_i (Function.update b i v_i) i

theorem isSingleParamExPostIR_def [DecidableEq ι] (x p : (ι → ℝ) → ι → ℝ) :
    IsSingleParamExPostIR x p =
      (∀ i v_i b, 0 ≤ singleParamUtility x p v_i (Function.update b i v_i) i) := by
  unfold IsSingleParamExPostIR; congr!

@[grind =]
theorem isSingleParamExPostIR_iff [DecidableEq ι] {x p : (ι → ℝ) → ι → ℝ} :
    IsSingleParamExPostIR x p ↔
      ∀ i v_i b, 0 ≤ singleParamUtility x p v_i (Function.update b i v_i) i :=
  Eq.to_iff (isSingleParamExPostIR_def x p)

@[simp]
theorem isSingleParamExPostIROn_univ_iff {x p : (ι → ℝ) → ι → ℝ} :
    IsSingleParamExPostIROn x p (fun _ ↦ Set.univ) ↔ IsSingleParamExPostIR x p := by
  classical
  simp only [isSingleParamExPostIROn_iff, Set.mem_univ, forall_const, isSingleParamExPostIR_iff]

/-- Truthful-profile reformulation of unrestricted `IsSingleParamExPostIR`. -/
theorem isSingleParamExPostIR_iff_forall_profile {x p : (ι → ℝ) → ι → ℝ} :
    IsSingleParamExPostIR x p ↔ ∀ v i, 0 ≤ singleParamUtility x p (v i) v i := by
  rw [← isSingleParamExPostIROn_univ_iff, isSingleParamExPostIROn_iff_forall_profile]; simp

/-- Unrestricted `IsSingleParamExPostIR` implies `IsSingleParamExPostIROn` on every domain. -/
theorem IsSingleParamExPostIR.isSingleParamExPostIROn {x p : (ι → ℝ) → ι → ℝ}
    (h : IsSingleParamExPostIR x p) (D : ι → Set ℝ) : IsSingleParamExPostIROn x p D :=
  (isSingleParamExPostIROn_univ_iff.mpr h).mono fun _ _ _ ↦ trivial

/-- Indicator allocation rule induced by a deterministic single-item winner rule $w$. -/
noncomputable def singleItemAlloc (w : (ι → ℝ) → ι) (b : ι → ℝ) (i : ι) : ℝ := by
  classical exact if w b = i then 1 else 0

theorem singleItemAlloc_def [DecidableEq ι] (w : (ι → ℝ) → ι) (b : ι → ℝ) (i : ι) :
    singleItemAlloc w b i = if w b = i then 1 else 0 := by unfold singleItemAlloc; congr!

@[simp, grind =]
theorem singleItemAlloc_apply [DecidableEq ι] (w : (ι → ℝ) → ι) (b : ι → ℝ) (i : ι) :
    singleItemAlloc w b i = if w b = i then 1 else 0 := singleItemAlloc_def w b i

/-- Allocation value of `singleItemAlloc` when bidder `i` wins. -/
theorem singleItemAlloc_of_eq {w : (ι → ℝ) → ι} {b : ι → ℝ} {i : ι} (h : w b = i) :
    singleItemAlloc w b i = 1 := by classical simp [singleItemAlloc_apply, h]

/-- Allocation value of `singleItemAlloc` when bidder `i` loses. -/
theorem singleItemAlloc_of_ne {w : (ι → ℝ) → ι} {b : ι → ℝ} {i : ι} (h : w b ≠ i) :
    singleItemAlloc w b i = 0 := by classical simp [singleItemAlloc_apply, h]

/-- `singleItemAlloc` is everywhere nonnegative. -/
theorem singleItemAlloc_nonneg (w : (ι → ℝ) → ι) (b : ι → ℝ) (i : ι) :
    0 ≤ singleItemAlloc w b i := by classical rw [singleItemAlloc_apply]; split_ifs <;> norm_num

/-- `singleItemAlloc` is everywhere bounded above by `1`. -/
theorem singleItemAlloc_le_one (w : (ι → ℝ) → ι) (b : ι → ℝ) (i : ι) :
    singleItemAlloc w b i ≤ 1 := by classical rw [singleItemAlloc_apply]; split_ifs <;> norm_num

/-- Agreement of `singleParamUtility (singleItemAlloc w)` with `singleItemUtility w`. -/
theorem singleParamUtility_singleItemAlloc (w : (ι → ℝ) → ι) (p : (ι → ℝ) → ι → ℝ)
    (v_i : ℝ) (b : ι → ℝ) (i : ι) :
    singleParamUtility (singleItemAlloc w) p v_i b i = singleItemUtility w p v_i b i := by
  classical
  simp only [singleParamUtility_apply, singleItemAlloc_apply, singleItemUtility_apply]
  split_ifs <;> ring

/-- Equivalence between `IsSingleItemDSICOn` and `IsSingleParamDSICOn` via `singleItemAlloc`. -/
theorem isSingleItemDSICOn_iff_isSingleParamDSICOn {w : (ι → ℝ) → ι}
    {p : (ι → ℝ) → ι → ℝ} {D : Set ℝ} :
    IsSingleItemDSICOn w p D ↔ IsSingleParamDSICOn (singleItemAlloc w) p (fun _ ↦ D) := by
  classical
  rw [isSingleItemDSICOn_iff, isSingleParamDSICOn_iff]
  simp only [singleParamUtility_singleItemAlloc]

/-- Equivalence between `IsSingleItemDSIC` and `IsSingleParamDSIC` via `singleItemAlloc`. -/
theorem isSingleItemDSIC_iff_isSingleParamDSIC {w : (ι → ℝ) → ι} {p : (ι → ℝ) → ι → ℝ} :
    IsSingleItemDSIC w p ↔ IsSingleParamDSIC (singleItemAlloc w) p := by
  classical
  rw [isSingleItemDSIC_iff, isSingleParamDSIC_iff]; simp only [singleParamUtility_singleItemAlloc]

end SingleParam

/-! ### Single-parameter mechanisms and feasibility constraints -/

section Feasibility

/-- Direct-revelation single-parameter mechanism with $[0, 1]$-valued allocations and nonnegative
payments. -/
@[ext]
structure SingleParamMechanism (ι : Type*) where
  /-- Allocation rule $x(b)_i \in [0, 1]$. -/ alloc : (ι → ℝ) → ι → ℝ
  /-- Payment rule $p(b)_i \ge 0$. -/ pay : (ι → ℝ) → ι → ℝ
  /-- Allocations are nonnegative. -/ alloc_nonneg : ∀ v i, 0 ≤ alloc v i
  /-- Allocations are at most `1`. -/ alloc_le_one : ∀ v i, alloc v i ≤ 1
  /-- Payments are nonnegative. -/ pay_nonneg : ∀ v i, 0 ≤ pay v i

/-- Single-item unit-demand feasibility: total allocation across bidders is at most `1`. -/
def IsSingleItemFeasible {ι : Type*} [Fintype ι] (x : (ι → ℝ) → ι → ℝ) : Prop :=
  ∀ v, ∑ i, x v i ≤ 1

theorem isSingleItemFeasible_def {ι : Type*} [Fintype ι] (x : (ι → ℝ) → ι → ℝ) :
    IsSingleItemFeasible x = (∀ v, ∑ i, x v i ≤ 1) := by rfl

@[simp, grind =]
theorem isSingleItemFeasible_iff {ι : Type*} [Fintype ι] {x : (ι → ℝ) → ι → ℝ} :
    IsSingleItemFeasible x ↔ ∀ v, ∑ i, x v i ≤ 1 := by rfl

/-- Total allocation of `singleItemAlloc w` at any bid profile equals `1`. -/
theorem sum_singleItemAlloc {ι : Type*} [Fintype ι] (w : (ι → ℝ) → ι) (b : ι → ℝ) :
    ∑ i : ι, singleItemAlloc w b i = 1 := by
  classical simp only [singleItemAlloc_apply, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Every deterministic winner rule induces a single-item feasible allocation rule. -/
theorem isSingleItemFeasible_singleItemAlloc {ι : Type*} [Fintype ι] (w : (ι → ℝ) → ι) :
    IsSingleItemFeasible (singleItemAlloc w) := fun b ↦ (sum_singleItemAlloc w b).le

/-- The downward-closed family of at-most-one-bidder subsets for single-item allocation. -/
def singleItemSystem (ι : Type*) : LowerSet (Finset ι) where
  carrier := {S : Finset ι | S.card ≤ 1}
  lower' _ _ hST hT := (Finset.card_le_card hST).trans hT

@[simp, grind =]
theorem mem_singleItemSystem {ι : Type*} {S : Finset ι} :
    S ∈ singleItemSystem ι ↔ S.card ≤ 1 := by rfl

/-- Any nonempty downward-closed family `ℱ : LowerSet (Finset ι)` contains `∅`. -/
theorem empty_mem_of_nonempty_lowerSet {ι : Type*} {ℱ : LowerSet (Finset ι)}
    (h : (ℱ : Set (Finset ι)).Nonempty) : ∅ ∈ ℱ :=
  let ⟨T, hT⟩ := h; ℱ.lower (Finset.empty_subset T) hT

/-- `∅` belongs to `singleItemSystem ι`. -/
theorem empty_mem_singleItemSystem (ι : Type*) : ∅ ∈ singleItemSystem ι := by simp

/-- Feasibility of `x` with respect to a downward-closed family `ℱ : LowerSet (Finset ι)`. -/
def IsDownwardClosedFeasible {ι : Type*} (ℱ : LowerSet (Finset ι)) (x : (ι → ℝ) → ι → ℝ) :
    Prop := by
  classical exact ∀ v, (fun i ↦ x v i) ∈
    convexHull ℝ ((fun S i ↦ if i ∈ S then (1 : ℝ) else 0) '' (ℱ : Set (Finset ι)))

theorem isDownwardClosedFeasible_def {ι : Type*} [DecidableEq ι] (ℱ : LowerSet (Finset ι))
    (x : (ι → ℝ) → ι → ℝ) : IsDownwardClosedFeasible ℱ x = (∀ v, (fun i ↦ x v i) ∈
      convexHull ℝ ((fun S i ↦ if i ∈ S then (1 : ℝ) else 0) '' (ℱ : Set (Finset ι)))) := by
  unfold IsDownwardClosedFeasible; congr!

@[grind =]
theorem isDownwardClosedFeasible_iff {ι : Type*} [DecidableEq ι] {ℱ : LowerSet (Finset ι)}
    {x : (ι → ℝ) → ι → ℝ} : IsDownwardClosedFeasible ℱ x ↔ ∀ v, (fun i ↦ x v i) ∈
      convexHull ℝ ((fun S i ↦ if i ∈ S then (1 : ℝ) else 0) '' (ℱ : Set (Finset ι))) :=
  Eq.to_iff (isDownwardClosedFeasible_def ℱ x)

private lemma mem_convex_of_downwardClosed {ι : Type*} [DecidableEq ι] {ℱ : LowerSet (Finset ι)}
    {x : (ι → ℝ) → ι → ℝ} (hx : IsDownwardClosedFeasible ℱ x) (C : Set (ι → ℝ))
    (hC : Convex ℝ C) (hS : ∀ S ∈ ℱ, (fun i ↦ if i ∈ S then (1 : ℝ) else 0) ∈ C)
    (v : ι → ℝ) : (fun i ↦ x v i) ∈ C := by
  rw [isDownwardClosedFeasible_iff] at hx
  exact convexHull_min (by rintro _ ⟨S, hmem, rfl⟩; exact hS S hmem) hC (hx v)

/-- Every downward-closed feasible allocation rule is coordinatewise nonnegative. -/
theorem IsDownwardClosedFeasible.nonneg {ι : Type*} {ℱ : LowerSet (Finset ι)}
    {x : (ι → ℝ) → ι → ℝ} (hx : IsDownwardClosedFeasible ℱ x) (v : ι → ℝ) (i : ι) :
    0 ≤ x v i := by
  classical
  exact mem_convex_of_downwardClosed hx {y | ∀ j, 0 ≤ y j}
    (fun _ hy₁ _ hy₂ _ _ ha hb _ j ↦ add_nonneg (mul_nonneg ha (hy₁ j)) (mul_nonneg hb (hy₂ j)))
    (fun S _ j ↦ by dsimp only; split_ifs <;> norm_num) v i

/-- Every downward-closed feasible allocation rule is coordinatewise bounded above by `1`. -/
theorem IsDownwardClosedFeasible.le_one {ι : Type*} {ℱ : LowerSet (Finset ι)}
    {x : (ι → ℝ) → ι → ℝ} (hx : IsDownwardClosedFeasible ℱ x) (v : ι → ℝ) (i : ι) :
    x v i ≤ 1 := by
  classical
  refine mem_convex_of_downwardClosed hx {y | ∀ j, y j ≤ 1}
    (fun y₁ hy₁ y₂ hy₂ a b ha hb hab j ↦ ?_)
    (fun S _ j ↦ by dsimp only; split_ifs <;> norm_num) v i
  dsimp only [mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  calc a * y₁ j + b * y₂ j ≤ a * 1 + b * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left (hy₁ j) ha) (mul_le_mul_of_nonneg_left (hy₂ j) hb)
    _ = 1 := by linarith

/-- Equivalence between `singleItemSystem ι` feasibility and nonnegativity plus
`IsSingleItemFeasible`. -/
theorem isDownwardClosedFeasible_singleItemSystem_iff {ι : Type*} [Fintype ι]
    {x : (ι → ℝ) → ι → ℝ} : IsDownwardClosedFeasible (singleItemSystem ι) x ↔
      (∀ v i, 0 ≤ x v i) ∧ IsSingleItemFeasible x := by
  classical
  refine ⟨fun hx ↦ ⟨hx.nonneg, fun v ↦ ?_⟩, fun ⟨hnn, hsum⟩ ↦ ?_⟩
  · refine mem_convex_of_downwardClosed hx {y | ∑ i, y i ≤ 1}
      (fun y₁ hy₁ y₂ hy₂ a b ha hb hab ↦ ?_) (fun S hS ↦ ?_) v
    · simp only [mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_add_distrib, ← Finset.mul_sum]
      calc a * ∑ i, y₁ i + b * ∑ i, y₂ i ≤ a * 1 + b * 1 :=
            add_le_add (mul_le_mul_of_nonneg_left hy₁ ha) (mul_le_mul_of_nonneg_left hy₂ hb)
        _ = 1 := by linarith
    · simp only [mem_ofPred_eq, Finset.sum_boole]
      have hf : Finset.univ.filter (· ∈ S) = S := by ext; simp
      rw [hf]; exact_mod_cast (mem_singleItemSystem.mp hS)
  · rw [isDownwardClosedFeasible_iff]; intro v
    let z : Option ι → ι → ℝ := fun o j ↦ match o with
      | none => 0 | some i => if i = j then (1 : ℝ) else 0
    let w : Option ι → ℝ := fun o ↦ match o with | none => 1 - ∑ i, x v i | some i => x v i
    have hw0 : ∀ o ∈ (Finset.univ : Finset (Option ι)), 0 ≤ w o := fun o _ ↦ by
      cases o with | none => exact sub_nonneg.mpr (hsum v) | some i => exact hnn v i
    have hw1 : ∑ o : Option ι, w o = 1 := by rw [Fintype.sum_option]; simp [w]
    have hz : ∀ o ∈ (Finset.univ : Finset (Option ι)), z o ∈ (fun S j ↦
        if j ∈ S then (1 : ℝ) else 0) '' (singleItemSystem ι : Set (Finset ι)) := fun o _ ↦ by
      cases o with
      | none => exact ⟨∅, empty_mem_singleItemSystem ι, by ext j; simp [z]⟩
      | some i => exact ⟨{i}, by simp, by ext j; simp [z, eq_comm]⟩
    have hcm := Finset.centerMass_mem_convexHull (R := ℝ) Finset.univ hw0 (by linarith) hz
    have heq : Finset.univ.centerMass w z = fun i ↦ x v i := by
      ext j; rw [Finset.centerMass, hw1, inv_one, one_smul]
      simp [Finset.sum_apply, Fintype.sum_option, w, z, Finset.sum_ite_eq']
    rwa [heq] at hcm

/-- Every `singleItemAlloc w` is feasible for `singleItemSystem ι`. -/
theorem isDownwardClosedFeasible_singleItemAlloc {ι : Type*} (w : (ι → ℝ) → ι) :
    IsDownwardClosedFeasible (singleItemSystem ι) (singleItemAlloc w) := by
  classical
  rw [isDownwardClosedFeasible_iff]; intro b
  refine subset_convexHull ℝ _ ⟨{w b}, by simp, ?_⟩
  ext i; simp only [singleItemAlloc_apply, Finset.mem_singleton, eq_comm]

end Feasibility

/-! ### Bayesian interim rules, BIC, BIR, and expected revenue -/

section Bayesian
variable {ι : Type*} [Fintype ι]

/-- Interim expected allocation rule $Q_i(v_i) = \mathbb{E}_{b_{-i}}[x_i(v_i, b_{-i})]$. -/
noncomputable def interimAlloc (μ : ι → Measure ℝ) (x : (ι → ℝ) → ι → ℝ)
    (i : ι) (v_i : ℝ) : ℝ := by
  classical exact ∫ b, x (Function.update b i v_i) i ∂Measure.pi μ

theorem interimAlloc_def [DecidableEq ι] (μ : ι → Measure ℝ) (x : (ι → ℝ) → ι → ℝ)
    (i : ι) (v_i : ℝ) :
    interimAlloc μ x i v_i = ∫ b, x (Function.update b i v_i) i ∂Measure.pi μ := by
  unfold interimAlloc; congr!

@[simp, grind =]
theorem interimAlloc_apply [DecidableEq ι] (μ : ι → Measure ℝ) (x : (ι → ℝ) → ι → ℝ)
    (i : ι) (v_i : ℝ) :
    interimAlloc μ x i v_i = ∫ b, x (Function.update b i v_i) i ∂Measure.pi μ :=
  interimAlloc_def μ x i v_i

/-- Interim expected payment rule $T_i(v_i) = \mathbb{E}_{b_{-i}}[p_i(v_i, b_{-i})]$. -/
noncomputable def interimPay (μ : ι → Measure ℝ) (p : (ι → ℝ) → ι → ℝ)
    (i : ι) (v_i : ℝ) : ℝ := by
  classical exact ∫ b, p (Function.update b i v_i) i ∂Measure.pi μ

theorem interimPay_def [DecidableEq ι] (μ : ι → Measure ℝ) (p : (ι → ℝ) → ι → ℝ)
    (i : ι) (v_i : ℝ) :
    interimPay μ p i v_i = ∫ b, p (Function.update b i v_i) i ∂Measure.pi μ := by
  unfold interimPay; congr!

@[simp, grind =]
theorem interimPay_apply [DecidableEq ι] (μ : ι → Measure ℝ) (p : (ι → ℝ) → ι → ℝ)
    (i : ι) (v_i : ℝ) :
    interimPay μ p i v_i = ∫ b, p (Function.update b i v_i) i ∂Measure.pi μ :=
  interimPay_def μ p i v_i

/-- Expected revenue $\sum_{i \in \iota} \mathbb{E}_b[p_i(b)]$ under `Measure.pi μ`. -/
noncomputable def expectedRevenue (μ : ι → Measure ℝ) (p : (ι → ℝ) → ι → ℝ) : ℝ :=
  ∑ i : ι, ∫ b, p b i ∂Measure.pi μ

theorem expectedRevenue_def (μ : ι → Measure ℝ) (p : (ι → ℝ) → ι → ℝ) :
    expectedRevenue μ p = ∑ i : ι, ∫ b, p b i ∂Measure.pi μ := by rfl

@[simp, grind =]
theorem expectedRevenue_apply (μ : ι → Measure ℝ) (p : (ι → ℝ) → ι → ℝ) :
    expectedRevenue μ p = ∑ i : ι, ∫ b, p b i ∂Measure.pi μ := by rfl

/-- Nonnegativity of `interimAlloc` from pointwise nonnegativity of `x`. -/
theorem interimAlloc_nonneg (μ : ι → Measure ℝ) {x : (ι → ℝ) → ι → ℝ}
    (hx : ∀ b i, 0 ≤ x b i) (i : ι) (v_i : ℝ) : 0 ≤ interimAlloc μ x i v_i := by
  classical
  rw [interimAlloc_apply]; exact integral_nonneg fun b ↦ hx _ i

/-- Unit upper bound on `interimAlloc` under probability priors when `x ≤ 1`. -/
theorem interimAlloc_le_one (μ : ι → Measure ℝ) [∀ j, IsProbabilityMeasure (μ j)]
    {x : (ι → ℝ) → ι → ℝ} (hx : ∀ b i, x b i ≤ 1) (i : ι) (v_i : ℝ) :
    interimAlloc μ x i v_i ≤ 1 := by
  classical
  rw [interimAlloc_apply]
  by_cases hint : Integrable (fun b ↦ x (Function.update b i v_i) i) (Measure.pi μ)
  · calc ∫ b, x (Function.update b i v_i) i ∂Measure.pi μ
        ≤ ∫ _ : ι → ℝ, (1 : ℝ) ∂Measure.pi μ :=
          integral_mono hint (integrable_const 1) fun b ↦ hx _ i
      _ = 1 := by simp
  · rw [integral_undef hint]; exact zero_le_one

/-- Nonnegativity of `interimPay` from pointwise nonnegativity of `p`. -/
theorem interimPay_nonneg (μ : ι → Measure ℝ) {p : (ι → ℝ) → ι → ℝ}
    (hp : ∀ b i, 0 ≤ p b i) (i : ι) (v_i : ℝ) : 0 ≤ interimPay μ p i v_i := by
  classical
  rw [interimPay_apply]; exact integral_nonneg fun b ↦ hp _ i

/-- Expected revenue equals the sum of expected interim payments under integrable `p · i` and
probability priors. -/
theorem expectedRevenue_eq_sum_interimPay (μ : ι → Measure ℝ) [∀ j, IsProbabilityMeasure (μ j)]
    {p : (ι → ℝ) → ι → ℝ} (hp : ∀ i, Integrable (fun b ↦ p b i) (Measure.pi μ)) :
    expectedRevenue μ p = ∑ i : ι, ∫ v_i, interimPay μ p i v_i ∂μ i := by
  classical
  rw [expectedRevenue_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hint := (TauCeti.measurePreserving_update_prod_pi μ i).integrable_comp_of_integrable (hp i)
  calc ∫ b, p b i ∂Measure.pi μ
      = ∫ b, ∫ v_i, p (Function.update b i v_i) i ∂μ i ∂Measure.pi μ :=
          (TauCeti.integral_integral_update_pi μ i (hp i)).symm
    _ = ∫ v_i, ∫ b, p (Function.update b i v_i) i ∂Measure.pi μ ∂μ i :=
          MeasureTheory.integral_integral_swap hint
    _ = ∫ v_i, interimPay μ p i v_i ∂μ i :=
          integral_congr_ae (ae_of_all _ fun v_i ↦ (interimPay_apply μ p i v_i).symm)

/-- Bayesian incentive compatibility (BIC) on the product domain $\prod_i D_i$. -/
def IsBayesianICOn (μ : ι → Measure ℝ) (x p : (ι → ℝ) → ι → ℝ) (D : ι → Set ℝ) : Prop :=
  ∀ i v_i, v_i ∈ D i → ∀ b'_i ∈ D i, v_i * interimAlloc μ x i b'_i - interimPay μ p i b'_i ≤
    v_i * interimAlloc μ x i v_i - interimPay μ p i v_i

theorem isBayesianICOn_def (μ : ι → Measure ℝ) (x p : (ι → ℝ) → ι → ℝ) (D : ι → Set ℝ) :
    IsBayesianICOn μ x p D = (∀ i v_i, v_i ∈ D i → ∀ b'_i ∈ D i,
      v_i * interimAlloc μ x i b'_i - interimPay μ p i b'_i ≤
        v_i * interimAlloc μ x i v_i - interimPay μ p i v_i) := by rfl

@[simp, grind =]
theorem isBayesianICOn_iff {μ : ι → Measure ℝ} {x p : (ι → ℝ) → ι → ℝ} {D : ι → Set ℝ} :
    IsBayesianICOn μ x p D ↔ ∀ i v_i, v_i ∈ D i → ∀ b'_i ∈ D i,
      v_i * interimAlloc μ x i b'_i - interimPay μ p i b'_i ≤
        v_i * interimAlloc μ x i v_i - interimPay μ p i v_i := by rfl

/-- Domain monotonicity of `IsBayesianICOn`. -/
theorem IsBayesianICOn.mono {μ : ι → Measure ℝ} {x p : (ι → ℝ) → ι → ℝ} {D₁ D₂ : ι → Set ℝ}
    (h : IsBayesianICOn μ x p D₂) (hsub : ∀ i, D₁ i ⊆ D₂ i) : IsBayesianICOn μ x p D₁ :=
  fun i v hv b' hb' ↦ h i v (hsub i hv) b' (hsub i hb')

/-- Bayesian individual rationality (BIR) on the product domain $\prod_i D_i$. -/
def IsBayesianIROn (μ : ι → Measure ℝ) (x p : (ι → ℝ) → ι → ℝ) (D : ι → Set ℝ) : Prop :=
  ∀ i v_i, v_i ∈ D i → 0 ≤ v_i * interimAlloc μ x i v_i - interimPay μ p i v_i

theorem isBayesianIROn_def (μ : ι → Measure ℝ) (x p : (ι → ℝ) → ι → ℝ) (D : ι → Set ℝ) :
    IsBayesianIROn μ x p D = (∀ i v_i, v_i ∈ D i →
      0 ≤ v_i * interimAlloc μ x i v_i - interimPay μ p i v_i) := by rfl

@[simp, grind =]
theorem isBayesianIROn_iff {μ : ι → Measure ℝ} {x p : (ι → ℝ) → ι → ℝ} {D : ι → Set ℝ} :
    IsBayesianIROn μ x p D ↔ ∀ i v_i, v_i ∈ D i →
      0 ≤ v_i * interimAlloc μ x i v_i - interimPay μ p i v_i := by rfl

/-- Domain monotonicity of `IsBayesianIROn`. -/
theorem IsBayesianIROn.mono {μ : ι → Measure ℝ} {x p : (ι → ℝ) → ι → ℝ} {D₁ D₂ : ι → Set ℝ}
    (h : IsBayesianIROn μ x p D₂) (hsub : ∀ i, D₁ i ⊆ D₂ i) : IsBayesianIROn μ x p D₁ :=
  fun i v hv ↦ h i v (hsub i hv)

private lemma ae_mem_pi_of_ae_mem (μ : ι → Measure ℝ) [∀ j, IsProbabilityMeasure (μ j)]
    {D : ι → Set ℝ} (hsupp : ∀ j, ∀ᵐ y ∂μ j, y ∈ D j) :
    ∀ᵐ b ∂Measure.pi μ, ∀ j, b j ∈ D j :=
  Filter.eventually_all.2 fun j ↦ Measure.tendsto_eval_ae_ae.eventually (hsupp j)

/-- DSIC on `D` implies BIC on `D` under full-support priors and slice integrability. -/
theorem isBayesianICOn_of_isSingleParamDSICOn [DecidableEq ι] (μ : ι → Measure ℝ)
    [∀ j, IsProbabilityMeasure (μ j)] {x p : (ι → ℝ) → ι → ℝ} {D : ι → Set ℝ}
    (hdsic : IsSingleParamDSICOn x p D) (hsupp : ∀ j, ∀ᵐ y ∂μ j, y ∈ D j)
    (hx : ∀ i, ∀ r ∈ D i, Integrable (fun b ↦ x (Function.update b i r) i) (Measure.pi μ))
    (hp : ∀ i, ∀ r ∈ D i, Integrable (fun b ↦ p (Function.update b i r) i) (Measure.pi μ)) :
    IsBayesianICOn μ x p D := by
  rw [isSingleParamDSICOn_iff] at hdsic; rw [isBayesianICOn_iff]
  intro i v hv b' hb'
  have hae : ∀ᵐ b ∂Measure.pi μ, v * x (Function.update b i b') i - p (Function.update b i b') i ≤
      v * x (Function.update b i v) i - p (Function.update b i v) i := by
    filter_upwards [ae_mem_pi_of_ae_mem μ hsupp] with b hb
    simpa only [singleParamUtility_apply] using hdsic i v hv b hb b' hb'
  have hmono : ∫ b, (v * x (Function.update b i b') i - p (Function.update b i b') i)
      ∂Measure.pi μ ≤
      ∫ b, (v * x (Function.update b i v) i - p (Function.update b i v) i) ∂Measure.pi μ :=
    integral_mono_ae (((hx i b' hb').const_mul v).sub (hp i b' hb'))
      (((hx i v hv).const_mul v).sub (hp i v hv)) hae
  rw [integral_sub ((hx i b' hb').const_mul v) (hp i b' hb'),
    integral_sub ((hx i v hv).const_mul v) (hp i v hv),
    integral_const_mul, integral_const_mul] at hmono
  simpa only [interimAlloc_apply, interimPay_apply] using hmono

/-- Ex-post IR on `D` implies BIR on `D` under full-support priors and slice integrability. -/
theorem isBayesianIROn_of_isSingleParamExPostIROn [DecidableEq ι] (μ : ι → Measure ℝ)
    [∀ j, IsProbabilityMeasure (μ j)] {x p : (ι → ℝ) → ι → ℝ} {D : ι → Set ℝ}
    (hir : IsSingleParamExPostIROn x p D) (hsupp : ∀ j, ∀ᵐ y ∂μ j, y ∈ D j)
    (hx : ∀ i, ∀ r ∈ D i, Integrable (fun b ↦ x (Function.update b i r) i) (Measure.pi μ))
    (hp : ∀ i, ∀ r ∈ D i, Integrable (fun b ↦ p (Function.update b i r) i) (Measure.pi μ)) :
    IsBayesianIROn μ x p D := by
  rw [isSingleParamExPostIROn_iff] at hir; rw [isBayesianIROn_iff]
  intro i v hv
  have hae : ∀ᵐ b ∂Measure.pi μ,
      0 ≤ v * x (Function.update b i v) i - p (Function.update b i v) i := by
    filter_upwards [ae_mem_pi_of_ae_mem μ hsupp] with b hb
    simpa only [singleParamUtility_apply] using hir i v hv b hb
  have hnn : 0 ≤ ∫ b, (v * x (Function.update b i v) i - p (Function.update b i v) i)
      ∂Measure.pi μ := integral_nonneg_of_ae hae
  rw [integral_sub ((hx i v hv).const_mul v) (hp i v hv), integral_const_mul] at hnn
  simpa only [interimAlloc_apply, interimPay_apply] using hnn

end Bayesian

/-! ### Myerson's characterization and payment/revenue equivalence -/

section Myerson

/-- **Monotonicity of IC allocation rules**: any IC pair `(q, t)` on `D` has `MonotoneOn q D`. -/
theorem monotoneOn_of_icOn {D : Set ℝ} {q t : ℝ → ℝ}
    (hic : ∀ v ∈ D, ∀ v' ∈ D, v * q v' - t v' ≤ v * q v - t v) : MonotoneOn q D := by
  intro u hu v hv huv; rcases huv.eq_or_lt with rfl | hlt; · exact le_rfl
  have h1 := hic u hu v hv; have h2 := hic v hv u hu
  linarith [nonneg_of_mul_nonneg_right (by nlinarith : 0 ≤ (v - u) * (q v - q u))
    (sub_pos.mpr hlt)]

/-- **Payment difference sandwich under IC**:
`u * (q v - q u) ≤ t v - t u ≤ v * (q v - q u)`. -/
theorem ic_pay_sandwich {D : Set ℝ} {q t : ℝ → ℝ}
    (hic : ∀ v ∈ D, ∀ v' ∈ D, v * q v' - t v' ≤ v * q v - t v)
    {u v : ℝ} (hu : u ∈ D) (hv : v ∈ D) :
    u * (q v - q u) ≤ t v - t u ∧ t v - t u ≤ v * (q v - q u) :=
  ⟨by linarith [hic u hu v hv], by linarith [hic v hv u hu]⟩

/-- **Indirect utility sandwich under IC** for all `u, v ∈ D`. -/
theorem ic_sandwich {D : Set ℝ} {q t : ℝ → ℝ}
    (hic : ∀ v ∈ D, ∀ v' ∈ D, v * q v' - t v' ≤ v * q v - t v)
    {u v : ℝ} (hu : u ∈ D) (hv : v ∈ D) :
    (v - u) * q u ≤ (v * q v - t v) - (u * q u - t u) ∧
      (v * q v - t v) - (u * q u - t u) ≤ (v - u) * q v :=
  ⟨by linarith [hic v hv u hu], by linarith [hic u hu v hv]⟩

/-- Any IC payment rule on a nonnegative domain `D` is monotone nondecreasing on `D`. -/
theorem monotoneOn_pay_of_icOn {D : Set ℝ} {q t : ℝ → ℝ}
    (hic : ∀ v ∈ D, ∀ v' ∈ D, v * q v' - t v' ≤ v * q v - t v)
    (hnonneg : ∀ v ∈ D, 0 ≤ v) : MonotoneOn t D := fun u hu v hv huv ↦ by
  linarith [(ic_pay_sandwich hic hu hv).1,
    mul_nonneg (hnonneg u hu) (sub_nonneg.mpr (monotoneOn_of_icOn hic hu hv huv))]

/-- **Myerson's Integral Payment Identity** on convex domains without differentiability. -/
theorem myerson_payment_identity {D : Set ℝ} (hconv : Convex ℝ D) {q t : ℝ → ℝ}
    (hic : ∀ v ∈ D, ∀ v' ∈ D, v * q v' - t v' ≤ v * q v - t v)
    {v₀ v : ℝ} (hv₀ : v₀ ∈ D) (hv : v ∈ D) (hle : v₀ ≤ v) :
    t v - t v₀ = v * q v - v₀ * q v₀ - ∫ s in v₀..v, q s := by
  rcases hle.eq_or_lt with rfl | hlt; · simp
  have hsub := hconv.ordConnected.out hv₀ hv
  have hmono_q := monotoneOn_of_icOn hic
  let U : ℝ → ℝ := fun x ↦ x * q x - t x
  have hbound (n : ℕ) :
      |(U v - U v₀) - ∫ s in v₀..v, q s| ≤ ((v - v₀) * (q v - q v₀)) / ((n + 1 : ℕ) : ℝ) := by
    let N : ℕ := n + 1
    have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    let δ : ℝ := (v - v₀) / (N : ℝ)
    let a : ℕ → ℝ := fun k ↦ v₀ + ((k : ℝ) / (N : ℝ)) * (v - v₀)
    have ha0 : a 0 = v₀ := by simp [a]
    have haN : a N = v := by simp [a, hN.ne']
    have ha_mem : ∀ k ≤ N, a k ∈ Set.Icc v₀ v := fun k hk ↦
      ⟨by nlinarith [div_nonneg (Nat.cast_nonneg k) hN.le],
       by nlinarith [(div_le_one hN).mpr (Nat.cast_le.mpr hk)]⟩
    have ha_step (k : ℕ) : a (k + 1) - a k = δ := by simp [a, δ]; ring
    have ha_le (k : ℕ) : a k ≤ a (k + 1) := by
      have : 0 ≤ δ := div_nonneg (sub_pos.mpr hlt).le hN.le; linarith [ha_step k]
    have hint_k : ∀ k ∈ Finset.range N, IntervalIntegrable q volume (a k) (a (k + 1)) := by
      intro k hk; have hk' := Finset.mem_range.mp hk
      refine MonotoneOn.intervalIntegrable (hmono_q.mono fun x hx ↦ hsub ?_)
      rw [Set.uIcc_of_le (ha_le k)] at hx
      exact ⟨(ha_mem k hk'.le).1.trans hx.1, hx.2.trans (ha_mem (k + 1) hk').2⟩
    have hU_bnd : ∀ k ∈ Finset.range N, δ * q (a k) ≤ U (a (k + 1)) - U (a k) ∧
        U (a (k + 1)) - U (a k) ≤ δ * q (a (k + 1)) := fun k hk ↦ by
      have hk' := Finset.mem_range.mp hk
      simpa only [U, ha_step k] using
        ic_sandwich hic (hsub (ha_mem k hk'.le)) (hsub (ha_mem (k + 1) hk'))
    have hI_bnd : ∀ k ∈ Finset.range N, δ * q (a k) ≤ ∫ s in a k..a (k + 1), q s ∧
        ∫ s in a k..a (k + 1), q s ≤ δ * q (a (k + 1)) := fun k hk ↦ by
      have hk' := Finset.mem_range.mp hk
      have hc (c : ℝ) : ∫ _ in a k..a (k + 1), c = δ * c := by
        rw [intervalIntegral.integral_const, smul_eq_mul, ha_step k]
      exact ⟨hc (q (a k)) ▸ intervalIntegral.integral_mono_on (ha_le k) intervalIntegrable_const
          (hint_k k hk) fun _ hs ↦ hmono_q (hsub (ha_mem k hk'.le))
            (hsub ⟨(ha_mem k hk'.le).1.trans hs.1, hs.2.trans (ha_mem (k + 1) hk').2⟩) hs.1,
        hc (q (a (k + 1))) ▸ intervalIntegral.integral_mono_on (ha_le k) (hint_k k hk)
          intervalIntegrable_const fun _ hs ↦ hmono_q
            (hsub ⟨(ha_mem k hk'.le).1.trans hs.1, hs.2.trans (ha_mem (k + 1) hk').2⟩)
            (hsub (ha_mem (k + 1) hk')) hs.2⟩
    have hU_tel : U v - U v₀ = ∑ k ∈ Finset.range N, (U (a (k + 1)) - U (a k)) := by
      rw [Finset.sum_range_sub (fun k ↦ U (a k)) N, ha0, haN]
    have hI_tel : ∫ s in v₀..v, q s = ∑ k ∈ Finset.range N, ∫ s in a k..a (k + 1), q s := by
      rw [intervalIntegral.sum_integral_adjacent_intervals (fun k hk ↦
        hint_k k (Finset.mem_range.mpr hk)), ha0, haN]
    have hU_lo := hU_tel ▸ Finset.sum_le_sum fun k hk ↦ (hU_bnd k hk).1
    have hU_hi := hU_tel ▸ Finset.sum_le_sum fun k hk ↦ (hU_bnd k hk).2
    have hI_lo := hI_tel ▸ Finset.sum_le_sum fun k hk ↦ (hI_bnd k hk).1
    have hI_hi := hI_tel ▸ Finset.sum_le_sum fun k hk ↦ (hI_bnd k hk).2
    have hgap : (∑ k ∈ Finset.range N, δ * q (a (k + 1))) -
        (∑ k ∈ Finset.range N, δ * q (a k)) = ((v - v₀) * (q v - q v₀)) / (N : ℝ) := by
      rw [← Finset.sum_sub_distrib]; simp_rw [← mul_sub]
      rw [← Finset.mul_sum, Finset.sum_range_sub (fun k ↦ q (a k)) N, ha0, haN]; ring
    rw [abs_le]; constructor <;> linarith
  have heq : U v - U v₀ = ∫ s in v₀..v, q s := by
    by_contra hne; have hpos := abs_pos.mpr (sub_ne_zero.mpr hne)
    let M : ℝ := (v - v₀) * (q v - q v₀)
    have hM0 : 0 ≤ M := mul_nonneg (sub_pos.mpr hlt).le (sub_nonneg.mpr (hmono_q hv₀ hv hle))
    rcases hM0.eq_or_lt with hMz | hMp
    · have hb0 := hbound 0; have h0 : (v - v₀) * (q v - q v₀) = 0 := hMz.symm
      rw [h0, zero_div] at hb0; linarith
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (div_pos hpos hMp); have hb := hbound n
      have hm : M / ((n + 1 : ℕ) : ℝ) = (1 / ((n : ℝ) + 1)) * M := by push_cast; ring
      rw [lt_div_iff₀ hMp] at hn; linarith
  dsimp only [U] at heq; linarith

/-- Symmetric form of Myerson's payment identity for arbitrary `v₀, v ∈ D`. -/
theorem myerson_payment_identity_of_mem {D : Set ℝ} (hconv : Convex ℝ D) {q t : ℝ → ℝ}
    (hic : ∀ v ∈ D, ∀ v' ∈ D, v * q v' - t v' ≤ v * q v - t v)
    {v₀ v : ℝ} (hv₀ : v₀ ∈ D) (hv : v ∈ D) :
    t v - t v₀ = v * q v - v₀ * q v₀ - ∫ s in v₀..v, q s := by
  rcases le_total v₀ v with hle | hle
  · exact myerson_payment_identity hconv hic hv₀ hv hle
  · have h := myerson_payment_identity hconv hic hv hv₀ hle
    rw [intervalIntegral.integral_symm v₀ v] at h; linarith

private lemma ae_Ici_of_Iio_null {μ : Measure ℝ} {a : ℝ} (ha : μ (Set.Iio a) = 0) :
    ∀ᵐ v ∂μ, v ∈ Set.Ici a := by rw [ae_iff]; convert ha using 2; ext x; simp

/-- **Expected payment representation via the survival function** on `[a, ∞)`. -/
theorem expected_payment_eq_integral_sub_survivalFun {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {a : ℝ} (ha : μ (Set.Iio a) = 0) (hint : Integrable id μ) {q t : ℝ → ℝ}
    (hq0 : ∀ v ∈ Set.Ici a, 0 ≤ q v) (hq1 : ∀ v ∈ Set.Ici a, q v ≤ 1)
    (hic : ∀ v ∈ Set.Ici a, ∀ v' ∈ Set.Ici a, v * q v' - t v' ≤ v * q v - t v) :
    ∫ v, t v ∂μ = t a - a * q a + ∫ v, v * q v ∂μ -
      ∫ s in Set.Ioi a, q s * ProbabilityTheory.survivalFun μ s := by
  let q' : ℝ → ℝ := fun v ↦ q (max v a)
  have hq'_mono : Monotone q' := fun u v huv ↦
    monotoneOn_of_icOn hic (le_max_right u a) (le_max_right v a) (max_le_max_right a huv)
  have hq'_meas := hq'_mono.measurable
  have hq'_0 : ∀ v, 0 ≤ q' v := fun v ↦ hq0 _ (le_max_right v a)
  have hq'_1 : ∀ v, q' v ≤ 1 := fun v ↦ hq1 _ (le_max_right v a)
  have hq'_eq : ∀ v ∈ Set.Ici a, q' v = q v := fun v hv ↦ by simp [q', max_eq_left hv]
  let ν : Measure ℝ := volume.restrict (Set.Ioi a)
  let F : ℝ × ℝ → ℝ := fun p ↦ if p.1 < p.2 then q' p.1 else 0
  have hF_meas : Measurable F := Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
    (hq'_meas.comp measurable_fst) measurable_const
  have hF_nn (p : ℝ × ℝ) : 0 ≤ F p := by
    dsimp only [F]; split_ifs <;> [exact hq'_0 _; exact le_rfl]
  have hF_le1 (p : ℝ × ℝ) : F p ≤ 1 := by
    dsimp only [F]; split_ifs <;> [exact hq'_1 _; exact zero_le_one]
  have hF_int_v (s : ℝ) : ∫ v, F (s, v) ∂μ = q' s * ProbabilityTheory.survivalFun μ s := by
    have hslice (v : ℝ) : F (s, v) = q' s * (Set.Ioi s).indicator 1 v := by
      dsimp only [F]; by_cases hsv : s < v <;> simp [hsv]
    simp_rw [hslice, integral_const_mul, MeasureTheory.integral_indicator_one measurableSet_Ioi,
      ProbabilityTheory.survivalFun_eq_measureReal_Ioi]
  have hF_prod : Integrable F (ν.prod μ) := by
    rw [MeasureTheory.integrable_prod_iff hF_meas.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun s ↦ (integrable_const (1 : ℝ)).mono'
      (hF_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (ae_of_all _ fun v ↦ by rw [Real.norm_of_nonneg (hF_nn _)]; exact hF_le1 _), ?_⟩
    have hnorm : (fun s ↦ ∫ v, ‖F (s, v)‖ ∂μ) =
        fun s ↦ q' s * ProbabilityTheory.survivalFun μ s := by
      ext s; simp_rw [fun v ↦ Real.norm_of_nonneg (hF_nn (s, v))]; exact hF_int_v s
    rw [hnorm]
    refine (ProbabilityTheory.integrableOn_survivalFun_Ioi hint a).mono'
      ((hq'_meas.mul (ProbabilityTheory.measurable_survivalFun μ)).aestronglyMeasurable)
      (ae_of_all _ fun s ↦ ?_)
    have hSn := ProbabilityTheory.survivalFun_nonneg μ s
    rw [Real.norm_of_nonneg (mul_nonneg (hq'_0 s) hSn)]; exact mul_le_of_le_one_left hSn (hq'_1 s)
  have hlhs_ae : (fun v ↦ ∫ s, F (s, v) ∂ν) =ᵐ[μ] (fun v ↦ ∫ s in a..v, q s) := by
    filter_upwards [ae_Ici_of_Iio_null ha] with v (hv : a ≤ v)
    have hsub : ∀ s, F (s, v) = (Set.Iio v).indicator q' s := fun s ↦ by
      dsimp only [F]; by_cases hsv : s < v <;> simp [Set.mem_Iio, hsv]
    simp_rw [hsub, ν, MeasureTheory.setIntegral_indicator measurableSet_Iio, Set.Ioi_inter_Iio,
      MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le hv]
    exact intervalIntegral.integral_congr fun s hs ↦ by
      rw [Set.uIcc_of_le hv] at hs; exact hq'_eq s hs.1
  have hfub : ∫ v, (∫ s in a..v, q s) ∂μ =
      ∫ s in Set.Ioi a, q s * ProbabilityTheory.survivalFun μ s := by
    refine (integral_congr_ae hlhs_ae).symm.trans
      (((MeasureTheory.integral_prod_symm F hF_prod).symm.trans
        (MeasureTheory.integral_prod F hF_prod)).trans ?_)
    simp_rw [hF_int_v]; exact setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ by
      rw [hq'_eq s (Set.mem_Ioi.mp hs).le]
  have hint_vq : Integrable (fun v ↦ v * q v) μ := by
    refine (hint.norm.mono' (measurable_id.mul hq'_meas).aestronglyMeasurable
      (ae_of_all _ fun v ↦ ?_)).congr (by
        filter_upwards [ae_Ici_of_Iio_null ha] with v hv; exact congrArg (v * ·) (hq'_eq v hv))
    rw [Pi.mul_apply, id_eq, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg v) (abs_le.mpr ⟨by linarith [hq'_0 v], hq'_1 v⟩)
  have hint_I : Integrable (fun v ↦ ∫ s in a..v, q s) μ :=
    hF_prod.integral_prod_right.congr hlhs_ae
  have ht_ae : (fun v ↦ (t a - a * q a) + v * q v - ∫ s in a..v, q s) =ᵐ[μ] t := by
    filter_upwards [ae_Ici_of_Iio_null ha] with v (hv : a ≤ v)
    linarith [myerson_payment_identity (convex_Ici a) hic Set.self_mem_Ici hv hv]
  have h1 : Integrable (fun v ↦ (t a - a * q a) + v * q v) μ := (integrable_const _).add hint_vq
  rw [← integral_congr_ae ht_ae, integral_sub h1 hint_I,
    integral_add (integrable_const _) hint_vq, integral_const, probReal_univ, one_smul, hfub]

/-- Special case of `expected_payment_eq_integral_sub_survivalFun` at `a = 0`. -/
theorem expected_payment_eq_integral_sub_survivalFun_zero {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (ha : μ (Set.Iio 0) = 0) (hint : Integrable id μ) {q t : ℝ → ℝ}
    (hq0 : ∀ v ∈ Set.Ici 0, 0 ≤ q v) (hq1 : ∀ v ∈ Set.Ici 0, q v ≤ 1)
    (hic : ∀ v ∈ Set.Ici 0, ∀ v' ∈ Set.Ici 0, v * q v' - t v' ≤ v * q v - t v) :
    ∫ v, t v ∂μ = t 0 + ∫ v, v * q v ∂μ -
      ∫ s in Set.Ioi 0, q s * ProbabilityTheory.survivalFun μ s := by
  simpa only [zero_mul, sub_zero] using
    expected_payment_eq_integral_sub_survivalFun ha hint hq0 hq1 hic

/-- **Multi-agent expected revenue decomposition via survival functions** on `∏ i, Ici (a i)`. -/
theorem expectedRevenue_eq_sum_integral_sub_survivalFun {ι : Type*} [Fintype ι]
    (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] (a : ι → ℝ)
    (ha : ∀ i, μ i (Set.Iio (a i)) = 0) (hint : ∀ i, Integrable id (μ i))
    {x p : (ι → ℝ) → ι → ℝ} (hx0 : ∀ b i, 0 ≤ x b i) (hx1 : ∀ b i, x b i ≤ 1)
    (hp_int : ∀ i, Integrable (fun b ↦ p b i) (Measure.pi μ))
    (hbic : IsBayesianICOn μ x p (fun i ↦ Set.Ici (a i))) :
    expectedRevenue μ p =
      ∑ i : ι, (interimPay μ p i (a i) - a i * interimAlloc μ x i (a i) +
        ∫ v, v * interimAlloc μ x i v ∂μ i -
        ∫ s in Set.Ioi (a i), interimAlloc μ x i s * ProbabilityTheory.survivalFun (μ i) s) := by
  rw [expectedRevenue_eq_sum_interimPay μ hp_int]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact expected_payment_eq_integral_sub_survivalFun (ha i) (hint i)
    (fun v _ ↦ interimAlloc_nonneg μ hx0 i v) (fun v _ ↦ interimAlloc_le_one μ hx1 i v)
    (fun v hv v' hv' ↦ hbic i v hv v' hv')

/-- Multi-agent expected revenue decomposition at `a = 0`. -/
theorem expectedRevenue_eq_sum_integral_sub_survivalFun_zero {ι : Type*} [Fintype ι]
    (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (ha : ∀ i, μ i (Set.Iio 0) = 0) (hint : ∀ i, Integrable id (μ i))
    {x p : (ι → ℝ) → ι → ℝ} (hx0 : ∀ b i, 0 ≤ x b i) (hx1 : ∀ b i, x b i ≤ 1)
    (hp_int : ∀ i, Integrable (fun b ↦ p b i) (Measure.pi μ))
    (hbic : IsBayesianICOn μ x p (fun _ ↦ Set.Ici 0)) :
    expectedRevenue μ p =
      ∑ i : ι, (interimPay μ p i 0 + ∫ v, v * interimAlloc μ x i v ∂μ i -
        ∫ s in Set.Ioi 0, interimAlloc μ x i s * ProbabilityTheory.survivalFun (μ i) s) := by
  simpa only [Pi.zero_apply, zero_mul, sub_zero] using
    expectedRevenue_eq_sum_integral_sub_survivalFun μ 0 ha hint hx0 hx1 hp_int hbic

end Myerson

/-! ### Non-vacuity witness: sequential posted-price mechanism -/

section PostedPrice
variable {ι : Type*} [LinearOrder ι]

/-- Allocation rule of sequential posted pricing at reserve `p`. -/
noncomputable def postedPriceAlloc (p : ℝ) (b : ι → ℝ) (i : ι) : ℝ :=
  Set.indicator {b' : ι → ℝ | p < b' i ∧ ∀ j < i, b' j ≤ p} (fun _ ↦ (1 : ℝ)) b

theorem postedPriceAlloc_def (p : ℝ) (b : ι → ℝ) (i : ι) :
    postedPriceAlloc p b i =
      Set.indicator {b' : ι → ℝ | p < b' i ∧ ∀ j < i, b' j ≤ p} (fun _ ↦ (1 : ℝ)) b := by rfl

@[simp, grind =]
theorem postedPriceAlloc_apply (p : ℝ) (b : ι → ℝ) (i : ι) :
    postedPriceAlloc p b i =
      Set.indicator {b' : ι → ℝ | p < b' i ∧ ∀ j < i, b' j ≤ p} (fun _ ↦ (1 : ℝ)) b := by rfl

/-- Payment rule of the sequential posted-price mechanism at price `p`. -/
noncomputable def postedPricePay (p : ℝ) (b : ι → ℝ) (i : ι) : ℝ :=
  p * postedPriceAlloc p b i

theorem postedPricePay_def (p : ℝ) (b : ι → ℝ) (i : ι) :
    postedPricePay p b i = p * postedPriceAlloc p b i := by rfl

@[simp, grind =]
theorem postedPricePay_apply (p : ℝ) (b : ι → ℝ) (i : ι) :
    postedPricePay p b i = p * postedPriceAlloc p b i := by rfl

private lemma postedPriceAlloc_of_win {p : ℝ} {b : ι → ℝ} {i : ι}
    (h : p < b i ∧ ∀ j < i, b j ≤ p) : postedPriceAlloc p b i = 1 := Set.indicator_of_mem h _

private lemma postedPriceAlloc_of_lose {p : ℝ} {b : ι → ℝ} {i : ι}
    (h : ¬ (p < b i ∧ ∀ j < i, b j ≤ p)) : postedPriceAlloc p b i = 0 :=
  Set.indicator_of_notMem h _

/-- Bundled sequential posted-price `SingleParamMechanism` at nonnegative price `p ≥ 0`. -/
noncomputable def postedPriceMech (p : ℝ) (hp : 0 ≤ p) : SingleParamMechanism ι where
  alloc := postedPriceAlloc p
  pay := postedPricePay p
  alloc_nonneg _ _ := Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
  alloc_le_one b i := by
    rw [postedPriceAlloc_apply]
    exact Set.indicator_le' (fun _ _ ↦ le_rfl) (fun _ _ ↦ zero_le_one) b
  pay_nonneg _ _ := mul_nonneg hp (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)

@[simp]
theorem postedPriceMech_alloc (p : ℝ) (hp : 0 ≤ p) :
    (postedPriceMech (ι := ι) p hp).alloc = postedPriceAlloc p := by unfold postedPriceMech; rfl

@[simp]
theorem postedPriceMech_pay (p : ℝ) (hp : 0 ≤ p) :
    (postedPriceMech (ι := ι) p hp).pay = postedPricePay p := by unfold postedPriceMech; rfl

private lemma sum_postedPriceAlloc [Fintype ι] (p : ℝ) (b : ι → ℝ) :
    ∑ i : ι, postedPriceAlloc p b i = if ∃ i, p < b i then 1 else 0 := by
  classical
  by_cases hex : ∃ i, p < b i
  · simp only [hex, ↓reduceIte]; let S := Finset.univ.filter (fun j ↦ p < b j)
    have hS : S.Nonempty := let ⟨i, hi⟩ := hex; ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    let w := S.min' hS
    have hw_win : p < b w ∧ ∀ j < w, b j ≤ p := by
      refine ⟨(Finset.mem_filter.mp (Finset.min'_mem S hS)).2, fun j hj ↦ ?_⟩
      by_contra hgt; push Not at hgt
      exact not_lt_of_ge (Finset.min'_le S j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hgt⟩)) hj
    rw [← Finset.add_sum_erase Finset.univ (fun i ↦ postedPriceAlloc p b i) (Finset.mem_univ w)]
    have hother : ∑ i ∈ Finset.univ.erase w, postedPriceAlloc p b i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ postedPriceAlloc_of_lose fun ⟨hpi, hprev⟩ ↦ by
        rcases lt_trichotomy i w with hlt | rfl | hgt
        · exact not_lt_of_ge (hw_win.2 i hlt) hpi
        · exact (Finset.mem_erase.mp hi).1 rfl
        · exact not_lt_of_ge (hprev w hgt) hw_win.1
    rw [postedPriceAlloc_of_win hw_win, hother, add_zero]
  · simp only [hex, ↓reduceIte]
    exact Finset.sum_eq_zero fun i _ ↦ postedPriceAlloc_of_lose fun ⟨hpi, _⟩ ↦ hex ⟨i, hpi⟩

/-- `postedPriceMech p hp` satisfies `IsSingleItemFeasible`. -/
theorem isSingleItemFeasible_postedPriceMech [Fintype ι] (p : ℝ) (hp : 0 ≤ p) :
    IsSingleItemFeasible (postedPriceMech (ι := ι) p hp).alloc := fun b ↦ by
  rw [postedPriceMech_alloc, sum_postedPriceAlloc]; split_ifs <;> norm_num

/-- `postedPriceMech p hp` is unrestrictedly DSIC across $\mathbb{R}^\iota$. -/
theorem isSingleParamDSIC_postedPriceMech (p : ℝ) (hp : 0 ≤ p) :
    IsSingleParamDSIC (postedPriceMech (ι := ι) p hp).alloc
      (postedPriceMech (ι := ι) p hp).pay := by
  classical
  rw [isSingleParamDSIC_iff]; intro i v_i b b'_i
  simp only [postedPriceMech_alloc, postedPriceMech_pay, singleParamUtility_apply,
    postedPricePay_apply]
  by_cases hprev : ∀ j < i, b j ≤ p
  · have hutil : ∀ r : ℝ, v_i * postedPriceAlloc p (Function.update b i r) i -
        p * postedPriceAlloc p (Function.update b i r) i =
        if p < r then v_i - p else 0 := fun r ↦ by
      by_cases hr : p < r
      · simp only [hr, ↓reduceIte]; rw [postedPriceAlloc_of_win ⟨by simpa using hr, fun j hj ↦ by
          rw [Function.update_of_ne (ne_of_lt hj)]; exact hprev j hj⟩]; ring
      · simp only [hr, ↓reduceIte]
        rw [postedPriceAlloc_of_lose fun ⟨h, _⟩ ↦ hr (by simpa using h)]; ring
    rw [hutil b'_i, hutil v_i]; split_ifs <;> linarith
  · have hno : ∀ r : ℝ, postedPriceAlloc p (Function.update b i r) i = 0 := fun r ↦
      postedPriceAlloc_of_lose fun ⟨_, h⟩ ↦ hprev fun j hj ↦ by
        simpa only [Function.update_of_ne (ne_of_lt hj)] using h j hj
    rw [hno b'_i, hno v_i]

/-- `postedPriceMech p hp` is unrestrictedly ex-post IR across $\mathbb{R}^\iota$. -/
theorem isSingleParamExPostIR_postedPriceMech (p : ℝ) (hp : 0 ≤ p) :
    IsSingleParamExPostIR (postedPriceMech (ι := ι) p hp).alloc
      (postedPriceMech (ι := ι) p hp).pay := by
  classical
  rw [isSingleParamExPostIR_iff]; intro i v_i b
  simp only [postedPriceMech_alloc, postedPriceMech_pay, singleParamUtility_apply,
    postedPricePay_apply]
  by_cases hwin : p < v_i ∧ ∀ j < i, Function.update b i v_i j ≤ p
  · rw [postedPriceAlloc_of_win (by simpa only [Function.update_self] using hwin)]; linarith
  · rw [postedPriceAlloc_of_lose (by simpa only [Function.update_self] using hwin)]; norm_num

/-- **Expected revenue of sequential posted pricing**:
`expectedRevenue μ (postedPriceMech p hp).pay = p * (1 - ∏ i, cdf (μ i) p)`. -/
theorem expectedRevenue_postedPriceMech [Fintype ι] (μ : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (p : ℝ) (hp : 0 ≤ p) :
    expectedRevenue μ (postedPriceMech (ι := ι) p hp).pay =
      p * (1 - ∏ i : ι, ProbabilityTheory.cdf (μ i) p) := by
  rw [expectedRevenue_apply]
  have hmeas_alloc : ∀ i : ι, Measurable (fun b : ι → ℝ ↦ postedPriceAlloc p b i) := fun i ↦ by
    have heq : {b' : ι → ℝ | ∀ j < i, b' j ≤ p} =
        ⋂ j ∈ Finset.univ.filter (· < i), {b' : ι → ℝ | b' j ≤ p} := by ext b'; simp
    exact measurable_const.indicator <| (measurableSet_lt measurable_const
      (measurable_pi_apply i)).inter (heq ▸ Finset.measurableSet_biInter _ fun j _ ↦
        measurableSet_le (measurable_pi_apply j) measurable_const)
  have hint_pay : ∀ i : ι, Integrable (fun b ↦ postedPricePay p b i) (Measure.pi μ) := fun i ↦ by
    refine (integrable_const p).norm.mono'
      (measurable_const.mul (hmeas_alloc i)).aestronglyMeasurable (ae_of_all _ fun b ↦ ?_)
    rw [postedPricePay_apply, postedPriceAlloc_apply, Real.norm_of_nonneg
      (mul_nonneg hp (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)), Real.norm_of_nonneg hp]
    exact mul_le_of_le_one_right hp
      (Set.indicator_le' (fun _ _ ↦ le_rfl) (fun _ _ ↦ zero_le_one) b)
  simp only [postedPriceMech_pay]
  rw [← MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦ hint_pay i]
  have hsum : (fun b : ι → ℝ ↦ ∑ i : ι, postedPricePay p b i) =
      Set.indicator (Set.univ.pi fun _ ↦ Set.Iic p)ᶜ (fun _ ↦ p) := by
    ext b; simp only [postedPricePay_apply, ← Finset.mul_sum, sum_postedPriceAlloc]
    by_cases hex : ∃ i, p < b i
    · have hmem : b ∈ (Set.univ.pi fun _ ↦ Set.Iic p)ᶜ := by
        simp only [Set.mem_compl_iff, Set.mem_pi, Set.mem_univ, Set.mem_Iic, true_implies,
          not_forall, not_le]; exact hex
      rw [ite_eq_left_iff.mpr fun h ↦ (h hex).elim, mul_one, Set.indicator_of_mem hmem]
    · have hnot : b ∉ (Set.univ.pi fun _ ↦ Set.Iic p)ᶜ := by
        simp only [Set.mem_compl_iff, Set.mem_pi, Set.mem_univ, Set.mem_Iic, true_implies,
          not_forall, not_le]; exact hex
      rw [ite_eq_right_iff.mpr fun h ↦ (hex h).elim, mul_zero, Set.indicator_of_notMem hnot]
  have hbox : MeasurableSet (Set.univ.pi fun _ : ι ↦ Set.Iic p) :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Iic
  rw [hsum, integral_indicator hbox.compl, setIntegral_const, smul_eq_mul, mul_comm,
    probReal_compl_eq_one_sub hbox, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  congr 2
  exact Finset.prod_congr rfl fun i _ ↦ by rw [← measureReal_def, ProbabilityTheory.cdf_eq_real]

/-- Single-agent specialization (`ι = Unit`) of `expectedRevenue_postedPriceMech`. -/
theorem expectedRevenue_postedPriceMech_unit (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (p : ℝ) (hp : 0 ≤ p) :
    expectedRevenue (fun _ : Unit ↦ ν) (postedPriceMech (ι := Unit) p hp).pay =
      p * ProbabilityTheory.survivalFun ν p := by
  rw [expectedRevenue_postedPriceMech, Fintype.prod_unique, ProbabilityTheory.survivalFun_def]

end PostedPrice

end MechanismDesign
