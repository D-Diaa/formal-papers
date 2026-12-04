module

public import PaperLib.MeasureTheory.Integral.MeasurableCone
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Sub
import Mathlib.MeasureTheory.Measure.CompleteLattice
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Basic.ENNReal.BigOperators

/-!
# Measurable Cone of Finite Measures

This module constructs the measurable cone of finite measures `MeasureTheory.FiniteMeasureCone X`
on an arbitrary measurable space `X` over any measurability context
`MeasureTheory.MeasurabilityBase`, together with evaluation tests at measurable sets, pushforward
morphisms `MeasureTheory.finiteMeasurePushforward`, the pushforward functor
`MeasureTheory.finiteMeasureFunctor`, Dirac measures `MeasureTheory.finiteMeasureDirac`, and
non-vacuity witnesses. All results are universe-polymorphic and proved under standard Lean axioms.

## Main declarations

- `MeasureTheory.FiniteMeasureCone`: wrapper around `MeasureTheory.FiniteMeasure X` equipped with
  its canonical `Order.PositiveCone` structure (pointwise addition, `ℝ≥0`-scaling, total-mass norm
  `μ.toFiniteMeasure.mass`, and setwise order `μ ≤ ν`).
- `MeasureTheory.finiteMeasureDualEval`: evaluation at a measurable set `U` as an element of
  `Order.ConeDual (FiniteMeasureCone X)`.
- `MeasureTheory.finiteMeasureMeasurabilityStructure`, `MeasureTheory.finiteMeasureMeasurableCone`:
  measurability structure and bundled measurable cone of finite measures on `X`.
- `MeasureTheory.finiteMeasurePushforward`, `MeasureTheory.finiteMeasureFunctor`: pushforward along
  a measurable map as a `MeasureTheory.MeasurableConeHom` and the resulting covariant functor
  `Ctx.Obj ⥤ MeasurableCone Ctx`.
- `MeasureTheory.finiteMeasureDirac`, `MeasureTheory.finiteMeasureMeasurableCone_bool_ne_zero`,
  `MeasureTheory.finiteMeasureMeasurableCone_punit_ne_zero`: Dirac finite measures and canonical
  non-vacuity witnesses.
-/

public section

open CategoryTheory
open Order.PositiveCone
open scoped ENNReal NNReal

namespace MeasureTheory

universe u

/-! ### 1. Carrier and Positive Cone of Finite Measures -/

/-- Wrapper around `MeasureTheory.FiniteMeasure X` carrying the canonical positive cone and
measurability structures on finite measures over `X`. -/
structure FiniteMeasureCone (X : Type u) [MeasurableSpace X] : Type u where
  /-- Package a `FiniteMeasure X` as an element of `FiniteMeasureCone X`. -/
  of ::
  /-- Extract the underlying `MeasureTheory.FiniteMeasure X`. -/
  toFiniteMeasure : FiniteMeasure X

namespace FiniteMeasureCone

section Algebraic
variable {X : Type u} [MeasurableSpace X]

/-- Extensionality for `MeasureTheory.FiniteMeasureCone`. -/
@[ext]
theorem ext {μ ν : FiniteMeasureCone X} (h : μ.toFiniteMeasure = ν.toFiniteMeasure) :
    μ = ν := by
  cases μ
  cases ν
  congr

/-- Extracting `toFiniteMeasure` from `FiniteMeasureCone.of` yields the underlying measure. -/
@[simp]
theorem toFiniteMeasure_of (μ : FiniteMeasure X) :
    (FiniteMeasureCone.of μ).toFiniteMeasure = μ := by
  rfl

/-- Additive commutative monoid structure on `FiniteMeasureCone X` inherited from
`MeasureTheory.FiniteMeasure X`. -/
instance instAddCommMonoid : AddCommMonoid (FiniteMeasureCone X) where
  zero := of 0
  add μ ν := of (μ.toFiniteMeasure + ν.toFiniteMeasure)
  add_assoc μ ν ξ := ext (add_assoc μ.toFiniteMeasure ν.toFiniteMeasure ξ.toFiniteMeasure)
  zero_add μ := ext (zero_add μ.toFiniteMeasure)
  add_zero μ := ext (add_zero μ.toFiniteMeasure)
  nsmul n μ := of (n • μ.toFiniteMeasure)
  nsmul_zero μ := ext (zero_nsmul μ.toFiniteMeasure)
  nsmul_succ n μ := ext (succ_nsmul μ.toFiniteMeasure n)
  add_comm μ ν := ext (add_comm μ.toFiniteMeasure ν.toFiniteMeasure)

/-- `toFiniteMeasure` sends `0` to `0`. -/
@[simp]
theorem toFiniteMeasure_zero : (0 : FiniteMeasureCone X).toFiniteMeasure = 0 := by
  rfl

/-- `toFiniteMeasure` preserves addition. -/
@[simp]
theorem toFiniteMeasure_add (μ ν : FiniteMeasureCone X) :
    (μ + ν).toFiniteMeasure = μ.toFiniteMeasure + ν.toFiniteMeasure := by
  rfl

/-- `toFiniteMeasure` preserves `ℕ`-scalar multiplication. -/
@[simp]
theorem toFiniteMeasure_nsmul (n : ℕ) (μ : FiniteMeasureCone X) :
    (n • μ).toFiniteMeasure = n • μ.toFiniteMeasure := by
  rfl

/-- `ℝ≥0`-module structure on `FiniteMeasureCone X` inherited from
`MeasureTheory.FiniteMeasure X`. -/
noncomputable instance instModule : Module ℝ≥0 (FiniteMeasureCone X) where
  smul a μ := of (a • μ.toFiniteMeasure)
  one_smul μ := ext (one_smul ℝ≥0 μ.toFiniteMeasure)
  mul_smul a b μ := ext (mul_smul a b μ.toFiniteMeasure)
  smul_zero a := ext (smul_zero a)
  smul_add a μ ν := ext (smul_add a μ.toFiniteMeasure ν.toFiniteMeasure)
  add_smul a b μ := ext (add_smul a b μ.toFiniteMeasure)
  zero_smul μ := ext (zero_smul ℝ≥0 μ.toFiniteMeasure)

/-- `toFiniteMeasure` preserves `ℝ≥0`-scalar multiplication. -/
@[simp]
theorem toFiniteMeasure_smul (a : ℝ≥0) (μ : FiniteMeasureCone X) :
    (a • μ).toFiniteMeasure = a • μ.toFiniteMeasure := by
  rfl

/-- Canonical precone structure on `FiniteMeasureCone X`. -/
noncomputable instance instPrecone : Order.Precone (FiniteMeasureCone X) :=
  Order.Precone.ofAddCommMonoid
    (fun a b c h ↦ by
      refine ext (FiniteMeasure.eq_of_forall_apply_eq _ _ fun s _ ↦ ?_)
      have hs := congrArg (fun m : FiniteMeasureCone X ↦ m.toFiniteMeasure s) h
      simp only [toFiniteMeasure_add, FunLike.coe_add, Pi.add_apply] at hs
      exact add_left_cancel hs)
    (fun a b h ↦ by
      refine ext (FiniteMeasure.eq_of_forall_apply_eq _ _ fun s _ ↦ ?_)
      have hs := congrArg (fun m : FiniteMeasureCone X ↦ m.toFiniteMeasure s) h
      simp only [toFiniteMeasure_add, toFiniteMeasure_zero, FunLike.coe_add, FunLike.coe_zero,
        Pi.add_apply, Pi.zero_apply] at hs
      exact (add_eq_zero.mp hs).1)

/-- Order characterization on `FiniteMeasureCone X` in terms of underlying `Measure X`. -/
@[simp]
theorem le_iff {μ ν : FiniteMeasureCone X} :
    μ ≤ ν ↔ (μ.toFiniteMeasure : Measure X) ≤ (ν.toFiniteMeasure : Measure X) := by
  rw [Order.Precone.le_iff_exists_add]
  constructor
  · rintro ⟨ξ, rfl⟩
    rw [Measure.le_iff]
    intro U _
    change (μ.toFiniteMeasure : Measure X) U ≤
      ((μ.toFiniteMeasure + ξ.toFiniteMeasure : FiniteMeasure X) : Measure X) U
    rw [← FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
      ← FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure, FunLike.coe_add, Pi.add_apply,
      ENNReal.coe_add]
    exact le_self_add
  · intro hle
    have : IsFiniteMeasure (ν.toFiniteMeasure : Measure X) := ν.toFiniteMeasure.prop
    have : IsFiniteMeasure ((ν.toFiniteMeasure : Measure X) - (μ.toFiniteMeasure : Measure X)) :=
      Measure.isFiniteMeasure_sub
    let ξ : FiniteMeasureCone X :=
      of ⟨(ν.toFiniteMeasure : Measure X) - (μ.toFiniteMeasure : Measure X), inferInstance⟩
    refine ⟨ξ, ext (FiniteMeasure.toMeasure_injective ?_)⟩
    change (ν.toFiniteMeasure : Measure X) =
      (μ.toFiniteMeasure : Measure X) +
        ((ν.toFiniteMeasure : Measure X) - (μ.toFiniteMeasure : Measure X))
    rw [add_comm, Measure.sub_add_cancel_of_le hle]

/-- Order characterization on `FiniteMeasureCone X` by evaluation on measurable sets. -/
theorem le_iff_apply {μ ν : FiniteMeasureCone X} :
    μ ≤ ν ↔ ∀ s : Set X, MeasurableSet s → μ.toFiniteMeasure s ≤ ν.toFiniteMeasure s := by
  rw [le_iff, Measure.le_iff]
  refine forall₂_congr fun s _ ↦ ?_
  rw [← FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
    ← FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure, ENNReal.coe_le_coe]

end Algebraic

section Completeness
variable {X : Type u} [MeasurableSpace X]

private theorem iSupMeasure_mU (u : ℕ → FiniteMeasureCone X) (hu : Monotone u)
    ⦃f : ℕ → Set X⦄ (hf : ∀ i, MeasurableSet (f i))
    (hdisj : Pairwise (Function.onFun Disjoint f)) :
    (⨆ n, (u n).toFiniteMeasure.toMeasure (⋃ i, f i)) =
      ∑' i, ⨆ n, (u n).toFiniteMeasure.toMeasure (f i) := by
  calc
    ⨆ n, (u n).toFiniteMeasure.toMeasure (⋃ i, f i) =
        ⨆ n, ∑' i, (u n).toFiniteMeasure.toMeasure (f i) := by
      congr 1
      funext n
      exact measure_iUnion hdisj hf
    _ = ⨆ n, ⨆ s : Finset ℕ, ∑ i ∈ s, (u n).toFiniteMeasure.toMeasure (f i) := by
      congr 1
      funext n
      exact tsum_eq_iSup_sum
    _ = ⨆ s : Finset ℕ, ⨆ n, ∑ i ∈ s, (u n).toFiniteMeasure.toMeasure (f i) :=
      iSup_comm
    _ = ⨆ s : Finset ℕ, ∑ i ∈ s, ⨆ n, (u n).toFiniteMeasure.toMeasure (f i) := by
      congr 1
      funext s
      exact (ENNReal.finsetSum_iSup_of_monotone fun i _ _ hmn ↦
        (le_iff.mp (hu hmn)) (f i)).symm
    _ = ∑' i, ⨆ n, (u n).toFiniteMeasure.toMeasure (f i) :=
      tsum_eq_iSup_sum.symm

private noncomputable def iSupMeasure (u : ℕ → FiniteMeasureCone X) (hu : Monotone u)
    {c : ℝ≥0} (hc : ∀ n, (u n).toFiniteMeasure.mass ≤ c) : FiniteMeasureCone X :=
  let m : ∀ s : Set X, MeasurableSet s → ℝ≥0∞ :=
    fun s _ ↦ ⨆ n, (u n).toFiniteMeasure.toMeasure s
  have hm0 : m ∅ MeasurableSet.empty = 0 := by simp [m]
  let ν : Measure X := Measure.ofMeasurable m hm0 (iSupMeasure_mU u hu)
  have hν_univ : ν Set.univ ≤ c := by
    rw [Measure.ofMeasurable_apply _ MeasurableSet.univ]
    refine iSup_le fun n ↦ ?_
    rw [← FiniteMeasure.ennreal_mass]
    exact ENNReal.coe_le_coe.mpr (hc n)
  have hfin : IsFiniteMeasure ν := ⟨lt_of_le_of_lt hν_univ ENNReal.coe_lt_top⟩
  of ⟨ν, hfin⟩

private theorem iSupMeasure_apply (u : ℕ → FiniteMeasureCone X) (hu : Monotone u)
    {c : ℝ≥0} (hc : ∀ n, (u n).toFiniteMeasure.mass ≤ c) {U : Set X} (hU : MeasurableSet U) :
    ((iSupMeasure u hu hc).toFiniteMeasure : Measure X) U =
      ⨆ n, ((u n).toFiniteMeasure : Measure X) U :=
  Measure.ofMeasurable_apply
    (m := fun s _ ↦ ⨆ n, (u n).toFiniteMeasure.toMeasure s)
    (m0 := by simp)
    (mU := iSupMeasure_mU u hu) U hU

private theorem isLUB_iSupMeasure (u : ℕ → FiniteMeasureCone X) (hu : Monotone u)
    {c : ℝ≥0} (hc : ∀ n, (u n).toFiniteMeasure.mass ≤ c) :
    IsLUB (Set.range u) (iSupMeasure u hu hc) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨n, rfl⟩
    rw [le_iff, Measure.le_iff]
    intro U hU
    rw [iSupMeasure_apply u hu hc hU]
    exact le_iSup (fun k ↦ ((u k).toFiniteMeasure : Measure X) U) n
  · intro y hy
    rw [le_iff, Measure.le_iff]
    intro U hU
    rw [iSupMeasure_apply u hu hc hU]
    refine iSup_le fun n ↦ ?_
    exact (Measure.le_iff.mp (le_iff.mp (hy ⟨n, rfl⟩))) U hU

private theorem coneNorm_iSupMeasure_le (u : ℕ → FiniteMeasureCone X) (hu : Monotone u)
    {c : ℝ≥0} (hc : ∀ n, (u n).toFiniteMeasure.mass ≤ c) :
    (iSupMeasure u hu hc).toFiniteMeasure.mass ≤ c := by
  rw [← ENNReal.coe_le_coe, FiniteMeasure.ennreal_mass,
    iSupMeasure_apply u hu hc MeasurableSet.univ]
  refine iSup_le fun n ↦ ?_
  rw [← FiniteMeasure.ennreal_mass]
  exact ENNReal.coe_le_coe.mpr (hc n)

/-- Positive cone structure on `FiniteMeasureCone X` with cone norm
`μ ↦ μ.toFiniteMeasure.mass`. -/
noncomputable instance instPositiveCone : Order.PositiveCone (FiniteMeasureCone X) where
  toPrecone := instPrecone
  coneNorm μ := μ.toFiniteMeasure.mass
  coneNorm_smul a μ := by
    change (a • μ.toFiniteMeasure).mass = a * μ.toFiniteMeasure.mass
    rw [FiniteMeasure.mass, FiniteMeasure.mass, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  eq_zero_of_coneNorm_eq_zero μ h := ext ((FiniteMeasure.mass_zero_iff μ.toFiniteMeasure).mp h)
  coneNorm_add_le μ ν := by
    change (μ.toFiniteMeasure + ν.toFiniteMeasure).mass ≤
      μ.toFiniteMeasure.mass + ν.toFiniteMeasure.mass
    simp [FiniteMeasure.mass]
  coneNorm_le_add μ ν := by
    change μ.toFiniteMeasure.mass ≤ (μ.toFiniteMeasure + ν.toFiniteMeasure).mass
    simp [FiniteMeasure.mass]
  exists_isLUB_of_monotone_unitBall u hu h1 := by
    exact ⟨iSupMeasure u hu h1, isLUB_iSupMeasure u hu h1, coneNorm_iSupMeasure_le u hu h1⟩

/-- The cone norm on `FiniteMeasureCone X` equals `μ.toFiniteMeasure.mass`. -/
@[simp]
theorem coneNorm_eq (μ : FiniteMeasureCone X) :
    coneNorm μ = μ.toFiniteMeasure.mass := by
  rfl

/-- Least upper bounds of monotone chains in `FiniteMeasureCone X` are computed setwise on
measurable sets. -/
theorem isLUB_iff {u : ℕ → FiniteMeasureCone X} (hu : Monotone u) {s : FiniteMeasureCone X} :
    IsLUB (Set.range u) s ↔
      ∀ U : Set X, MeasurableSet U →
        (s.toFiniteMeasure : Measure X) U = ⨆ n, ((u n).toFiniteMeasure : Measure X) U := by
  constructor
  · intro hs U hU
    have hc : ∀ n, (u n).toFiniteMeasure.mass ≤ coneNorm s :=
      fun n ↦ Order.coneNorm_mono (hs.1 ⟨n, rfl⟩)
    have heq : s = iSupMeasure u hu hc := hs.unique (isLUB_iSupMeasure u hu hc)
    rw [heq]
    exact iSupMeasure_apply u hu hc hU
  · intro hU
    refine ⟨?_, ?_⟩
    · rintro _ ⟨n, rfl⟩
      rw [le_iff, Measure.le_iff]
      intro U hUm
      rw [hU U hUm]
      exact le_iSup (fun k ↦ ((u k).toFiniteMeasure : Measure X) U) n
    · intro y hy
      rw [le_iff, Measure.le_iff]
      intro U hUm
      rw [hU U hUm]
      refine iSup_le fun n ↦ ?_
      exact (Measure.le_iff.mp (le_iff.mp (hy ⟨n, rfl⟩))) U hUm

end Completeness

end FiniteMeasureCone

/-! ### 2. Measurability Structure and Cone of Finite Measures -/

/-- Evaluation of a finite measure at a measurable set `U` as a dual cone functional on
`FiniteMeasureCone X`. -/
def finiteMeasureDualEval (X : Type u) [MeasurableSpace X] (U : Set X) (hU : MeasurableSet U) :
    Order.ConeDual (FiniteMeasureCone X) where
  toFun μ := μ.toFiniteMeasure U
  map_add' μ ν := by simp
  map_smul' a μ := by simp [smul_eq_mul]
  omegaContinuous' := by
    rw [Order.isOmegaContinuous_cone_iff]
    refine ⟨fun μ ν hμν ↦ (FiniteMeasureCone.le_iff_apply.mp hμν) U hU, fun u hu _ s hs ↦ ?_⟩
    have hsup := (FiniteMeasureCone.isLUB_iff hu).mp hs U hU
    refine ⟨?_, ?_⟩
    · rintro _ ⟨n, rfl⟩
      exact (FiniteMeasureCone.le_iff_apply.mp (hs.1 ⟨n, rfl⟩)) U hU
    · intro w hw
      rw [← ENNReal.coe_le_coe, FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure, hsup]
      refine iSup_le fun n ↦ ?_
      rw [← FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure, ENNReal.coe_le_coe]
      exact hw ⟨n, rfl⟩

/-- Unfolding identity for `MeasureTheory.finiteMeasureDualEval`. -/
theorem finiteMeasureDualEval_def (X : Type u) [MeasurableSpace X] (U : Set X)
    (hU : MeasurableSet U) :
    (finiteMeasureDualEval X U hU : FiniteMeasureCone X → ℝ≥0) =
      fun μ ↦ μ.toFiniteMeasure U := by
  rfl

/-- Evaluation of `MeasureTheory.finiteMeasureDualEval`. -/
@[simp]
theorem finiteMeasureDualEval_apply {X : Type u} [MeasurableSpace X] (U : Set X)
    (hU : MeasurableSet U) (μ : FiniteMeasureCone X) :
    finiteMeasureDualEval X U hU μ = μ.toFiniteMeasure U := by
  rfl

/-- Dirac measure at `x : X` packaged as a `FiniteMeasureCone X`. -/
noncomputable def finiteMeasureDirac {X : Type u} [MeasurableSpace X] (x : X) :
    FiniteMeasureCone X :=
  FiniteMeasureCone.of ⟨Measure.dirac x, inferInstance⟩

/-- Unfolding identity for `MeasureTheory.finiteMeasureDirac`. -/
theorem finiteMeasureDirac_def {X : Type u} [MeasurableSpace X] (x : X) :
    finiteMeasureDirac x = FiniteMeasureCone.of ⟨Measure.dirac x, inferInstance⟩ := by
  rfl

/-- Evaluation of `MeasureTheory.finiteMeasureDirac` at a measurable set `U`. -/
@[simp]
theorem finiteMeasureDirac_apply {X : Type u} [MeasurableSpace X] (x : X) {U : Set X}
    (hU : MeasurableSet U) :
    (finiteMeasureDirac x).toFiniteMeasure U = by classical exact if x ∈ U then 1 else 0 := by
  classical
  rw [← ENNReal.coe_inj, FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
  change (Measure.dirac x : Measure X) U = ((if x ∈ U then (1 : ℝ≥0) else 0 : ℝ≥0) : ℝ≥0∞)
  rw [Measure.dirac_apply' x hU]
  by_cases hx : x ∈ U <;> simp [hx]

/-- The cone norm of a Dirac measure in `FiniteMeasureCone X` is `1`. -/
theorem coneNorm_finiteMeasureDirac {X : Type u} [MeasurableSpace X] (x : X) :
    coneNorm (finiteMeasureDirac x) = 1 := by
  change (finiteMeasureDirac x).toFiniteMeasure Set.univ = 1
  rw [finiteMeasureDirac_apply x MeasurableSet.univ]
  simp

/-- Every Dirac finite measure is nonzero in `FiniteMeasureCone X`. -/
theorem finiteMeasureDirac_ne_zero {X : Type u} [MeasurableSpace X] (x : X) :
    finiteMeasureDirac x ≠ 0 := by
  intro h
  have hc : coneNorm (finiteMeasureDirac x) = 0 := by
    rw [h, Order.coneNorm_zero]
  rw [coneNorm_finiteMeasureDirac] at hc
  exact one_ne_zero hc

/-- On any nonempty measurable space `X`, the total-mass functional
`finiteMeasureDualEval X Set.univ .univ` has dual cone norm `1`. -/
@[simp]
theorem coneDualNorm_finiteMeasureDualEval_univ (X : Type u) [MeasurableSpace X] [Nonempty X] :
    Order.coneDualNorm (finiteMeasureDualEval X Set.univ MeasurableSet.univ) = 1 := by
  apply le_antisymm
  · refine Order.coneDualNorm_le_of_forall_unitBall fun μ hμ ↦ ?_
    rw [Order.mem_unitBall_iff, FiniteMeasureCone.coneNorm_eq] at hμ
    exact hμ
  · obtain ⟨x₀⟩ := ‹Nonempty X›
    rw [Order.coneDualNorm_def]
    have hbdd :
        BddAbove
          (finiteMeasureDualEval X Set.univ MeasurableSet.univ ''
            Order.unitBall (FiniteMeasureCone X)) :=
      ⟨1, by
        rintro _ ⟨μ, hμ, rfl⟩
        rw [Order.mem_unitBall_iff, FiniteMeasureCone.coneNorm_eq] at hμ
        exact hμ⟩
    have hdir : finiteMeasureDirac x₀ ∈ Order.unitBall (FiniteMeasureCone X) := by
      rw [Order.mem_unitBall_iff, coneNorm_finiteMeasureDirac]
    refine le_csSup hbdd ⟨finiteMeasureDirac x₀, hdir, ?_⟩
    change (finiteMeasureDirac x₀).toFiniteMeasure Set.univ = 1
    rw [finiteMeasureDirac_apply x₀ MeasurableSet.univ]
    simp

/-- Canonical measurability structure on `FiniteMeasureCone X` generated by set-evaluation tests
at measurable subsets `U` of `X`. -/
noncomputable def finiteMeasureMeasurabilityStructure (Ctx : MeasurabilityBase.{u}) (X : Type u)
    [MeasurableSpace X] : MeasurabilityStructure Ctx (FiniteMeasureCone X) where
  tests _ :=
    { fun _ ↦ finiteMeasureDualEval X U hU | (U : Set X) (hU : MeasurableSet U) }
  le_one_of_mem_unitBall hm _ μ hμ := by
    rcases hm with ⟨U, hU, rfl⟩
    exact (μ.toFiniteMeasure.apply_le_mass U).trans (Order.mem_unitBall_iff.mp hμ)
  measurable_eval_of_mem_unitBall hm _ _ := by
    rcases hm with ⟨U, hU, rfl⟩
    exact measurable_const
  comp_mem hm := by
    intro _ _
    rcases hm with ⟨U, hU, rfl⟩
    exact ⟨U, hU, rfl⟩
  sep μ₁ μ₂ h := by
    refine FiniteMeasureCone.ext (FiniteMeasure.eq_of_forall_apply_eq _ _ fun U hU ↦ ?_)
    exact h (fun _ ↦ finiteMeasureDualEval X U hU) ⟨U, hU, rfl⟩
  norm_eq_sSup μ := by
    refine MeasurabilityStructure.norm_eq_sSup_of_forall_pos
      (fun m hm ν hν ↦ by
        rcases hm with ⟨U, hU, rfl⟩
        exact (ν.toFiniteMeasure.apply_le_mass U).trans (Order.mem_unitBall_iff.mp hν))
      (fun ν hν ε _ ↦ ?_) μ
    have hne_univ : (Set.univ : Set X).Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty] at h
      apply hν
      refine FiniteMeasureCone.ext (FiniteMeasure.eq_of_forall_apply_eq _ _ fun U _ ↦ ?_)
      have hU : U = ∅ := Set.eq_empty_of_subset_empty (h ▸ Set.subset_univ U)
      subst hU
      simp
    obtain ⟨x₀, _⟩ := hne_univ
    let : Nonempty X := ⟨x₀⟩
    let m : Ctx.Carrier Ctx.zero → Order.ConeDual (FiniteMeasureCone X) :=
      fun _ ↦ finiteMeasureDualEval X Set.univ MeasurableSet.univ
    have hm : m ∈
        { fun _ ↦ finiteMeasureDualEval X U hU | (U : Set X) (hU : MeasurableSet U) } :=
      ⟨Set.univ, MeasurableSet.univ, rfl⟩
    have hm0 : m default ≠ 0 := by
      intro h0
      have h1 : m default (finiteMeasureDirac x₀) = 0 := by
        rw [h0]
        rfl
      have h2 : m default (finiteMeasureDirac x₀) = 1 := by
        change (finiteMeasureDirac x₀).toFiniteMeasure Set.univ = 1
        rw [finiteMeasureDirac_apply x₀ MeasurableSet.univ]
        simp
      exact one_ne_zero (h2.symm.trans h1)
    refine ⟨m, hm, hm0, ?_⟩
    have hnorm1 : Order.coneDualNorm (m default) = 1 :=
      coneDualNorm_finiteMeasureDualEval_univ X
    have heval : m default ν = coneNorm ν := rfl
    rw [hnorm1, div_one, heval]
    exact le_self_add

/-- Characterization of the test families of
`MeasureTheory.finiteMeasureMeasurabilityStructure`. -/
@[simp]
theorem finiteMeasureMeasurabilityStructure_tests (Ctx : MeasurabilityBase.{u}) (X : Type u)
    [MeasurableSpace X] (Y : Ctx.Obj) :
    (finiteMeasureMeasurabilityStructure Ctx X).tests Y =
      { fun _ ↦ finiteMeasureDualEval X U hU | (U : Set X) (hU : MeasurableSet U) } := by
  rfl

/-- The measurable cone of finite measures on `X` over a measurability context `Ctx`. -/
@[expose]
noncomputable def finiteMeasureMeasurableCone (Ctx : MeasurabilityBase.{u}) (X : Type u)
    [MeasurableSpace X] : MeasurableCone Ctx :=
  MeasurableCone.of (FiniteMeasureCone X) (finiteMeasureMeasurabilityStructure Ctx X)

/-- Unfolding identity for `MeasureTheory.finiteMeasureMeasurableCone`. -/
theorem finiteMeasureMeasurableCone_def (Ctx : MeasurabilityBase.{u}) (X : Type u)
    [MeasurableSpace X] :
    finiteMeasureMeasurableCone Ctx X =
      MeasurableCone.of (FiniteMeasureCone X) (finiteMeasureMeasurabilityStructure Ctx X) := by
  rfl

/-- The underlying type of `MeasureTheory.finiteMeasureMeasurableCone Ctx X` is
`MeasureTheory.FiniteMeasureCone X`. -/
@[simp]
theorem finiteMeasureMeasurableCone_carrier (Ctx : MeasurabilityBase.{u}) (X : Type u)
    [MeasurableSpace X] :
    (finiteMeasureMeasurableCone Ctx X : Type u) = FiniteMeasureCone X := by
  rfl

/-! ### 3. Pushforward Morphisms and the Finite Measure Functor -/

/-- Pushforward of finite measures along a measurable map `φ : X → Y` as a morphism in
`MeasurableCone Ctx`. -/
noncomputable def finiteMeasurePushforward (Ctx : MeasurabilityBase.{u}) {X Y : Type u}
    [MeasurableSpace X] [MeasurableSpace Y] (φ : X → Y) (hφ : Measurable φ) :
    MeasurableConeHom (finiteMeasureMeasurableCone Ctx X) (finiteMeasureMeasurableCone Ctx Y) where
  toFun μ := FiniteMeasureCone.of (μ.toFiniteMeasure.map φ)
  map_add' μ ν :=
    FiniteMeasureCone.ext (FiniteMeasure.map_add hφ μ.toFiniteMeasure ν.toFiniteMeasure)
  map_smul' a μ :=
    FiniteMeasureCone.ext (FiniteMeasure.map_smul a hφ.aemeasurable)
  omegaContinuous' := by
    change Order.IsOmegaContinuous
      (fun μ : FiniteMeasureCone X ↦ FiniteMeasureCone.of (μ.toFiniteMeasure.map φ))
    rw [Order.isOmegaContinuous_cone_iff (P := FiniteMeasureCone X) (Q := FiniteMeasureCone Y)]
    refine ⟨fun μ ν hμν ↦ ?_, fun u hu _ s hs ↦ ?_⟩
    · rw [FiniteMeasureCone.le_iff_apply]
      intro V hV
      change (μ.toFiniteMeasure.map φ) V ≤ (ν.toFiniteMeasure.map φ) V
      rw [FiniteMeasure.map_apply _ hφ hV, FiniteMeasure.map_apply _ hφ hV]
      exact (FiniteMeasureCone.le_iff_apply.mp hμν) (φ ⁻¹' V) (hV.preimage hφ)
    · rw [FiniteMeasureCone.isLUB_iff fun _ _ hmn ↦ ?_]
      · intro V hV
        change ((s.toFiniteMeasure.map φ : Measure Y) V) =
          ⨆ n, (((u n).toFiniteMeasure.map φ : Measure Y) V)
        rw [FiniteMeasure.toMeasure_map, Measure.map_apply hφ hV]
        simp_rw [FiniteMeasure.toMeasure_map, Measure.map_apply hφ hV]
        exact (FiniteMeasureCone.isLUB_iff hu).mp hs (φ ⁻¹' V) (hV.preimage hφ)
      · rw [FiniteMeasureCone.le_iff_apply]
        intro V hV
        change ((u _).toFiniteMeasure.map φ) V ≤ ((u _).toFiniteMeasure.map φ) V
        rw [FiniteMeasure.map_apply _ hφ hV, FiniteMeasure.map_apply _ hφ hV]
        exact (FiniteMeasureCone.le_iff_apply.mp (hu hmn)) (φ ⁻¹' V) (hV.preimage hφ)
  coneNorm_le' μ := by
    change (μ.toFiniteMeasure.map φ).mass ≤ μ.toFiniteMeasure.mass
    exact FiniteMeasure.mass_map_le hφ.aemeasurable
  map_measurablePath' Z γ hγ := by
    refine isMeasurablePath_iff.mpr ⟨?_, ?_⟩
    · rcases Order.isConeBounded_iff.mp hγ.isConeBounded with ⟨c, hc⟩
      refine Order.isConeBounded_iff.mpr ⟨c, ?_⟩
      rintro _ ⟨r, rfl⟩
      exact (FiniteMeasure.mass_map_le hφ.aemeasurable).trans (hc _ ⟨r, rfl⟩)
    · intro W m hm
      change m ∈ (finiteMeasureMeasurabilityStructure Ctx Y).tests W at hm
      rw [finiteMeasureMeasurabilityStructure_tests] at hm
      rcases hm with ⟨V, hV, rfl⟩
      have hmX :
          (fun _ : Ctx.Carrier W ↦
            finiteMeasureDualEval X (φ ⁻¹' V) (hV.preimage hφ)) ∈
              (finiteMeasureMeasurableCone Ctx X).ms.tests W :=
        ⟨φ ⁻¹' V, hV.preimage hφ, rfl⟩
      have hmeas := hγ.measurable_pair hmX
      have heq :
          (fun p : Ctx.Carrier W × Ctx.Carrier Z ↦
            (finiteMeasureDualEval Y V hV)
              (((fun μ : FiniteMeasureCone X ↦
                FiniteMeasureCone.of (μ.toFiniteMeasure.map φ)) ∘ γ) p.2)) =
            fun p : Ctx.Carrier W × Ctx.Carrier Z ↦
              finiteMeasureDualEval X (φ ⁻¹' V) (hV.preimage hφ) (γ p.2) := by
        funext p
        change ((γ p.2).toFiniteMeasure.map φ) V =
          (γ p.2).toFiniteMeasure (φ ⁻¹' V)
        exact FiniteMeasure.map_apply _ hφ hV
      exact heq ▸ hmeas

/-- Unfolding identity for `MeasureTheory.finiteMeasurePushforward`. -/
theorem finiteMeasurePushforward_def (Ctx : MeasurabilityBase.{u}) {X Y : Type u}
    [MeasurableSpace X] [MeasurableSpace Y] (φ : X → Y) (hφ : Measurable φ)
    (μ : finiteMeasureMeasurableCone Ctx X) :
    finiteMeasurePushforward Ctx φ hφ μ = FiniteMeasureCone.of (μ.toFiniteMeasure.map φ) := by
  rfl

/-- Evaluation of `MeasureTheory.finiteMeasurePushforward`. -/
@[simp]
theorem finiteMeasurePushforward_apply (Ctx : MeasurabilityBase.{u}) {X Y : Type u}
    [MeasurableSpace X] [MeasurableSpace Y] (φ : X → Y) (hφ : Measurable φ)
    (μ : FiniteMeasureCone X) :
    finiteMeasurePushforward Ctx φ hφ μ = FiniteMeasureCone.of (μ.toFiniteMeasure.map φ) := by
  rfl

/-- Pushforward along the identity map is the identity morphism in `MeasurableCone Ctx`. -/
theorem finiteMeasurePushforward_id (Ctx : MeasurabilityBase.{u}) (X : Type u)
    [MeasurableSpace X] :
    finiteMeasurePushforward Ctx (id : X → X) measurable_id =
      MeasurableConeHom.id (finiteMeasureMeasurableCone Ctx X) := by
  ext μ
  refine FiniteMeasureCone.ext (FiniteMeasure.eq_of_forall_apply_eq _ _ fun U hU ↦ ?_)
  change (μ.toFiniteMeasure.map id) U = μ.toFiniteMeasure U
  rw [FiniteMeasure.map_apply _ measurable_id hU, Set.preimage_id]

/-- Pushforward preserves composition of measurable maps. -/
theorem finiteMeasurePushforward_comp (Ctx : MeasurabilityBase.{u}) {X Y Z : Type u}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {φ : X → Y} (hφ : Measurable φ) {ψ : Y → Z} (hψ : Measurable ψ) :
    finiteMeasurePushforward Ctx (ψ ∘ φ) (hψ.comp hφ) =
      (finiteMeasurePushforward Ctx ψ hψ).comp (finiteMeasurePushforward Ctx φ hφ) := by
  ext μ
  refine FiniteMeasureCone.ext (FiniteMeasure.eq_of_forall_apply_eq _ _ fun W hW ↦ ?_)
  change (μ.toFiniteMeasure.map (ψ ∘ φ)) W =
    ((μ.toFiniteMeasure.map φ).map ψ) W
  rw [FiniteMeasure.map_apply _ (hψ.comp hφ) hW, FiniteMeasure.map_apply _ hψ hW,
    FiniteMeasure.map_apply _ hφ (hW.preimage hψ), Set.preimage_comp]

/-- The covariant finite-measure pushforward functor `Ctx.Obj ⥤ MeasurableCone Ctx`. -/
@[expose]
noncomputable def finiteMeasureFunctor (Ctx : MeasurabilityBase.{u}) :
    Ctx.Obj ⥤ MeasurableCone Ctx where
  obj X := finiteMeasureMeasurableCone Ctx (Ctx.Carrier X)
  map φ := finiteMeasurePushforward Ctx φ.toFun φ.measurable
  map_id X := finiteMeasurePushforward_id Ctx (Ctx.Carrier X)
  map_comp f g := finiteMeasurePushforward_comp Ctx f.measurable g.measurable

/-- Unfolding identity for `MeasureTheory.finiteMeasureFunctor`. -/
theorem finiteMeasureFunctor_def (Ctx : MeasurabilityBase.{u}) :
    finiteMeasureFunctor Ctx =
      { obj := fun X ↦ finiteMeasureMeasurableCone Ctx (Ctx.Carrier X)
        map := fun φ ↦ finiteMeasurePushforward Ctx φ.toFun φ.measurable
        map_id := fun X ↦ finiteMeasurePushforward_id Ctx (Ctx.Carrier X)
        map_comp := fun f g ↦ finiteMeasurePushforward_comp Ctx f.measurable g.measurable } := by
  rfl

/-- Object action of `MeasureTheory.finiteMeasureFunctor`. -/
@[simp]
theorem finiteMeasureFunctor_obj (Ctx : MeasurabilityBase.{u}) (X : Ctx.Obj) :
    (finiteMeasureFunctor Ctx).obj X = finiteMeasureMeasurableCone Ctx (Ctx.Carrier X) := by
  rfl

/-- Morphism action of `MeasureTheory.finiteMeasureFunctor`. -/
@[simp]
theorem finiteMeasureFunctor_map (Ctx : MeasurabilityBase.{u}) {X Y : Ctx.Obj} (φ : X ⟶ Y) :
    (finiteMeasureFunctor Ctx).map φ = finiteMeasurePushforward Ctx φ.toFun φ.measurable := by
  rfl

/-! ### 4. Non-Vacuity Witnesses -/

/-- Non-vacuity witness: the Dirac measure at `ULift.up true` is nonzero with cone norm `1` in
`finiteMeasureMeasurableCone Ctx (ULift.{u} Bool)` and is detected by an arity-zero test
evaluating to `1`. -/
theorem finiteMeasureMeasurableCone_bool_ne_zero (Ctx : MeasurabilityBase.{u}) :
    (finiteMeasureDirac (ULift.up true) :
        finiteMeasureMeasurableCone Ctx (ULift.{u} Bool)) ≠ 0 ∧
      coneNorm
        (finiteMeasureDirac (ULift.up true) :
          finiteMeasureMeasurableCone Ctx (ULift.{u} Bool)) = 1 ∧
      ∃ m ∈ (finiteMeasureMeasurableCone Ctx (ULift.{u} Bool)).ms.tests Ctx.zero,
        m default
          (finiteMeasureDirac (ULift.up true) :
            finiteMeasureMeasurableCone Ctx (ULift.{u} Bool)) = 1 :=
  ⟨finiteMeasureDirac_ne_zero (ULift.up true), coneNorm_finiteMeasureDirac (ULift.up true),
    fun _ ↦ finiteMeasureDualEval (ULift.{u} Bool) Set.univ MeasurableSet.univ,
    ⟨Set.univ, MeasurableSet.univ, rfl⟩, coneNorm_finiteMeasureDirac (ULift.up true)⟩

/-- Non-vacuity witness: the Dirac measure at `PUnit.unit` is nonzero with cone norm `1` in
`finiteMeasureMeasurableCone Ctx PUnit.{u + 1}` and is detected by an arity-zero test
evaluating to `1`. -/
theorem finiteMeasureMeasurableCone_punit_ne_zero (Ctx : MeasurabilityBase.{u}) :
    (finiteMeasureDirac PUnit.unit : finiteMeasureMeasurableCone Ctx PUnit.{u + 1}) ≠ 0 ∧
      coneNorm
        (finiteMeasureDirac PUnit.unit : finiteMeasureMeasurableCone Ctx PUnit.{u + 1}) = 1 ∧
      ∃ m ∈ (finiteMeasureMeasurableCone Ctx PUnit.{u + 1}).ms.tests Ctx.zero,
        m default
          (finiteMeasureDirac PUnit.unit :
            finiteMeasureMeasurableCone Ctx PUnit.{u + 1}) = 1 :=
  ⟨finiteMeasureDirac_ne_zero PUnit.unit, coneNorm_finiteMeasureDirac PUnit.unit,
    fun _ ↦ finiteMeasureDualEval PUnit.{u + 1} Set.univ MeasurableSet.univ,
    ⟨Set.univ, MeasurableSet.univ, rfl⟩, coneNorm_finiteMeasureDirac PUnit.unit⟩

end MeasureTheory
