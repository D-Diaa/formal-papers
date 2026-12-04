module

public import PaperLib.MeasureTheory.Integral.MeasurableCone

import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Measurable Cone of Paths and Bijection Isomorphism Criterion

This module develops the measurable cone of paths `Cpathm X B` over a measurability context
`MeasureTheory.MeasurabilityBase`, together with the bijection criterion for isomorphisms in
`MeasurableCone Ctx`:

- **Positive cone of measurable paths**: `MeasureTheory.MeasurablePath.instPositiveCone` equips
  `MeasureTheory.MeasurablePath B X` with its pointwise `Order.PositiveCone` structure and
  supremum norm `pathNorm`, with pointwise least upper bounds characterized in
  `MeasureTheory.MeasurablePath.isLUB_iff`.
- **Measurable cone of paths**: `MeasureTheory.pathTest` and
  `MeasureTheory.pathMeasurabilityStructure` define the evaluation tests and measurability
  structure on `MeasureTheory.MeasurablePath B X`, yielding `MeasureTheory.pathMeasurableCone`.
- **Precomposition, flattening, and swapping**: `MeasureTheory.pathPrecompHom`,
  `MeasureTheory.pathFlattenHom`, `MeasureTheory.pathUnflattenHom`,
  `MeasureTheory.pathFlattenIso`, and `MeasureTheory.pathSwapIso` establish precomposition,
  currying/flattening, and Fubini-style swapping isomorphisms in `MeasurableCone Ctx`.
- **Bijection isomorphism criterion**: `MeasureTheory.MeasurableCone.isoOfBijection` constructs an
  isomorphism `B ≅ C` in `MeasurableCone Ctx` from any bijection `e : B ≃ C` preserving
  addition, `ℝ≥0`-scaling, cone norm, and measurable paths, accompanied by the non-vacuity
  witness `MeasureTheory.pathMeasurableCone_unit_ne_zero`.

All definitions and results are universe-polymorphic and proved under standard Lean axioms.
-/

public section

open CategoryTheory
open Order.PositiveCone
open scoped NNReal ENNReal

namespace MeasureTheory

universe u

/-! ### 1. Positive Cone Instance on `MeasurablePath B X` -/

private theorem measurable_ciSup_nnreal {Ω : Type*} [MeasurableSpace Ω]
    (f : ℕ → Ω → ℝ≥0) (hf : ∀ n, Measurable (f n))
    (hbdd : ∀ ω : Ω, BddAbove (Set.range fun n ↦ f n ω)) :
    Measurable fun ω : Ω ↦ ⨆ n, f n ω := by
  have hmeas_enn : Measurable fun ω : Ω ↦ ⨆ n, (f n ω : ℝ≥0∞) :=
    Measurable.iSup fun n ↦ (hf n).coe_nnreal_ennreal
  have heq : (fun ω : Ω ↦ ⨆ n, f n ω) =
      ENNReal.toNNReal ∘ (fun ω : Ω ↦ ⨆ n, (f n ω : ℝ≥0∞)) := by
    funext ω
    rcases hbdd ω with ⟨c, hc⟩
    set s : ℝ≥0∞ := ⨆ n, (f n ω : ℝ≥0∞)
    have hs_le : s ≤ (c : ℝ≥0∞) := iSup_le fun n ↦ ENNReal.coe_le_coe.mpr (hc ⟨n, rfl⟩)
    have hs_top : s ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hs_le
    have hcoe : ((⨆ n, f n ω : ℝ≥0) : ℝ≥0∞) = s := by
      apply le_antisymm
      · rw [← ENNReal.coe_toNNReal hs_top, ENNReal.coe_le_coe]
        refine ciSup_le' fun n ↦ ?_
        rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hs_top]
        exact le_iSup (fun k ↦ (f k ω : ℝ≥0∞)) n
      · exact iSup_le fun n ↦ ENNReal.coe_le_coe.mpr (le_ciSup ⟨c, hc⟩ n)
    change ⨆ n, f n ω = s.toNNReal
    rw [← ENNReal.coe_inj, hcoe, ENNReal.coe_toNNReal hs_top]
  rw [heq]
  exact ENNReal.measurable_toNNReal.comp hmeas_enn

namespace MeasurablePath

section PositiveConeInstance
variable {Ctx : MeasurabilityBase.{u}} {B : MeasurableCone Ctx} {X : Ctx.Obj}

/-- Pointwise zero measurable path. -/
instance instZero : Zero (MeasurablePath B X) where
  zero := ⟨fun _ ↦ 0, IsMeasurablePath.const B X 0⟩

/-- Evaluation of `0 : MeasurablePath B X`. -/
@[simp]
theorem zero_apply (r : Ctx.Carrier X) : (0 : MeasurablePath B X) r = 0 := by
  rfl

/-- Pointwise sum of two measurable paths. -/
instance instAdd : Add (MeasurablePath B X) where
  add γ₁ γ₂ := ⟨fun r ↦ γ₁ r + γ₂ r, γ₁.isMeasurablePath.add γ₂.isMeasurablePath⟩

/-- Evaluation of `γ₁ + γ₂` for measurable paths. -/
@[simp]
theorem add_apply (γ₁ γ₂ : MeasurablePath B X) (r : Ctx.Carrier X) :
    (γ₁ + γ₂) r = γ₁ r + γ₂ r := by
  rfl

/-- Scaling a measurable path by `n : ℕ` yields a measurable path. -/
theorem isMeasurablePath_nsmul (n : ℕ) (γ : MeasurablePath B X) :
    IsMeasurablePath B X (fun r ↦ n • γ r) := by
  have heq : (fun r : Ctx.Carrier X ↦ n • γ r) = fun r ↦ (n : ℝ≥0) • γ r :=
    funext fun r ↦ (Nat.cast_smul_eq_nsmul ℝ≥0 n (γ r)).symm
  rw [heq]
  exact γ.isMeasurablePath.smul (n : ℝ≥0)

/-- Pointwise `ℕ`-scalar multiplication on `MeasurablePath B X`. -/
instance instSMulNat : SMul ℕ (MeasurablePath B X) where
  smul n γ := ⟨fun r ↦ n • γ r, isMeasurablePath_nsmul n γ⟩

/-- Evaluation of `n • γ` for `n : ℕ` and `γ : MeasurablePath B X`. -/
@[simp]
theorem nsmul_apply (n : ℕ) (γ : MeasurablePath B X) (r : Ctx.Carrier X) :
    (n • γ) r = n • γ r := by
  rfl

/-- Pointwise `ℝ≥0`-scalar multiplication on `MeasurablePath B X`. -/
instance instSMulNNReal : SMul ℝ≥0 (MeasurablePath B X) where
  smul a γ := ⟨fun r ↦ a • γ r, γ.isMeasurablePath.smul a⟩

/-- Evaluation of `a • γ` for `a : ℝ≥0` and `γ : MeasurablePath B X`. -/
@[simp]
theorem smul_apply (a : ℝ≥0) (γ : MeasurablePath B X) (r : Ctx.Carrier X) :
    (a • γ) r = a • γ r := by
  rfl

/-- Pointwise `AddCommMonoid` structure on `MeasurablePath B X`. -/
instance instAddCommMonoid : AddCommMonoid (MeasurablePath B X) where
  zero := 0
  add := (· + ·)
  add_assoc γ₁ γ₂ γ₃ := ext fun r ↦ add_assoc (γ₁ r) (γ₂ r) (γ₃ r)
  zero_add γ := ext fun r ↦ zero_add (γ r)
  add_zero γ := ext fun r ↦ add_zero (γ r)
  nsmul n γ := ⟨fun r ↦ n • γ r, isMeasurablePath_nsmul n γ⟩
  nsmul_zero γ := ext fun r ↦ zero_nsmul (γ r)
  nsmul_succ n γ := ext fun r ↦ succ_nsmul (γ r) n
  add_comm γ₁ γ₂ := ext fun r ↦ add_comm (γ₁ r) (γ₂ r)

/-- Pointwise `Module ℝ≥0` structure on `MeasurablePath B X`. -/
instance instModule : Module ℝ≥0 (MeasurablePath B X) where
  smul := (· • ·)
  one_smul γ := ext fun r ↦ one_smul ℝ≥0 (γ r)
  mul_smul a b γ := ext fun r ↦ mul_smul a b (γ r)
  smul_zero a := ext fun _ ↦ smul_zero a
  smul_add a γ₁ γ₂ := ext fun r ↦ smul_add a (γ₁ r) (γ₂ r)
  add_smul a b γ := ext fun r ↦ add_smul a b (γ r)
  zero_smul γ := ext fun r ↦ zero_smul ℝ≥0 (γ r)

/-- Pointwise partial order on `MeasurablePath B X`. -/
instance instPartialOrder : PartialOrder (MeasurablePath B X) where
  le γ₁ γ₂ := ∀ r : Ctx.Carrier X, γ₁ r ≤ γ₂ r
  le_refl γ r := le_rfl
  le_trans _ _ _ h₁₂ h₂₃ r := (h₁₂ r).trans (h₂₃ r)
  le_antisymm _ _ h₁₂ h₂₁ := ext fun r ↦ le_antisymm (h₁₂ r) (h₂₁ r)

/-- Order characterization on `MeasurablePath B X`. -/
theorem le_iff (γ₁ γ₂ : MeasurablePath B X) :
    γ₁ ≤ γ₂ ↔ ∀ r : Ctx.Carrier X, γ₁ r ≤ γ₂ r :=
  Iff.rfl

private noncomputable def subPath {γ₁ γ₂ : MeasurablePath B X} (h : γ₁ ≤ γ₂) :
    MeasurablePath B X where
  toFun r := Order.Precone.coneSub (γ₂ r) (γ₁ r) (h r)
  isMeasurablePath' := by
    refine isMeasurablePath_iff.mpr ⟨Order.isConeBounded_iff.mpr ⟨γ₂.pathNorm, ?_⟩, fun Y m hm ↦ ?_⟩
    · rintro _ ⟨r, rfl⟩
      exact (Order.coneNorm_mono (Order.Precone.coneSub_le (h r))).trans
        (γ₂.coneNorm_apply_le_pathNorm r)
    · have heq : (fun p : Ctx.Carrier Y × Ctx.Carrier X ↦
          m p.1 (Order.Precone.coneSub (γ₂ p.2) (γ₁ p.2) (h p.2))) =
          fun p : Ctx.Carrier Y × Ctx.Carrier X ↦ m p.1 (γ₂ p.2) - m p.1 (γ₁ p.2) := by
        funext p
        symm
        apply tsub_eq_of_eq_add_rev
        rw [← (m p.1).map_add, Order.Precone.add_coneSub_cancel]
      rw [heq]
      exact (γ₂.isMeasurablePath.measurable_pair hm).sub
        (γ₁.isMeasurablePath.measurable_pair hm)

/-- Precone structure on `MeasurablePath B X`. -/
instance instPrecone : Order.Precone (MeasurablePath B X) where
  add_left_cancel' γ₁ γ₂ γ₃ h := ext fun r ↦
    Order.Precone.add_left_cancel (congrArg (fun γ : MeasurablePath B X ↦ γ r) h)
  eq_zero_of_add_eq_zero γ₁ γ₂ h := ext fun r ↦
    Order.Precone.eq_zero_of_add_eq_zero (γ₁ r) (γ₂ r)
      (congrArg (fun γ : MeasurablePath B X ↦ γ r) h)
  le_iff_exists_add γ₁ γ₂ := by
    constructor
    · intro h
      refine ⟨subPath h, ext fun r ↦ ?_⟩
      exact (Order.Precone.add_coneSub_cancel (γ₂ r) (γ₁ r) (h r)).symm
    · rintro ⟨η, rfl⟩ r
      exact Order.Precone.le_add_right (γ₁ r) (η r)

private noncomputable def iSupPath (u : ℕ → MeasurablePath B X) (hu : Monotone u)
    {c : ℝ≥0} (hc : ∀ n, (u n).pathNorm ≤ c) : MeasurablePath B X where
  toFun r :=
    (Order.exists_isLUB_of_monotone_bdd (fun _ _ hmn ↦ hu hmn r)
      (fun n ↦ ((u n).coneNorm_apply_le_pathNorm r).trans (hc n))).choose
  isMeasurablePath' := by
    have hspec : ∀ r : Ctx.Carrier X,
        IsLUB (Set.range fun n ↦ u n r)
          ((Order.exists_isLUB_of_monotone_bdd (fun _ _ hmn ↦ hu hmn r)
            (fun n ↦ ((u n).coneNorm_apply_le_pathNorm r).trans (hc n))).choose) ∧
        coneNorm
          ((Order.exists_isLUB_of_monotone_bdd (fun _ _ hmn ↦ hu hmn r)
            (fun n ↦ ((u n).coneNorm_apply_le_pathNorm r).trans (hc n))).choose) ≤ c :=
      fun r ↦ (Order.exists_isLUB_of_monotone_bdd (fun _ _ hmn ↦ hu hmn r)
        (fun n ↦ ((u n).coneNorm_apply_le_pathNorm r).trans (hc n))).choose_spec
    refine isMeasurablePath_iff.mpr ⟨Order.isConeBounded_iff.mpr ⟨c, ?_⟩, fun Y m hm ↦ ?_⟩
    · rintro _ ⟨r, rfl⟩
      exact (hspec r).2
    · let f : ℕ → Ctx.Carrier Y × Ctx.Carrier X → ℝ≥0 := fun n p ↦ m p.1 (u n p.2)
      have hf : ∀ n, Measurable (f n) := fun n ↦ (u n).isMeasurablePath.measurable_pair hm
      have hbdd : ∀ p : Ctx.Carrier Y × Ctx.Carrier X,
          BddAbove (Set.range fun n ↦ f n p) := fun p ↦ by
        refine ⟨m p.1 ((Order.exists_isLUB_of_monotone_bdd
          (fun _ _ hmn ↦ hu hmn p.2)
          (fun n ↦ ((u n).coneNorm_apply_le_pathNorm p.2).trans (hc n))).choose), ?_⟩
        rintro _ ⟨n, rfl⟩
        exact (m p.1).monotone ((hspec p.2).1.1 ⟨n, rfl⟩)
      have heq : (fun p : Ctx.Carrier Y × Ctx.Carrier X ↦
          m p.1 ((Order.exists_isLUB_of_monotone_bdd
            (fun _ _ hmn ↦ hu hmn p.2)
            (fun n ↦ ((u n).coneNorm_apply_le_pathNorm p.2).trans (hc n))).choose)) =
          fun p : Ctx.Carrier Y × Ctx.Carrier X ↦ ⨆ n, f n p := by
        funext p
        have hlub : IsLUB (Set.range fun n ↦ f n p)
            (m p.1 ((Order.exists_isLUB_of_monotone_bdd
              (fun _ _ hmn ↦ hu hmn p.2)
              (fun n ↦ ((u n).coneNorm_apply_le_pathNorm p.2).trans (hc n))).choose)) :=
          Order.isOmegaContinuous_iff_isLUB.mp (m p.1).omegaContinuous
            (fun _ _ hmn ↦ hu hmn p.2) (hspec p.2).1
        apply le_antisymm
        · exact hlub.2 (by rintro _ ⟨n, rfl⟩; exact le_ciSup (hbdd p) n)
        · exact ciSup_le' fun n ↦ hlub.1 ⟨n, rfl⟩
      rw [heq]
      exact measurable_ciSup_nnreal f hf hbdd

private theorem isLUB_iSupPath (u : ℕ → MeasurablePath B X) (hu : Monotone u)
    {c : ℝ≥0} (hc : ∀ n, (u n).pathNorm ≤ c) :
    IsLUB (Set.range u) (iSupPath u hu hc) := by
  have hspec : ∀ r : Ctx.Carrier X,
      IsLUB (Set.range fun n ↦ u n r) (iSupPath u hu hc r) := fun r ↦
    (Order.exists_isLUB_of_monotone_bdd (fun _ _ hmn ↦ hu hmn r)
      (fun n ↦ ((u n).coneNorm_apply_le_pathNorm r).trans (hc n))).choose_spec.1
  refine ⟨?_, ?_⟩
  · rintro _ ⟨n, rfl⟩ r
    exact (hspec r).1 ⟨n, rfl⟩
  · intro γ hγ r
    exact (hspec r).2 (by rintro _ ⟨n, rfl⟩; exact hγ ⟨n, rfl⟩ r)

private theorem pathNorm_iSupPath_le (u : ℕ → MeasurablePath B X) (hu : Monotone u)
    {c : ℝ≥0} (hc : ∀ n, (u n).pathNorm ≤ c) :
    (iSupPath u hu hc).pathNorm ≤ c := by
  refine pathNorm_le_of_forall fun r ↦ ?_
  exact (Order.exists_isLUB_of_monotone_bdd (fun _ _ hmn ↦ hu hmn r)
    (fun n ↦ ((u n).coneNorm_apply_le_pathNorm r).trans (hc n))).choose_spec.2

/-- Positive cone structure on `MeasurablePath B X` with cone norm `γ ↦ γ.pathNorm`. -/
noncomputable instance instPositiveCone : Order.PositiveCone (MeasurablePath B X) where
  toPrecone := instPrecone
  coneNorm γ := γ.pathNorm
  coneNorm_smul a γ := by
    change (a • γ).pathNorm = a * γ.pathNorm
    apply le_antisymm
    · refine pathNorm_le_of_forall fun r ↦ ?_
      rw [smul_apply, Order.PositiveCone.coneNorm_smul]
      exact mul_le_mul_right (γ.coneNorm_apply_le_pathNorm r) a
    · by_cases ha : a = 0
      · subst ha
        simp
      · have ha_pos : 0 < a := pos_iff_ne_zero.mpr ha
        rw [← le_inv_mul_iff₀ ha_pos]
        refine pathNorm_le_of_forall fun r ↦ ?_
        rw [le_inv_mul_iff₀ ha_pos, ← Order.PositiveCone.coneNorm_smul]
        exact (a • γ).coneNorm_apply_le_pathNorm r
  eq_zero_of_coneNorm_eq_zero γ h := by
    ext r
    have hr : coneNorm (γ r) = 0 :=
      le_antisymm ((γ.coneNorm_apply_le_pathNorm r).trans (le_of_eq h)) zero_le
    exact Order.coneNorm_eq_zero_iff.mp hr
  coneNorm_add_le γ₁ γ₂ := by
    refine pathNorm_le_of_forall fun r ↦ ?_
    exact (Order.PositiveCone.coneNorm_add_le (γ₁ r) (γ₂ r)).trans
      (add_le_add (γ₁.coneNorm_apply_le_pathNorm r) (γ₂.coneNorm_apply_le_pathNorm r))
  coneNorm_le_add γ₁ γ₂ := by
    refine pathNorm_le_of_forall fun r ↦ ?_
    exact (Order.PositiveCone.coneNorm_le_add (γ₁ r) (γ₂ r)).trans
      ((γ₁ + γ₂).coneNorm_apply_le_pathNorm r)
  exists_isLUB_of_monotone_unitBall u hu h1 := by
    exact ⟨iSupPath u hu h1, isLUB_iSupPath u hu h1, pathNorm_iSupPath_le u hu h1⟩

/-- The cone norm on `MeasurablePath B X` equals `γ.pathNorm`. -/
@[simp]
theorem coneNorm_eq (γ : MeasurablePath B X) :
    coneNorm γ = γ.pathNorm := by
  rfl

/-- Least upper bounds of monotone chains in `MeasurablePath B X` are computed pointwise. -/
theorem isLUB_iff {u : ℕ → MeasurablePath B X} (hu : Monotone u)
    {s : MeasurablePath B X} :
    IsLUB (Set.range u) s ↔
      ∀ r : Ctx.Carrier X, IsLUB (Set.range fun n ↦ u n r) (s r) := by
  constructor
  · intro hs r
    have hc : ∀ n, (u n).pathNorm ≤ s.pathNorm :=
      fun n ↦ Order.coneNorm_mono (hs.1 ⟨n, rfl⟩)
    have heq : s = iSupPath u hu hc := hs.unique (isLUB_iSupPath u hu hc)
    rw [heq]
    exact (Order.exists_isLUB_of_monotone_bdd (fun _ _ hmn ↦ hu hmn r)
      (fun n ↦ ((u n).coneNorm_apply_le_pathNorm r).trans (hc n))).choose_spec.1
  · intro hr
    refine ⟨?_, ?_⟩
    · rintro _ ⟨n, rfl⟩ r
      exact (hr r).1 ⟨n, rfl⟩
    · intro γ hγ r
      exact (hr r).2 (by rintro _ ⟨n, rfl⟩; exact hγ ⟨n, rfl⟩ r)

end PositiveConeInstance

end MeasurablePath

/-! ### 2. Measurable Cone of Paths `Cpathm X B` -/

/-- Path evaluation test `Mtpath φ m (s, γ) = m s (γ (φ s))` as an arity-`Y` family of dual
cone functionals on `MeasurablePath B X`. -/
def pathTest {Ctx : MeasurabilityBase.{u}} {B : MeasurableCone Ctx} {X Y : Ctx.Obj}
    (φ : Ctx.Carrier Y → Ctx.Carrier X) (_hφ : Measurable φ)
    (m : Ctx.Carrier Y → Order.ConeDual B) (_hm : m ∈ B.ms.tests Y) :
    Ctx.Carrier Y → Order.ConeDual (MeasurablePath B X) :=
  fun s ↦
    { toFun := fun γ ↦ m s (γ (φ s))
      map_add' := fun γ₁ γ₂ ↦ (m s).map_add (γ₁ (φ s)) (γ₂ (φ s))
      map_smul' := fun a γ ↦ (m s).map_smul a (γ (φ s))
      omegaContinuous' := by
        rw [Order.isOmegaContinuous_cone_iff]
        refine ⟨fun γ₁ γ₂ hγ ↦ (m s).monotone (hγ (φ s)), fun u hu _ γ hs ↦ ?_⟩
        exact Order.isOmegaContinuous_iff_isLUB.mp (m s).omegaContinuous
          (fun _ _ hmn ↦ hu hmn (φ s)) ((MeasurablePath.isLUB_iff hu).mp hs (φ s)) }

/-- Unfolding identity for `MeasureTheory.pathTest`. -/
theorem pathTest_def {Ctx : MeasurabilityBase.{u}} {B : MeasurableCone Ctx} {X Y : Ctx.Obj}
    (φ : Ctx.Carrier Y → Ctx.Carrier X) (hφ : Measurable φ)
    (m : Ctx.Carrier Y → Order.ConeDual B) (hm : m ∈ B.ms.tests Y) (s : Ctx.Carrier Y) :
    (pathTest φ hφ m hm s : MeasurablePath B X → ℝ≥0) = fun γ ↦ m s (γ (φ s)) := by
  rfl

/-- Evaluation of `MeasureTheory.pathTest`. -/
@[simp]
theorem pathTest_apply {Ctx : MeasurabilityBase.{u}} {B : MeasurableCone Ctx} {X Y : Ctx.Obj}
    (φ : Ctx.Carrier Y → Ctx.Carrier X) (hφ : Measurable φ)
    (m : Ctx.Carrier Y → Order.ConeDual B) (hm : m ∈ B.ms.tests Y)
    (s : Ctx.Carrier Y) (γ : MeasurablePath B X) :
    pathTest φ hφ m hm s γ = m s (γ (φ s)) := by
  rfl

private theorem coneDualNorm_pathTest_point {Ctx : MeasurabilityBase.{u}}
    {B : MeasurableCone Ctx} (X : Ctx.Obj) (r₀ : Ctx.Carrier X)
    {m : Ctx.Carrier Ctx.zero → Order.ConeDual B} (hm : m ∈ B.ms.tests Ctx.zero) :
    Order.coneDualNorm
        (pathTest (fun _ : Ctx.Carrier Ctx.zero ↦ r₀) measurable_const m hm default) =
      Order.coneDualNorm (m default) := by
  let t := pathTest (fun _ : Ctx.Carrier Ctx.zero ↦ r₀) measurable_const m hm default
  have hb_m : BddAbove (m default '' Order.unitBall B) :=
    B.ms.bddAbove_image_unitBall hm default
  have hb_t : BddAbove (t '' Order.unitBall (MeasurablePath B X)) := by
    refine ⟨Order.coneDualNorm (m default), ?_⟩
    rintro _ ⟨γ, hγ, rfl⟩
    have hγr : γ r₀ ∈ Order.unitBall B :=
      Order.mem_unitBall_iff.mpr
        ((γ.coneNorm_apply_le_pathNorm r₀).trans (Order.mem_unitBall_iff.mp hγ))
    change m default (γ r₀) ≤ Order.coneDualNorm (m default)
    rw [Order.coneDualNorm_def]
    exact le_csSup hb_m ⟨γ r₀, hγr, rfl⟩
  apply le_antisymm
  · refine Order.coneDualNorm_le_of_forall_unitBall fun γ hγ ↦ ?_
    have hγr : γ r₀ ∈ Order.unitBall B :=
      Order.mem_unitBall_iff.mpr
        ((γ.coneNorm_apply_le_pathNorm r₀).trans (Order.mem_unitBall_iff.mp hγ))
    change m default (γ r₀) ≤ Order.coneDualNorm (m default)
    rw [Order.coneDualNorm_def]
    exact le_csSup hb_m ⟨γ r₀, hγr, rfl⟩
  · rw [Order.coneDualNorm_def, Order.coneDualNorm_def]
    refine csSup_le_csSup hb_t ⟨m default 0, 0, Order.zero_mem_unitBall B, rfl⟩ ?_
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨MeasurablePath.const B X y, ?_, rfl⟩
    rw [Order.mem_unitBall_iff, MeasurablePath.coneNorm_eq, MeasurablePath.pathNorm_const]
    exact Order.mem_unitBall_iff.mp hy

/-- Canonical measurability structure on `MeasurablePath B X` generated by `MeasureTheory.pathTest`
families. -/
def pathMeasurabilityStructure (Ctx : MeasurabilityBase.{u}) (X : Ctx.Obj)
    (B : MeasurableCone Ctx) : MeasurabilityStructure Ctx (MeasurablePath B X) where
  tests Y :=
    { pathTest φ hφ m hm |
      (φ : Ctx.Carrier Y → Ctx.Carrier X) (hφ : Measurable φ)
      (m : Ctx.Carrier Y → Order.ConeDual B) (hm : m ∈ B.ms.tests Y) }
  le_one_of_mem_unitBall ht s γ hγ := by
    rcases ht with ⟨φ, hφ, m, hm, rfl⟩
    have hγφ : γ (φ s) ∈ Order.unitBall B :=
      Order.mem_unitBall_iff.mpr
        ((γ.coneNorm_apply_le_pathNorm (φ s)).trans (Order.mem_unitBall_iff.mp hγ))
    exact B.ms.le_one_of_mem_unitBall hm s (γ (φ s)) hγφ
  measurable_eval_of_mem_unitBall ht γ _ := by
    rcases ht with ⟨φ, hφ, m, hm, rfl⟩
    exact (γ.isMeasurablePath.measurable_pair hm).comp (measurable_id.prodMk hφ)
  comp_mem := @fun _ _ _ ht ψ hψ ↦ by
    rcases ht with ⟨φ, hφ, m, hm, rfl⟩
    exact ⟨φ ∘ ψ, hφ.comp hψ, fun w ↦ m (ψ w), B.ms.comp_mem hm hψ, rfl⟩
  sep γ₁ γ₂ h := by
    ext r₀
    refine B.ms.sep (γ₁ r₀) (γ₂ r₀) fun m hm ↦ ?_
    exact h (pathTest (fun _ ↦ r₀) measurable_const m hm)
      ⟨fun _ ↦ r₀, measurable_const, m, hm, rfl⟩
  norm_eq_sSup γ := by
    refine MeasurabilityStructure.norm_eq_sSup_of_forall_pos
      (fun t ht η hη ↦ by
        rcases ht with ⟨φ, hφ, m, hm, rfl⟩
        have hηφ : η (φ default) ∈ Order.unitBall B :=
          Order.mem_unitBall_iff.mpr
            ((η.coneNorm_apply_le_pathNorm (φ default)).trans (Order.mem_unitBall_iff.mp hη))
        exact B.ms.le_one_of_mem_unitBall hm default (η (φ default)) hηφ)
      (fun η hη ε hε ↦ ?_) γ
    have hpos : 0 < η.pathNorm := Order.coneNorm_pos_iff.mpr hη
    let δ : ℝ≥0 := ε / 2
    have hδ : 0 < δ := half_pos hε
    have hex : ∃ r₀ : Ctx.Carrier X, η r₀ ≠ 0 ∧ η.pathNorm ≤ coneNorm (η r₀) + δ := by
      by_cases hle : η.pathNorm ≤ δ
      · have hr : ∃ r₀ : Ctx.Carrier X, η r₀ ≠ 0 := by
          by_contra h
          push Not at h
          exact hη (MeasurablePath.ext h)
        rcases hr with ⟨r₀, hr₀⟩
        exact ⟨r₀, hr₀, hle.trans le_add_self⟩
      · push Not at hle
        obtain ⟨r₀_init⟩ := Ctx.nonempty X
        have hne : (Set.range fun r : Ctx.Carrier X ↦ coneNorm (η r)).Nonempty :=
          ⟨_, r₀_init, rfl⟩
        have hlt : η.pathNorm - δ < sSup (Set.range fun r : Ctx.Carrier X ↦ coneNorm (η r)) := by
          rw [← MeasurablePath.pathNorm_def]
          exact tsub_lt_self hpos hδ
        rcases exists_lt_of_lt_csSup hne hlt with ⟨_, ⟨r₀, rfl⟩, hr₀⟩
        have hr₀_ne : η r₀ ≠ 0 := by
          intro h0
          have hr₀' : η.pathNorm - δ < coneNorm (η r₀) := hr₀
          rw [h0, Order.coneNorm_zero] at hr₀'
          exact not_lt_of_ge zero_le hr₀'
        refine ⟨r₀, hr₀_ne, ?_⟩
        have hcancel : η.pathNorm - δ + δ = η.pathNorm := tsub_add_cancel_of_le hle.le
        rw [← hcancel]
        exact add_le_add_left hr₀.le δ
    rcases hex with ⟨r₀, hr₀, hη_le⟩
    rcases B.ms.norm_le_div_add_of_pos hr₀ hδ with ⟨m, hm, hm0, hnorm⟩
    let t := pathTest (fun _ : Ctx.Carrier Ctx.zero ↦ r₀) measurable_const m hm
    have ht_mem : t ∈
        { pathTest φ hφ m' hm' |
          (φ : Ctx.Carrier Ctx.zero → Ctx.Carrier X) (hφ : Measurable φ)
          (m' : Ctx.Carrier Ctx.zero → Order.ConeDual B) (hm' : m' ∈ B.ms.tests Ctx.zero) } :=
      ⟨fun _ ↦ r₀, measurable_const, m, hm, rfl⟩
    have ht0 : t default ≠ 0 := by
      intro h0
      apply hm0
      refine Order.ConeLinearMap.ext fun y ↦ ?_
      have hy : t default (MeasurablePath.const B X y) = 0 := by
        rw [h0]
        rfl
      change pathTest (fun _ : Ctx.Carrier Ctx.zero ↦ r₀) measurable_const m hm default
        (MeasurablePath.const B X y) = 0 at hy
      rw [pathTest_apply, MeasurablePath.const_apply] at hy
      rw [Order.ConeLinearMap.zero_coe_apply]
      exact hy
    refine ⟨t, ht_mem, ht0, ?_⟩
    have hdual : Order.coneDualNorm (t default) = Order.coneDualNorm (m default) :=
      coneDualNorm_pathTest_point X r₀ hm
    have heval : t default η = m default (η r₀) := rfl
    rw [MeasurablePath.coneNorm_eq, hdual, heval]
    calc
      η.pathNorm ≤ coneNorm (η r₀) + δ := hη_le
      _ ≤ (m default (η r₀) / Order.coneDualNorm (m default) + δ) + δ :=
        add_le_add_left hnorm δ
      _ = m default (η r₀) / Order.coneDualNorm (m default) + (δ + δ) := add_assoc _ _ _
      _ = m default (η r₀) / Order.coneDualNorm (m default) + ε := by
        rw [add_halves ε]

/-- Unfolding identity for `MeasureTheory.pathMeasurabilityStructure`. -/
theorem pathMeasurabilityStructure_def (Ctx : MeasurabilityBase.{u}) (X : Ctx.Obj)
    (B : MeasurableCone Ctx) (Y : Ctx.Obj) :
    (pathMeasurabilityStructure Ctx X B).tests Y =
      { pathTest φ hφ m hm |
        (φ : Ctx.Carrier Y → Ctx.Carrier X) (hφ : Measurable φ)
        (m : Ctx.Carrier Y → Order.ConeDual B) (hm : m ∈ B.ms.tests Y) } := by
  rfl

/-- Characterization of the test families of `MeasureTheory.pathMeasurabilityStructure`. -/
@[simp]
theorem pathMeasurabilityStructure_tests (Ctx : MeasurabilityBase.{u}) (X : Ctx.Obj)
    (B : MeasurableCone Ctx) (Y : Ctx.Obj) :
    (pathMeasurabilityStructure Ctx X B).tests Y =
      { pathTest φ hφ m hm |
        (φ : Ctx.Carrier Y → Ctx.Carrier X) (hφ : Measurable φ)
        (m : Ctx.Carrier Y → Order.ConeDual B) (hm : m ∈ B.ms.tests Y) } := by
  rfl

/-- The measurable cone of paths `Cpathm X B` over a measurability context `Ctx`. -/
@[expose]
noncomputable def pathMeasurableCone (Ctx : MeasurabilityBase.{u}) (X : Ctx.Obj)
    (B : MeasurableCone Ctx) : MeasurableCone Ctx :=
  MeasurableCone.of (MeasurablePath B X) (pathMeasurabilityStructure Ctx X B)

/-- Unfolding identity for `MeasureTheory.pathMeasurableCone`. -/
theorem pathMeasurableCone_def (Ctx : MeasurabilityBase.{u}) (X : Ctx.Obj)
    (B : MeasurableCone Ctx) :
    pathMeasurableCone Ctx X B =
      MeasurableCone.of (MeasurablePath B X) (pathMeasurabilityStructure Ctx X B) := by
  rfl

/-- The underlying type of `MeasureTheory.pathMeasurableCone Ctx X B` is
`MeasureTheory.MeasurablePath B X`. -/
@[simp]
theorem pathMeasurableCone_carrier (Ctx : MeasurabilityBase.{u}) (X : Ctx.Obj)
    (B : MeasurableCone Ctx) :
    (pathMeasurableCone Ctx X B : Type u) = MeasurablePath B X := by
  rfl

/-- Characterization of the test families of `MeasureTheory.pathMeasurableCone`. -/
@[simp]
theorem pathMeasurableCone_tests (Ctx : MeasurabilityBase.{u}) (X : Ctx.Obj)
    (B : MeasurableCone Ctx) (Y : Ctx.Obj) :
    (pathMeasurableCone Ctx X B).ms.tests Y =
      { pathTest φ hφ m hm |
        (φ : Ctx.Carrier Y → Ctx.Carrier X) (hφ : Measurable φ)
        (m : Ctx.Carrier Y → Order.ConeDual B) (hm : m ∈ B.ms.tests Y) } := by
  rfl

/-! ### 3. Path Precomposition, Flattening, and Swapping Isomorphisms -/

/-- Precomposition along a measurable map `ψ : Ctx.Carrier Y → Ctx.Carrier X` as a morphism
`pathMeasurableCone Ctx X B ⟶ pathMeasurableCone Ctx Y B` in `MeasurableCone Ctx`. -/
noncomputable def pathPrecompHom {Ctx : MeasurabilityBase.{u}} (B : MeasurableCone Ctx)
    {X Y : Ctx.Obj} (ψ : Ctx.Carrier Y → Ctx.Carrier X) (hψ : Measurable ψ) :
    MeasurableConeHom (pathMeasurableCone Ctx X B) (pathMeasurableCone Ctx Y B) where
  toFun (γ : MeasurablePath B X) := γ.precomp ψ hψ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  omegaContinuous' := by
    change Order.IsOmegaContinuous (fun γ : MeasurablePath B X ↦ γ.precomp ψ hψ)
    rw [Order.isOmegaContinuous_cone_iff (P := MeasurablePath B X) (Q := MeasurablePath B Y)]
    refine ⟨fun γ₁ γ₂ hγ s ↦ hγ (ψ s), fun u hu _ γ hs ↦ ?_⟩
    rw [MeasurablePath.isLUB_iff (fun _ _ hmn s ↦ hu hmn (ψ s))]
    intro s
    exact (MeasurablePath.isLUB_iff hu).mp hs (ψ s)
  coneNorm_le' (γ : MeasurablePath B X) := by
    change (γ.precomp ψ hψ).pathNorm ≤ γ.pathNorm
    exact MeasurablePath.pathNorm_le_of_forall fun s ↦ γ.coneNorm_apply_le_pathNorm (ψ s)
  map_measurablePath' Z Φ hΦ := by
    let Φ' : Ctx.Carrier Z → MeasurablePath B X := Φ
    rcases isMeasurablePath_iff.mp hΦ with ⟨hcb, hpair⟩
    rcases Order.isConeBounded_iff.mp hcb with ⟨c, hc⟩
    refine isMeasurablePath_iff.mpr ⟨Order.isConeBounded_iff.mpr ⟨c, ?_⟩, fun W t ht ↦ ?_⟩
    · rintro _ ⟨z, rfl⟩
      have hnorm : coneNorm ((Φ' z).precomp ψ hψ) ≤ coneNorm (Φ' z) :=
        MeasurablePath.pathNorm_le_of_forall fun s ↦ (Φ' z).coneNorm_apply_le_pathNorm (ψ s)
      exact hnorm.trans (hc _ ⟨z, rfl⟩)
    · rcases ht with ⟨φ, hφ, m, hm, rfl⟩
      exact hpair W (pathTest (ψ ∘ φ) (hψ.comp hφ) m hm)
        ⟨ψ ∘ φ, hψ.comp hφ, m, hm, rfl⟩

/-- Unfolding identity for `MeasureTheory.pathPrecompHom`. -/
theorem pathPrecompHom_def {Ctx : MeasurabilityBase.{u}} (B : MeasurableCone Ctx)
    {X Y : Ctx.Obj} (ψ : Ctx.Carrier Y → Ctx.Carrier X) (hψ : Measurable ψ) :
    (pathPrecompHom B ψ hψ : MeasurablePath B X → MeasurablePath B Y) =
      fun γ ↦ γ.precomp ψ hψ := by
  rfl

/-- Evaluation of `MeasureTheory.pathPrecompHom`. -/
@[simp]
theorem pathPrecompHom_apply {Ctx : MeasurabilityBase.{u}} (B : MeasurableCone Ctx)
    {X Y : Ctx.Obj} (ψ : Ctx.Carrier Y → Ctx.Carrier X) (hψ : Measurable ψ)
    (γ : pathMeasurableCone Ctx X B) (s : Ctx.Carrier Y) :
    DFunLike.coe (F := MeasurablePath B Y) (pathPrecompHom B ψ hψ γ) s =
      DFunLike.coe (F := MeasurablePath B X) γ (ψ s) := by
  rfl

/-- Flattening a path into `pathMeasurableCone Ctx Y B` yields a measurable path on `Ctx.prod X Y`.
-/
theorem isMeasurablePath_flatten {Ctx : MeasurabilityBase.{u}}
    (B : MeasurableCone Ctx) (X Y : Ctx.Obj)
    (η : MeasurablePath (pathMeasurableCone Ctx Y B) X) :
    IsMeasurablePath B (Ctx.prod X Y)
      (fun t ↦
        DFunLike.coe (F := MeasurablePath B Y)
          (η (Ctx.prodEquiv X Y t).1) (Ctx.prodEquiv X Y t).2) := by
  let e := Ctx.prodEquiv X Y
  let η' : Ctx.Carrier X → MeasurablePath B Y := fun r ↦ η r
  refine isMeasurablePath_iff.mpr ⟨Order.isConeBounded_iff.mpr ⟨η.pathNorm, ?_⟩, fun Z m hm ↦ ?_⟩
  · rintro _ ⟨t, rfl⟩
    exact ((η' (e t).1).coneNorm_apply_le_pathNorm (e t).2).trans
      (η.coneNorm_apply_le_pathNorm (e t).1)
  · let eZY := Ctx.prodEquiv Z Y
    let φ : Ctx.Carrier (Ctx.prod Z Y) → Ctx.Carrier Y := fun w ↦ (eZY w).2
    have hφ : Measurable φ := measurable_snd.comp eZY.measurable
    let m' : Ctx.Carrier (Ctx.prod Z Y) → Order.ConeDual B := fun w ↦ m (eZY w).1
    have hm' : m' ∈ B.ms.tests (Ctx.prod Z Y) :=
      B.ms.comp_mem hm (measurable_fst.comp eZY.measurable)
    let T := pathTest φ hφ m' hm'
    have hT : T ∈ (pathMeasurableCone Ctx Y B).ms.tests (Ctx.prod Z Y) :=
      ⟨φ, hφ, m', hm', rfl⟩
    have hpair := η.isMeasurablePath.measurable_pair hT
    let g : Ctx.Carrier Z × Ctx.Carrier (Ctx.prod X Y) →
        Ctx.Carrier (Ctx.prod Z Y) × Ctx.Carrier X :=
      fun p ↦ (eZY.symm (p.1, (e p.2).2), (e p.2).1)
    have hg : Measurable g :=
      (eZY.symm.measurable.comp
        (measurable_fst.prodMk ((measurable_snd.comp e.measurable).comp measurable_snd))).prodMk
        ((measurable_fst.comp e.measurable).comp measurable_snd)
    have heq : (fun p : Ctx.Carrier Z × Ctx.Carrier (Ctx.prod X Y) ↦ T (g p).1 (η (g p).2)) =
        fun p : Ctx.Carrier Z × Ctx.Carrier (Ctx.prod X Y) ↦
          m p.1 (η' (e p.2).1 (e p.2).2) := by
      funext p
      let ηgp : MeasurablePath B Y := η (g p).2
      change pathTest φ hφ m' hm' (g p).1 ηgp = m p.1 (η' (e p.2).1 (e p.2).2)
      rw [pathTest_apply]
      simp [g, φ, m', η', ηgp, eZY.apply_symm_apply]
    rw [← heq]
    exact hpair.comp hg

/-- Flattening morphism `Cpathm X (Cpathm Y B) ⟶ Cpathm (X × Y) B` mapping `η` to
`t ↦ η (Ctx.prodEquiv X Y t).1 (Ctx.prodEquiv X Y t).2`. -/
noncomputable def pathFlattenHom {Ctx : MeasurabilityBase.{u}}
    (B : MeasurableCone Ctx) (X Y : Ctx.Obj) :
    MeasurableConeHom
      (pathMeasurableCone Ctx X (pathMeasurableCone Ctx Y B))
      (pathMeasurableCone Ctx (Ctx.prod X Y) B) where
  toFun (η : MeasurablePath (pathMeasurableCone Ctx Y B) X) :=
    { toFun := fun t ↦
        DFunLike.coe (F := MeasurablePath B Y)
          (η (Ctx.prodEquiv X Y t).1) (Ctx.prodEquiv X Y t).2
      isMeasurablePath' := isMeasurablePath_flatten B X Y η }
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  omegaContinuous' := by
    change Order.IsOmegaContinuous
      (fun η : MeasurablePath (pathMeasurableCone Ctx Y B) X ↦
        ({ toFun := fun t ↦
            DFunLike.coe (F := MeasurablePath B Y)
              (η (Ctx.prodEquiv X Y t).1) (Ctx.prodEquiv X Y t).2
           isMeasurablePath' := isMeasurablePath_flatten B X Y η } :
          MeasurablePath B (Ctx.prod X Y)))
    rw [Order.isOmegaContinuous_cone_iff
      (P := MeasurablePath (pathMeasurableCone Ctx Y B) X)
      (Q := MeasurablePath B (Ctx.prod X Y))]
    refine ⟨fun η₁ η₂ hη t ↦ hη (Ctx.prodEquiv X Y t).1 (Ctx.prodEquiv X Y t).2,
      fun u hu _ η hs ↦ ?_⟩
    rw [MeasurablePath.isLUB_iff
      (fun _ _ hmn t ↦ hu hmn (Ctx.prodEquiv X Y t).1 (Ctx.prodEquiv X Y t).2)]
    intro t
    exact (MeasurablePath.isLUB_iff
      (fun _ _ hmn s ↦ hu hmn (Ctx.prodEquiv X Y t).1 s)).mp
      ((MeasurablePath.isLUB_iff hu).mp hs (Ctx.prodEquiv X Y t).1) (Ctx.prodEquiv X Y t).2
  coneNorm_le' (η : MeasurablePath (pathMeasurableCone Ctx Y B) X) := by
    let η' : Ctx.Carrier X → MeasurablePath B Y := fun r ↦ η r
    refine MeasurablePath.pathNorm_le_of_forall fun t ↦ ?_
    exact ((η' (Ctx.prodEquiv X Y t).1).coneNorm_apply_le_pathNorm
      (Ctx.prodEquiv X Y t).2).trans (η.coneNorm_apply_le_pathNorm (Ctx.prodEquiv X Y t).1)
  map_measurablePath' W Φ hΦ := by
    let Φ' : Ctx.Carrier W → MeasurablePath (pathMeasurableCone Ctx Y B) X := Φ
    rcases isMeasurablePath_iff.mp hΦ with ⟨hcb, hpair⟩
    rcases Order.isConeBounded_iff.mp hcb with ⟨c, hc⟩
    refine isMeasurablePath_iff.mpr ⟨Order.isConeBounded_iff.mpr ⟨c, ?_⟩, fun Z T hT ↦ ?_⟩
    · rintro _ ⟨w, rfl⟩
      let Φw : Ctx.Carrier X → MeasurablePath B Y := fun r ↦ Φ' w r
      have hle : coneNorm (⟨fun t ↦
          Φw (Ctx.prodEquiv X Y t).1 (Ctx.prodEquiv X Y t).2,
          isMeasurablePath_flatten B X Y (Φ' w)⟩ : MeasurablePath B (Ctx.prod X Y)) ≤
          coneNorm (Φ' w) := by
        refine MeasurablePath.pathNorm_le_of_forall fun t ↦ ?_
        exact ((Φw (Ctx.prodEquiv X Y t).1).coneNorm_apply_le_pathNorm
          (Ctx.prodEquiv X Y t).2).trans
          ((Φ' w).coneNorm_apply_le_pathNorm (Ctx.prodEquiv X Y t).1)
      exact hle.trans (hc _ ⟨w, rfl⟩)
    · rcases hT with ⟨φ, hφ, m, hm, rfl⟩
      let φ₁ : Ctx.Carrier Z → Ctx.Carrier X := fun z ↦ (Ctx.prodEquiv X Y (φ z)).1
      have hφ₁ : Measurable φ₁ :=
        (measurable_fst.comp (Ctx.prodEquiv X Y).measurable).comp hφ
      let φ₂ : Ctx.Carrier Z → Ctx.Carrier Y := fun z ↦ (Ctx.prodEquiv X Y (φ z)).2
      have hφ₂ : Measurable φ₂ :=
        (measurable_snd.comp (Ctx.prodEquiv X Y).measurable).comp hφ
      let TY := pathTest φ₂ hφ₂ m hm
      have hTY : TY ∈ (pathMeasurableCone Ctx Y B).ms.tests Z := ⟨φ₂, hφ₂, m, hm, rfl⟩
      let TX := pathTest (B := pathMeasurableCone Ctx Y B) φ₁ hφ₁ TY hTY
      have hTX : TX ∈ (pathMeasurableCone Ctx X (pathMeasurableCone Ctx Y B)).ms.tests Z :=
        ⟨φ₁, hφ₁, TY, hTY, rfl⟩
      exact hpair Z TX hTX

/-- Unfolding identity for `MeasureTheory.pathFlattenHom`. -/
theorem pathFlattenHom_def {Ctx : MeasurabilityBase.{u}}
    (B : MeasurableCone Ctx) (X Y : Ctx.Obj) :
    (pathFlattenHom B X Y :
        MeasurablePath (pathMeasurableCone Ctx Y B) X → MeasurablePath B (Ctx.prod X Y)) =
      fun (η : MeasurablePath (pathMeasurableCone Ctx Y B) X) ↦
        { toFun := fun t ↦
            DFunLike.coe (F := MeasurablePath B Y)
              (η (Ctx.prodEquiv X Y t).1) (Ctx.prodEquiv X Y t).2
          isMeasurablePath' := isMeasurablePath_flatten B X Y η } := by
  rfl

/-- Evaluation of `MeasureTheory.pathFlattenHom`. -/
@[simp]
theorem pathFlattenHom_apply {Ctx : MeasurabilityBase.{u}}
    (B : MeasurableCone Ctx) (X Y : Ctx.Obj)
    (η : pathMeasurableCone Ctx X (pathMeasurableCone Ctx Y B))
    (t : Ctx.Carrier (Ctx.prod X Y)) :
    DFunLike.coe (F := MeasurablePath B (Ctx.prod X Y)) (pathFlattenHom B X Y η) t =
      DFunLike.coe (F := MeasurablePath B Y)
        (DFunLike.coe (F := MeasurablePath (pathMeasurableCone Ctx Y B) X)
          η (Ctx.prodEquiv X Y t).1) (Ctx.prodEquiv X Y t).2 := by
  rfl

/-- Unflattening a path on `Ctx.prod X Y` yields a measurable path into
`pathMeasurableCone Ctx Y B`. -/
theorem isMeasurablePath_unflatten {Ctx : MeasurabilityBase.{u}}
    (B : MeasurableCone Ctx) (X Y : Ctx.Obj)
    (γ : MeasurablePath B (Ctx.prod X Y)) :
    IsMeasurablePath (pathMeasurableCone Ctx Y B) X
      (fun r ↦ γ.precomp (fun s ↦ (Ctx.prodEquiv X Y).symm (r, s))
        ((Ctx.prodEquiv X Y).symm.measurable.comp (measurable_const.prodMk measurable_id))) := by
  let e := Ctx.prodEquiv X Y
  refine isMeasurablePath_iff.mpr ⟨Order.isConeBounded_iff.mpr ⟨γ.pathNorm, ?_⟩, fun Z T hT ↦ ?_⟩
  · rintro _ ⟨r, rfl⟩
    refine MeasurablePath.pathNorm_le_of_forall fun s ↦ ?_
    exact γ.coneNorm_apply_le_pathNorm (e.symm (r, s))
  · rcases hT with ⟨φ, hφ, m, hm, rfl⟩
    let g : Ctx.Carrier Z × Ctx.Carrier X → Ctx.Carrier Z × Ctx.Carrier (Ctx.prod X Y) :=
      fun q ↦ (q.1, e.symm (q.2, φ q.1))
    have hg : Measurable g :=
      measurable_fst.prodMk
        (e.symm.measurable.comp (measurable_snd.prodMk (hφ.comp measurable_fst)))
    exact (γ.isMeasurablePath.measurable_pair hm).comp hg

/-- Currying / unflattening morphism `Cpathm (X × Y) B ⟶ Cpathm X (Cpathm Y B)` inverse to
`MeasureTheory.pathFlattenHom`. -/
noncomputable def pathUnflattenHom {Ctx : MeasurabilityBase.{u}}
    (B : MeasurableCone Ctx) (X Y : Ctx.Obj) :
    MeasurableConeHom
      (pathMeasurableCone Ctx (Ctx.prod X Y) B)
      (pathMeasurableCone Ctx X (pathMeasurableCone Ctx Y B)) where
  toFun (γ : MeasurablePath B (Ctx.prod X Y)) :=
    { toFun := fun r ↦ γ.precomp (fun s ↦ (Ctx.prodEquiv X Y).symm (r, s))
        ((Ctx.prodEquiv X Y).symm.measurable.comp (measurable_const.prodMk measurable_id))
      isMeasurablePath' := isMeasurablePath_unflatten B X Y γ }
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  omegaContinuous' := by
    let F : MeasurablePath B (Ctx.prod X Y) → MeasurablePath (pathMeasurableCone Ctx Y B) X :=
      fun γ ↦
        { toFun := fun r ↦ γ.precomp (fun s ↦ (Ctx.prodEquiv X Y).symm (r, s))
            ((Ctx.prodEquiv X Y).symm.measurable.comp (measurable_const.prodMk measurable_id))
          isMeasurablePath' := isMeasurablePath_unflatten B X Y γ }
    change Order.IsOmegaContinuous F
    rw [Order.isOmegaContinuous_cone_iff
      (P := MeasurablePath B (Ctx.prod X Y))
      (Q := MeasurablePath (pathMeasurableCone Ctx Y B) X)]
    refine ⟨fun γ₁ γ₂ hγ r s ↦ hγ ((Ctx.prodEquiv X Y).symm (r, s)),
      fun u hu _ γ hs ↦ ?_⟩
    have hu' : Monotone (F ∘ u) :=
      fun _ _ hmn r s ↦ hu hmn ((Ctx.prodEquiv X Y).symm (r, s))
    rw [MeasurablePath.isLUB_iff hu']
    intro r
    have hu'' :
        Monotone fun n ↦
          (u n).precomp (fun s ↦ (Ctx.prodEquiv X Y).symm (r, s))
            ((Ctx.prodEquiv X Y).symm.measurable.comp (measurable_const.prodMk measurable_id)) :=
      fun _ _ hmn s ↦ hu hmn ((Ctx.prodEquiv X Y).symm (r, s))
    exact (MeasurablePath.isLUB_iff hu'').mpr fun s ↦
      (MeasurablePath.isLUB_iff hu).mp hs ((Ctx.prodEquiv X Y).symm (r, s))
  coneNorm_le' (γ : MeasurablePath B (Ctx.prod X Y)) := by
    refine MeasurablePath.pathNorm_le_of_forall fun r ↦ ?_
    refine MeasurablePath.pathNorm_le_of_forall fun s ↦ ?_
    exact γ.coneNorm_apply_le_pathNorm ((Ctx.prodEquiv X Y).symm (r, s))
  map_measurablePath' W Ψ hΨ := by
    let Ψ' : Ctx.Carrier W → MeasurablePath B (Ctx.prod X Y) := Ψ
    rcases isMeasurablePath_iff.mp hΨ with ⟨hcb, hpair⟩
    rcases Order.isConeBounded_iff.mp hcb with ⟨c, hc⟩
    refine isMeasurablePath_iff.mpr ⟨Order.isConeBounded_iff.mpr ⟨c, ?_⟩, fun Z TX hTX ↦ ?_⟩
    · rintro _ ⟨w, rfl⟩
      have hle :
          coneNorm (⟨fun r ↦ (Ψ' w).precomp (fun s ↦ (Ctx.prodEquiv X Y).symm (r, s))
            ((Ctx.prodEquiv X Y).symm.measurable.comp (measurable_const.prodMk measurable_id)),
            isMeasurablePath_unflatten B X Y (Ψ' w)⟩ :
              MeasurablePath (pathMeasurableCone Ctx Y B) X) ≤
            coneNorm (Ψ' w) := by
        refine MeasurablePath.pathNorm_le_of_forall fun r ↦ ?_
        refine MeasurablePath.pathNorm_le_of_forall fun s ↦ ?_
        exact (Ψ' w).coneNorm_apply_le_pathNorm ((Ctx.prodEquiv X Y).symm (r, s))
      exact hle.trans (hc _ ⟨w, rfl⟩)
    · rcases hTX with ⟨φ₁, hφ₁, TY, hTY, rfl⟩
      rcases hTY with ⟨φ₂, hφ₂, m, hm, rfl⟩
      let φ : Ctx.Carrier Z → Ctx.Carrier (Ctx.prod X Y) :=
        fun z ↦ (Ctx.prodEquiv X Y).symm (φ₁ z, φ₂ z)
      have hφ : Measurable φ := (Ctx.prodEquiv X Y).symm.measurable.comp (hφ₁.prodMk hφ₂)
      exact hpair Z (pathTest φ hφ m hm) ⟨φ, hφ, m, hm, rfl⟩

/-- Unfolding identity for `MeasureTheory.pathUnflattenHom`. -/
theorem pathUnflattenHom_def {Ctx : MeasurabilityBase.{u}}
    (B : MeasurableCone Ctx) (X Y : Ctx.Obj) :
    (pathUnflattenHom B X Y :
        MeasurablePath B (Ctx.prod X Y) → MeasurablePath (pathMeasurableCone Ctx Y B) X) =
      fun γ ↦
        { toFun := fun r ↦ γ.precomp (fun s ↦ (Ctx.prodEquiv X Y).symm (r, s))
            ((Ctx.prodEquiv X Y).symm.measurable.comp (measurable_const.prodMk measurable_id))
          isMeasurablePath' := isMeasurablePath_unflatten B X Y γ } := by
  rfl

/-- Evaluation of `MeasureTheory.pathUnflattenHom`. -/
@[simp]
theorem pathUnflattenHom_apply {Ctx : MeasurabilityBase.{u}}
    (B : MeasurableCone Ctx) (X Y : Ctx.Obj)
    (γ : pathMeasurableCone Ctx (Ctx.prod X Y) B) (r : Ctx.Carrier X) (s : Ctx.Carrier Y) :
    DFunLike.coe (F := MeasurablePath B Y)
        (DFunLike.coe (F := MeasurablePath (pathMeasurableCone Ctx Y B) X)
          (pathUnflattenHom B X Y γ) r) s =
      DFunLike.coe (F := MeasurablePath B (Ctx.prod X Y))
        γ ((Ctx.prodEquiv X Y).symm (r, s)) := by
  rfl

/-- Flattening isomorphism `Cpathm X (Cpathm Y B) ≅ Cpathm (X × Y) B` in `MeasurableCone Ctx`. -/
@[expose]
noncomputable def pathFlattenIso {Ctx : MeasurabilityBase.{u}}
    (B : MeasurableCone Ctx) (X Y : Ctx.Obj) :
    pathMeasurableCone Ctx X (pathMeasurableCone Ctx Y B) ≅
      pathMeasurableCone Ctx (Ctx.prod X Y) B where
  hom := pathFlattenHom B X Y
  inv := pathUnflattenHom B X Y
  hom_inv_id := by
    refine MeasurableCone.hom_ext fun η ↦ ?_
    rw [MeasurableCone.comp_coe_apply, MeasurableCone.id_coe_apply]
    refine MeasurablePath.ext fun r ↦ MeasurablePath.ext fun s ↦ ?_
    rw [pathUnflattenHom_apply, pathFlattenHom_apply, (Ctx.prodEquiv X Y).apply_symm_apply]
  inv_hom_id := by
    refine MeasurableCone.hom_ext fun γ ↦ ?_
    rw [MeasurableCone.comp_coe_apply, MeasurableCone.id_coe_apply]
    refine MeasurablePath.ext fun t ↦ ?_
    rw [pathFlattenHom_apply, pathUnflattenHom_apply, (Ctx.prodEquiv X Y).symm_apply_apply]

/-- Unfolding identity for `MeasureTheory.pathFlattenIso`. -/
theorem pathFlattenIso_def {Ctx : MeasurabilityBase.{u}}
    (B : MeasurableCone Ctx) (X Y : Ctx.Obj) :
    (pathFlattenIso B X Y).hom = pathFlattenHom B X Y ∧
      (pathFlattenIso B X Y).inv = pathUnflattenHom B X Y :=
  ⟨rfl, rfl⟩

/-- The forward morphism of `MeasureTheory.pathFlattenIso` is `MeasureTheory.pathFlattenHom`. -/
@[simp]
theorem pathFlattenIso_hom {Ctx : MeasurabilityBase.{u}}
    (B : MeasurableCone Ctx) (X Y : Ctx.Obj) :
    (pathFlattenIso B X Y).hom = pathFlattenHom B X Y := by
  rfl

/-- The inverse morphism of `MeasureTheory.pathFlattenIso` is `MeasureTheory.pathUnflattenHom`. -/
@[simp]
theorem pathFlattenIso_inv {Ctx : MeasurabilityBase.{u}}
    (B : MeasurableCone Ctx) (X Y : Ctx.Obj) :
    (pathFlattenIso B X Y).inv = pathUnflattenHom B X Y := by
  rfl

/-- Swap the two components of a binary product object in a measurability context. -/
def prodSwap {Ctx : MeasurabilityBase.{u}} (X Y : Ctx.Obj) :
    Ctx.Carrier (Ctx.prod Y X) → Ctx.Carrier (Ctx.prod X Y) :=
  fun t ↦ (Ctx.prodEquiv X Y).symm ((Ctx.prodEquiv Y X t).2, (Ctx.prodEquiv Y X t).1)

/-- Unfolding identity for `MeasureTheory.prodSwap`. -/
theorem prodSwap_def {Ctx : MeasurabilityBase.{u}} (X Y : Ctx.Obj) :
    prodSwap X Y =
      fun t ↦ (Ctx.prodEquiv X Y).symm ((Ctx.prodEquiv Y X t).2, (Ctx.prodEquiv Y X t).1) := by
  rfl

/-- Evaluation of `MeasureTheory.prodSwap`. -/
@[simp]
theorem prodSwap_apply {Ctx : MeasurabilityBase.{u}} (X Y : Ctx.Obj)
    (t : Ctx.Carrier (Ctx.prod Y X)) :
    prodSwap X Y t =
      (Ctx.prodEquiv X Y).symm ((Ctx.prodEquiv Y X t).2, (Ctx.prodEquiv Y X t).1) := by
  rfl

/-- `MeasureTheory.prodSwap` is measurable. -/
theorem measurable_prodSwap {Ctx : MeasurabilityBase.{u}} (X Y : Ctx.Obj) :
    Measurable (prodSwap X Y) :=
  (Ctx.prodEquiv X Y).symm.measurable.comp
    ((measurable_snd.comp (Ctx.prodEquiv Y X).measurable).prodMk
      (measurable_fst.comp (Ctx.prodEquiv Y X).measurable))

/-- Fubini-style swapping isomorphism `Cpathm X (Cpathm Y B) ≅ Cpathm Y (Cpathm X B)` in
`MeasurableCone Ctx`. -/
@[expose]
noncomputable def pathSwapIso {Ctx : MeasurabilityBase.{u}}
    (B : MeasurableCone Ctx) (X Y : Ctx.Obj) :
    pathMeasurableCone Ctx X (pathMeasurableCone Ctx Y B) ≅
      pathMeasurableCone Ctx Y (pathMeasurableCone Ctx X B) where
  hom :=
    (pathFlattenIso B Y X).inv.comp
      ((pathPrecompHom B (prodSwap X Y) (measurable_prodSwap X Y)).comp
        (pathFlattenIso B X Y).hom)
  inv :=
    (pathFlattenIso B X Y).inv.comp
      ((pathPrecompHom B (prodSwap Y X) (measurable_prodSwap Y X)).comp
        (pathFlattenIso B Y X).hom)
  hom_inv_id := by
    refine MeasurableCone.hom_ext fun η ↦ ?_
    rw [MeasurableCone.comp_coe_apply, MeasurableCone.id_coe_apply]
    refine MeasurablePath.ext fun r ↦ MeasurablePath.ext fun s ↦ ?_
    simp_rw [MeasurableConeHom.comp_apply, pathFlattenIso_hom, pathFlattenIso_inv]
    rw [pathUnflattenHom_apply, pathPrecompHom_apply, prodSwap_apply,
      (Ctx.prodEquiv X Y).apply_symm_apply, pathFlattenHom_apply,
      (Ctx.prodEquiv Y X).apply_symm_apply, pathUnflattenHom_apply,
      pathPrecompHom_apply, prodSwap_apply, (Ctx.prodEquiv Y X).apply_symm_apply,
      pathFlattenHom_apply, (Ctx.prodEquiv X Y).apply_symm_apply]
  inv_hom_id := by
    refine MeasurableCone.hom_ext fun η ↦ ?_
    rw [MeasurableCone.comp_coe_apply, MeasurableCone.id_coe_apply]
    refine MeasurablePath.ext fun s ↦ MeasurablePath.ext fun r ↦ ?_
    simp_rw [MeasurableConeHom.comp_apply, pathFlattenIso_hom, pathFlattenIso_inv]
    rw [pathUnflattenHom_apply, pathPrecompHom_apply, prodSwap_apply,
      (Ctx.prodEquiv Y X).apply_symm_apply, pathFlattenHom_apply,
      (Ctx.prodEquiv X Y).apply_symm_apply, pathUnflattenHom_apply,
      pathPrecompHom_apply, prodSwap_apply, (Ctx.prodEquiv X Y).apply_symm_apply,
      pathFlattenHom_apply, (Ctx.prodEquiv Y X).apply_symm_apply]

/-- Unfolding identity for `MeasureTheory.pathSwapIso`. -/
theorem pathSwapIso_def {Ctx : MeasurabilityBase.{u}}
    (B : MeasurableCone Ctx) (X Y : Ctx.Obj) :
    (pathSwapIso B X Y).hom =
        (pathFlattenIso B Y X).inv.comp
          ((pathPrecompHom B (prodSwap X Y) (measurable_prodSwap X Y)).comp
            (pathFlattenIso B X Y).hom) ∧
      (pathSwapIso B X Y).inv =
        (pathFlattenIso B X Y).inv.comp
          ((pathPrecompHom B (prodSwap Y X) (measurable_prodSwap Y X)).comp
            (pathFlattenIso B Y X).hom) :=
  ⟨rfl, rfl⟩

/-- Evaluation of `(pathSwapIso B X Y).hom`. -/
@[simp]
theorem pathSwapIso_hom_apply {Ctx : MeasurabilityBase.{u}}
    (B : MeasurableCone Ctx) (X Y : Ctx.Obj)
    (η : pathMeasurableCone Ctx X (pathMeasurableCone Ctx Y B))
    (s : Ctx.Carrier Y) (r : Ctx.Carrier X) :
    DFunLike.coe (F := MeasurablePath B X)
        (DFunLike.coe (F := MeasurablePath (pathMeasurableCone Ctx X B) Y)
          (DFunLike.coe (F := MeasurableConeHom
            (pathMeasurableCone Ctx X (pathMeasurableCone Ctx Y B))
            (pathMeasurableCone Ctx Y (pathMeasurableCone Ctx X B)))
            (pathSwapIso B X Y).hom η) s) r =
      DFunLike.coe (F := MeasurablePath B Y)
        (DFunLike.coe (F := MeasurablePath (pathMeasurableCone Ctx Y B) X) η r) s := by
  dsimp only [pathSwapIso]
  rw [MeasurableConeHom.comp_apply, MeasurableConeHom.comp_apply,
    pathFlattenIso_hom, pathFlattenIso_inv,
    pathUnflattenHom_apply, pathPrecompHom_apply, prodSwap_apply,
    (Ctx.prodEquiv Y X).apply_symm_apply, pathFlattenHom_apply,
    (Ctx.prodEquiv X Y).apply_symm_apply]

/-- Evaluation of `(pathSwapIso B X Y).inv`. -/
@[simp]
theorem pathSwapIso_inv_apply {Ctx : MeasurabilityBase.{u}}
    (B : MeasurableCone Ctx) (X Y : Ctx.Obj)
    (η : pathMeasurableCone Ctx Y (pathMeasurableCone Ctx X B))
    (r : Ctx.Carrier X) (s : Ctx.Carrier Y) :
    DFunLike.coe (F := MeasurablePath B Y)
        (DFunLike.coe (F := MeasurablePath (pathMeasurableCone Ctx Y B) X)
          (DFunLike.coe (F := MeasurableConeHom
            (pathMeasurableCone Ctx Y (pathMeasurableCone Ctx X B))
            (pathMeasurableCone Ctx X (pathMeasurableCone Ctx Y B)))
            (pathSwapIso B X Y).inv η) r) s =
      DFunLike.coe (F := MeasurablePath B X)
        (DFunLike.coe (F := MeasurablePath (pathMeasurableCone Ctx X B) Y) η s) r := by
  dsimp only [pathSwapIso]
  rw [MeasurableConeHom.comp_apply, MeasurableConeHom.comp_apply,
    pathFlattenIso_hom, pathFlattenIso_inv,
    pathUnflattenHom_apply, pathPrecompHom_apply, prodSwap_apply,
    (Ctx.prodEquiv X Y).apply_symm_apply, pathFlattenHom_apply,
    (Ctx.prodEquiv Y X).apply_symm_apply]

/-! ### 4. Bijection Criterion for Isomorphisms in `MeasurableCone` -/

private theorem isOmegaContinuous_of_add_bijective {P Q : Type*}
    [Order.PositiveCone P] [Order.PositiveCone Q]
    (f : P → Q) (hf_bij : Function.Bijective f)
    (hf_add : ∀ x y : P, f (x + y) = f x + f y) :
    Order.IsOmegaContinuous f := by
  have hf_mono : Monotone f := by
    intro x y hxy
    rw [Order.Precone.le_iff_exists_add] at hxy
    rcases hxy with ⟨z, rfl⟩
    rw [hf_add]
    exact Order.Precone.le_add_right (f x) (f z)
  have hf_reflect : ∀ x y : P, f x ≤ f y → x ≤ y := by
    intro x y hxy
    rw [Order.Precone.le_iff_exists_add] at hxy
    rcases hxy with ⟨w, hw⟩
    rcases hf_bij.2 w with ⟨z, rfl⟩
    rw [← hf_add] at hw
    rw [hf_bij.1 hw]
    exact Order.Precone.le_add_right x z
  rw [Order.isOmegaContinuous_cone_iff]
  refine ⟨hf_mono, fun u _ _ s hs ↦ ⟨?_, ?_⟩⟩
  · rintro _ ⟨n, rfl⟩
    exact hf_mono (hs.1 ⟨n, rfl⟩)
  · intro y hy
    rcases hf_bij.2 y with ⟨z, rfl⟩
    have hz : ∀ n, u n ≤ z := fun n ↦ hf_reflect (u n) z (hy ⟨n, rfl⟩)
    exact hf_mono (hs.2 (by rintro _ ⟨n, rfl⟩; exact hz n))

/-- Construct an isomorphism `B ≅ C` in `MeasurableCone Ctx` from a bijection `e : B ≃ C`
preserving addition, `ℝ≥0`-scalar multiplication, cone norm, and measurable paths. -/
def MeasurableCone.isoOfBijection {Ctx : MeasurabilityBase.{u}}
    (B C : MeasurableCone Ctx) (e : B ≃ C)
    (hadd : ∀ x y : B, e (x + y) = e x + e y)
    (hsmul : ∀ (a : ℝ≥0) (x : B), e (a • x) = a • e x)
    (hnorm : ∀ x : B, coneNorm (e x) = coneNorm x)
    (hpath : ∀ (X : Ctx.Obj) (γ : Ctx.Carrier X → B),
      IsMeasurablePath B X γ ↔ IsMeasurablePath C X (e ∘ γ)) :
    B ≅ C where
  hom :=
    { toFun := e
      map_add' := hadd
      map_smul' := hsmul
      omegaContinuous' := isOmegaContinuous_of_add_bijective e e.bijective hadd
      coneNorm_le' := fun x ↦ (hnorm x).le
      map_measurablePath' := fun X γ hγ ↦ (hpath X γ).mp hγ }
  inv :=
    { toFun := e.symm
      map_add' := fun u v ↦ e.injective (by simp [hadd])
      map_smul' := fun a u ↦ e.injective (by simp [hsmul])
      omegaContinuous' :=
        isOmegaContinuous_of_add_bijective e.symm e.symm.bijective
          (fun u v ↦ e.injective (by simp [hadd]))
      coneNorm_le' := fun u ↦ by
        have hu : coneNorm (e (e.symm u)) = coneNorm (e.symm u) := hnorm (e.symm u)
        rw [e.apply_symm_apply] at hu
        exact hu.symm.le
      map_measurablePath' := fun X δ hδ ↦ by
        refine (hpath X (e.symm ∘ δ)).mpr ?_
        have hcomp : e ∘ (e.symm ∘ δ) = δ := funext fun r ↦ e.apply_symm_apply (δ r)
        rwa [hcomp] }
  hom_inv_id := MeasurableCone.hom_ext fun x ↦ e.symm_apply_apply x
  inv_hom_id := MeasurableCone.hom_ext fun y ↦ e.apply_symm_apply y

/-- Unfolding identity for `MeasureTheory.MeasurableCone.isoOfBijection`. -/
theorem MeasurableCone.isoOfBijection_def {Ctx : MeasurabilityBase.{u}}
    (B C : MeasurableCone Ctx) (e : B ≃ C)
    (hadd : ∀ x y : B, e (x + y) = e x + e y)
    (hsmul : ∀ (a : ℝ≥0) (x : B), e (a • x) = a • e x)
    (hnorm : ∀ x : B, coneNorm (e x) = coneNorm x)
    (hpath : ∀ (X : Ctx.Obj) (γ : Ctx.Carrier X → B),
      IsMeasurablePath B X γ ↔ IsMeasurablePath C X (e ∘ γ)) :
    DFunLike.coe (F := MeasurableConeHom B C)
        (MeasurableCone.isoOfBijection B C e hadd hsmul hnorm hpath).hom = e ∧
      DFunLike.coe (F := MeasurableConeHom C B)
        (MeasurableCone.isoOfBijection B C e hadd hsmul hnorm hpath).inv = e.symm :=
  ⟨rfl, rfl⟩

/-- Evaluation of `(MeasurableCone.isoOfBijection B C e hadd hsmul hnorm hpath).hom`. -/
@[simp]
theorem MeasurableCone.isoOfBijection_hom_apply {Ctx : MeasurabilityBase.{u}}
    (B C : MeasurableCone Ctx) (e : B ≃ C)
    (hadd : ∀ x y : B, e (x + y) = e x + e y)
    (hsmul : ∀ (a : ℝ≥0) (x : B), e (a • x) = a • e x)
    (hnorm : ∀ x : B, coneNorm (e x) = coneNorm x)
    (hpath : ∀ (X : Ctx.Obj) (γ : Ctx.Carrier X → B),
      IsMeasurablePath B X γ ↔ IsMeasurablePath C X (e ∘ γ))
    (x : B) :
    DFunLike.coe (F := MeasurableConeHom B C)
      (MeasurableCone.isoOfBijection B C e hadd hsmul hnorm hpath).hom x = e x := by
  rfl

/-- Evaluation of `(MeasurableCone.isoOfBijection B C e hadd hsmul hnorm hpath).inv`. -/
@[simp]
theorem MeasurableCone.isoOfBijection_inv_apply {Ctx : MeasurabilityBase.{u}}
    (B C : MeasurableCone Ctx) (e : B ≃ C)
    (hadd : ∀ x y : B, e (x + y) = e x + e y)
    (hsmul : ∀ (a : ℝ≥0) (x : B), e (a • x) = a • e x)
    (hnorm : ∀ x : B, coneNorm (e x) = coneNorm x)
    (hpath : ∀ (X : Ctx.Obj) (γ : Ctx.Carrier X → B),
      IsMeasurablePath B X γ ↔ IsMeasurablePath C X (e ∘ γ))
    (y : C) :
    DFunLike.coe (F := MeasurableConeHom C B)
      (MeasurableCone.isoOfBijection B C e hadd hsmul hnorm hpath).inv y = e.symm y := by
  rfl

/-! ### 5. Non-Vacuity Witness -/

/-- Non-vacuity witness: the constant path at `ULiftCone.up 1` in
`pathMeasurableCone Ctx X (unitMeasurableCone Ctx)` is nonzero, has cone norm `1`, and is
detected by an arity-zero path test evaluating to `1`. -/
theorem pathMeasurableCone_unit_ne_zero (Ctx : MeasurabilityBase.{u}) (X : Ctx.Obj) :
    (MeasurablePath.const (unitMeasurableCone Ctx) X (Order.ULiftCone.up.{u} (1 : ℝ≥0)) :
        pathMeasurableCone Ctx X (unitMeasurableCone Ctx)) ≠ 0 ∧
      coneNorm
        (MeasurablePath.const (unitMeasurableCone Ctx) X (Order.ULiftCone.up.{u} (1 : ℝ≥0)) :
          pathMeasurableCone Ctx X (unitMeasurableCone Ctx)) = 1 ∧
      ∃ t ∈ (pathMeasurableCone Ctx X (unitMeasurableCone Ctx)).ms.tests Ctx.zero,
        t default
          (MeasurablePath.const (unitMeasurableCone Ctx) X (Order.ULiftCone.up.{u} (1 : ℝ≥0))) =
          1 := by
  obtain ⟨r₀⟩ := Ctx.nonempty X
  let x0 : unitMeasurableCone Ctx := Order.ULiftCone.up.{u} (1 : ℝ≥0)
  let γ0 : MeasurablePath (unitMeasurableCone Ctx) X :=
    MeasurablePath.const (unitMeasurableCone Ctx) X x0
  have hnorm :
      coneNorm
        (MeasurablePath.const (unitMeasurableCone Ctx) X (Order.ULiftCone.up.{u} (1 : ℝ≥0)) :
          pathMeasurableCone Ctx X (unitMeasurableCone Ctx)) = 1 := by
    change γ0.pathNorm = 1
    dsimp only [γ0]
    rw [MeasurablePath.pathNorm_const]
    rfl
  refine ⟨?_, hnorm, ?_⟩
  · intro h0
    have h1 :
        coneNorm
          (MeasurablePath.const (unitMeasurableCone Ctx) X (Order.ULiftCone.up.{u} (1 : ℝ≥0)) :
            pathMeasurableCone Ctx X (unitMeasurableCone Ctx)) = 0 := by
      rw [h0, Order.coneNorm_zero]
    rw [hnorm] at h1
    exact one_ne_zero h1
  · rcases (unitMeasurableCone_one_ne_zero Ctx).2 with ⟨m, hm, hm1⟩
    refine ⟨pathTest (fun _ ↦ r₀) measurable_const m hm,
      ⟨fun _ ↦ r₀, measurable_const, m, hm, rfl⟩, ?_⟩
    change pathTest (fun _ ↦ r₀) measurable_const m hm default γ0 = 1
    dsimp only [γ0]
    rw [pathTest_apply, MeasurablePath.const_apply]
    exact hm1

end MeasureTheory
