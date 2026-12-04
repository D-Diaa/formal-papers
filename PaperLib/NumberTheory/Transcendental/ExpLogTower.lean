/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.FieldTheory.SeparableClosure

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Algebraic.Cardinality
import PaperLib.FieldTheory.IsAlgClosed.Basic.Characterization
import PaperLib.FieldTheory.IsAlgClosed.Basic.Closure

/-!
# Exponential–Logarithmic Towers over the Complex Numbers

This module constructs and develops the basic structural theory of exponential–logarithmic
algebraically closed subfields of `ℂ` generated over `ℚ` by iterating the scaled exponential map
`x ↦ exp (x * lam)` and its multi-valued logarithmic inverse together with relative algebraic
closure in `ℂ`, generalizing the classical elementary number tower of Ritt (1948) and Chow (1999).
All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Given `lam : ℂ`, we define the ascending tower `expLogStage lam : ℕ → IntermediateField ℚ ℂ` by
setting `expLogStage lam 0 = ⊥` and letting `expLogStage lam (n + 1)` be the relative algebraic
closure in `ℂ` of the field generated over `ℚ` by `expLogStage lam n`, the image of
`expLogStage lam n` under `x ↦ exp (x * lam)`, and all `w : ℂ` with
`exp (w * lam) ∈ expLogStage lam n`. Its union `expLogFieldOfLog lam := ⨆ n, expLogStage lam n`
is the smallest algebraically closed subfield of `ℂ` closed under `x ↦ exp (x * lam)` and all its
preimages, and is independent of the choice of logarithm `lam` of `b ≠ 0, 1`.

## Main definitions

- `PaperLib.Complex.logBranchSet`: preimage of `S : Set ℂ` under `w ↦ Complex.exp (w * lam)`.
- `PaperLib.Complex.expLogStage`: finite stages of the exponential–logarithmic tower over `ℚ`.
- `PaperLib.Complex.expLogFieldOfLog`: limit exponential–logarithmic field `⨆ n, expLogStage lam n`.
- `PaperLib.Complex.expLogField`: base-indexed variant `expLogFieldOfLog (Complex.log b)`.

## Main results

- `PaperLib.Complex.expLogStage_mono`, `PaperLib.Complex.mem_expLogFieldOfLog_iff_exists`:
  monotonicity of finite stages and directed-union membership characterization.
- `PaperLib.Complex.instIsAlgClosedExpLogStageSucc`,
  `PaperLib.Complex.instIsAlgClosedExpLogFieldOfLog`, `PaperLib.Complex.instIsAlgClosedExpLogField`:
  algebraic closedness of every positive stage and of the limit fields.
- `PaperLib.Complex.isAlgebraic_rat_mem_expLogStage_one`,
  `PaperLib.Complex.isAlgebraic_rat_mem_expLogFieldOfLog`: containment of algebraic numbers.
- `PaperLib.Complex.exp_mul_mem_expLogFieldOfLog_iff`,
  `PaperLib.Complex.exp_mul_mem_expLogField_iff`: closure under `x ↦ exp (x * lam)` and preimages.
- `PaperLib.Complex.expLogFieldOfLog_le_of_isAlgClosed`,
  `PaperLib.Complex.expLogFieldOfLog_eq_sInf`: minimality of `expLogFieldOfLog lam`.
- `PaperLib.Complex.two_pi_I_div_mem_expLogFieldOfLog`,
  `PaperLib.Complex.expLogFieldOfLog_eq_of_exp_eq`,
  `PaperLib.Complex.expLogField_eq_expLogFieldOfLog_of_exp_eq`: branch independence for `b ≠ 0, 1`.
- `PaperLib.Complex.algebraicClosure_adjoin_eq`,
  `PaperLib.Complex.expLogStage_succ_eq_adjoin_images`: simplified stage characterization.
- `PaperLib.Complex.countable_expLogStage`, `PaperLib.Complex.countable_coe_expLogFieldOfLog`,
  `PaperLib.Complex.countable_expLogFieldOfLog`: countability when `lam ≠ 0`.

## References

* J. F. Ritt, *Integration in Finite Terms* (1948), Columbia University Press.
* A. Baker, *Linear forms in the logarithms of algebraic numbers* (1966), Mathematika,
  doi:10.1112/s0025579300003971.
* A. Baker, *Transcendental Number Theory* (1975), Cambridge University Press,
  doi:10.1017/cbo9780511565977.
* T. Y. Chow, *What Is a Closed-Form Number?* (1999), Amer. Math. Monthly 106(5), 440–448,
  doi:10.1080/00029890.1999.12005066.
* M. Waldschmidt, *Diophantine Approximation on Linear Algebraic Groups* (2000), Springer,
  doi:10.1007/978-3-662-11569-5.
* B. Zilber, *Pseudo-exponentiation on algebraically closed fields of characteristic zero* (2004),
  Ann. Pure Appl. Logic, doi:10.1016/j.apal.2004.07.001.

## Tags

exponential-logarithmic tower, elementary numbers, algebraic closure, transcendence
-/

public section

open Cardinal IntermediateField

namespace PaperLib.Complex

/-! ### 1. Multi-valued logarithm branch sets -/

/-- For a complex scaling factor `lam : ℂ` and a set `S : Set ℂ`, `logBranchSet lam S` is the
preimage of `S` under `w ↦ Complex.exp (w * lam)`. -/
def logBranchSet (lam : ℂ) (S : Set ℂ) : Set ℂ :=
  {w : ℂ | Complex.exp (w * lam) ∈ S}

/-- Definitional expansion of `PaperLib.Complex.logBranchSet`. -/
theorem logBranchSet_def (lam : ℂ) (S : Set ℂ) :
    logBranchSet lam S = {w : ℂ | Complex.exp (w * lam) ∈ S} :=
  Eq.refl _

/-- Membership characterization for `PaperLib.Complex.logBranchSet`. -/
@[simp, grind =]
theorem mem_logBranchSet_iff {lam : ℂ} {S : Set ℂ} {w : ℂ} :
    w ∈ logBranchSet lam S ↔ Complex.exp (w * lam) ∈ S :=
  Iff.rfl

/-- Monotonicity of `PaperLib.Complex.logBranchSet` in the target set `S`. -/
@[gcongr]
theorem logBranchSet_mono {lam : ℂ} {S T : Set ℂ} (hST : S ⊆ T) :
    logBranchSet lam S ⊆ logBranchSet lam T :=
  fun _ hw ↦ hST hw

/-! ### 2. Finite stages and the limit exponential–logarithmic field -/

/-- The `n`-th stage of the exponential–logarithmic tower over `ℚ` in `ℂ` associated with
`lam : ℂ`. Stage `0` is `⊥` (i.e. `ℚ`), and stage `n + 1` is the relative algebraic closure in `ℂ`
of the field generated over `ℚ` by stage `n`, its image under `x ↦ Complex.exp (x * lam)`, and all
preimages of stage `n` under `w ↦ Complex.exp (w * lam)`. -/
noncomputable def expLogStage (lam : ℂ) : ℕ → IntermediateField ℚ ℂ
  | 0 => ⊥
  | n + 1 =>
      (algebraicClosure
        (IntermediateField.adjoin ℚ
          ((expLogStage lam n : Set ℂ) ∪
            (fun x ↦ Complex.exp (x * lam)) '' (expLogStage lam n : Set ℂ) ∪
            logBranchSet lam (expLogStage lam n : Set ℂ))) ℂ).restrictScalars ℚ

/-- Stage `0` of `PaperLib.Complex.expLogStage` is `⊥`. -/
@[simp, grind =]
theorem expLogStage_zero (lam : ℂ) : expLogStage lam 0 = ⊥ :=
  Eq.refl _

/-- Recursive description of `PaperLib.Complex.expLogStage lam (n + 1)`. -/
theorem expLogStage_succ (lam : ℂ) (n : ℕ) :
    expLogStage lam (n + 1) =
      (algebraicClosure
        (IntermediateField.adjoin ℚ
          ((expLogStage lam n : Set ℂ) ∪
            (fun x ↦ Complex.exp (x * lam)) '' (expLogStage lam n : Set ℂ) ∪
            logBranchSet lam (expLogStage lam n : Set ℂ))) ℂ).restrictScalars ℚ :=
  Eq.refl _

/-- The limit exponential–logarithmic field associated with a logarithm value `lam : ℂ`, defined as
the supremum of all stages `PaperLib.Complex.expLogStage lam n`. -/
noncomputable def expLogFieldOfLog (lam : ℂ) : IntermediateField ℚ ℂ :=
  ⨆ n : ℕ, expLogStage lam n

/-- Definitional expansion of `PaperLib.Complex.expLogFieldOfLog`. -/
theorem expLogFieldOfLog_def (lam : ℂ) :
    expLogFieldOfLog lam = ⨆ n : ℕ, expLogStage lam n :=
  Eq.refl _

/-- The exponential–logarithmic field associated with a base `b : ℂ`, defined via the principal
complex logarithm `Complex.log b`. For `b ≠ 0, 1`, this is independent of the chosen branch of
logarithm (`PaperLib.Complex.expLogField_eq_expLogFieldOfLog_of_exp_eq`). -/
noncomputable def expLogField (b : ℂ) : IntermediateField ℚ ℂ :=
  expLogFieldOfLog (Complex.log b)

/-- Definitional expansion of `PaperLib.Complex.expLogField`. -/
theorem expLogField_def (b : ℂ) : expLogField b = expLogFieldOfLog (Complex.log b) :=
  Eq.refl _

private def restrictScalarsRingEquiv {K : IntermediateField ℚ ℂ} (L : IntermediateField K ℂ) :
    L ≃+* L.restrictScalars ℚ where
  toFun x := ⟨x.1, x.2⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

private lemma le_restrictScalars_algebraicClosure (K : IntermediateField ℚ ℂ) :
    K ≤ (algebraicClosure K ℂ).restrictScalars ℚ := fun x hx ↦
  mem_algebraicClosure_iff.mpr (isAlgebraic_algebraMap (R := K) (A := ℂ) ⟨x, hx⟩)

private lemma restrictScalars_algebraicClosure_mono {K L : IntermediateField ℚ ℂ} (hKL : K ≤ L) :
    (algebraicClosure K ℂ).restrictScalars ℚ ≤ (algebraicClosure L ℂ).restrictScalars ℚ := by
  intro x hx
  have hK : IsAlgebraic K x := mem_algebraicClosure_iff.mp hx
  let _ : Algebra K L := (IntermediateField.inclusion hKL).toAlgebra
  have : IsScalarTower K L ℂ := .of_algebraMap_eq' rfl
  exact mem_algebraicClosure_iff.mpr (IsAlgebraic.tower_top L hK)

private lemma expLogStage_le_succ (lam : ℂ) (n : ℕ) :
    expLogStage lam n ≤ expLogStage lam (n + 1) := by
  have hsub : (expLogStage lam n : Set ℂ) ⊆
      (IntermediateField.adjoin ℚ
        ((expLogStage lam n : Set ℂ) ∪
          (fun x ↦ Complex.exp (x * lam)) '' (expLogStage lam n : Set ℂ) ∪
          logBranchSet lam (expLogStage lam n : Set ℂ)) : Set ℂ) := by
    intro x hx
    exact IntermediateField.subset_adjoin ℚ _ (Or.inl (Or.inl hx))
  exact le_trans (fun x hx ↦ hsub hx) (le_restrictScalars_algebraicClosure _)

/-- The stages `PaperLib.Complex.expLogStage lam n` form an ascending chain of intermediate fields
of `ℂ / ℚ`. -/
theorem expLogStage_mono (lam : ℂ) : Monotone (expLogStage lam) :=
  monotone_nat_of_le_succ (expLogStage_le_succ lam)

/-- Every finite stage `PaperLib.Complex.expLogStage lam n` is contained in
`PaperLib.Complex.expLogFieldOfLog lam`. -/
theorem expLogStage_le_expLogFieldOfLog (lam : ℂ) (n : ℕ) :
    expLogStage lam n ≤ expLogFieldOfLog lam :=
  le_iSup (expLogStage lam) n

/-- An element of `ℂ` belongs to `PaperLib.Complex.expLogFieldOfLog lam` if and only if it belongs
to some finite stage `PaperLib.Complex.expLogStage lam n`. -/
theorem mem_expLogFieldOfLog_iff_exists {lam x : ℂ} :
    x ∈ expLogFieldOfLog lam ↔ ∃ n : ℕ, x ∈ expLogStage lam n := by
  have hdir : Directed (· ≤ ·) (expLogStage lam) := (expLogStage_mono lam).directed_le
  rw [expLogFieldOfLog_def, ← SetLike.mem_coe, IntermediateField.coe_iSup_of_directed hdir,
    Set.mem_iUnion]
  rfl

/-! ### 3. Algebraic closedness and containment of algebraic numbers -/

/-- Every positive stage `PaperLib.Complex.expLogStage lam (n + 1)` is algebraically closed. -/
instance instIsAlgClosedExpLogStageSucc (lam : ℂ) (n : ℕ) :
    IsAlgClosed (expLogStage lam (n + 1)) := by
  let K : IntermediateField ℚ ℂ :=
    IntermediateField.adjoin ℚ
      ((expLogStage lam n : Set ℂ) ∪
        (fun x ↦ Complex.exp (x * lam)) '' (expLogStage lam n : Set ℂ) ∪
        logBranchSet lam (expLogStage lam n : Set ℂ))
  have : IsAlgClosed (algebraicClosure K ℂ) := (algebraicClosure.isAlgClosure K ℂ).isAlgClosed
  exact (restrictScalarsRingEquiv (algebraicClosure K ℂ)).isAlgClosed

/-- The limit field `PaperLib.Complex.expLogFieldOfLog lam` is algebraically closed. -/
instance instIsAlgClosedExpLogFieldOfLog (lam : ℂ) :
    IsAlgClosed (expLogFieldOfLog lam) := by
  have heq : (⨆ n : ℕ, expLogStage lam (n + 1)) = expLogFieldOfLog lam := by
    refine le_antisymm
      (iSup_le fun n ↦ expLogStage_le_expLogFieldOfLog lam (n + 1))
      (iSup_le fun n ↦
        (expLogStage_le_succ lam n).trans (le_iSup (fun m ↦ expLogStage lam (m + 1)) n))
  have hdir : Directed (· ≤ ·) (fun n : ℕ ↦ expLogStage lam (n + 1)) :=
    ((expLogStage_mono lam).comp (fun _ _ h ↦ Nat.succ_le_succ h)).directed_le
  have : IsAlgClosed (⨆ n : ℕ, expLogStage lam (n + 1) : IntermediateField ℚ ℂ) :=
    IsAlgClosed.intermediateField_iSup_directed hdir
  exact (IntermediateField.equivOfEq heq).isAlgClosed

/-- The base-indexed exponential–logarithmic field `PaperLib.Complex.expLogField b` is
algebraically closed. -/
instance instIsAlgClosedExpLogField (b : ℂ) : IsAlgClosed (expLogField b) :=
  instIsAlgClosedExpLogFieldOfLog (Complex.log b)

/-- Every complex number algebraic over `ℚ` lies in `PaperLib.Complex.expLogStage lam 1`. -/
theorem isAlgebraic_rat_mem_expLogStage_one (lam : ℂ) {x : ℂ} (hx : IsAlgebraic ℚ x) :
    x ∈ expLogStage lam 1 :=
  IntermediateField.algebraicClosure_le_of_isAlgClosed (expLogStage lam 1)
    (mem_algebraicClosure_iff.mpr hx)

/-- Every complex number algebraic over `ℚ` lies in `PaperLib.Complex.expLogFieldOfLog lam`. -/
theorem isAlgebraic_rat_mem_expLogFieldOfLog (lam : ℂ) {x : ℂ} (hx : IsAlgebraic ℚ x) :
    x ∈ expLogFieldOfLog lam :=
  expLogStage_le_expLogFieldOfLog lam 1 (isAlgebraic_rat_mem_expLogStage_one lam hx)

/-! ### 4. Exponential and logarithmic closure -/

/-- If `x` lies in stage `n`, then `Complex.exp (x * lam)` lies in stage `n + 1`. -/
theorem exp_mul_mem_expLogStage_succ {lam x : ℂ} {n : ℕ} (hx : x ∈ expLogStage lam n) :
    Complex.exp (x * lam) ∈ expLogStage lam (n + 1) := by
  have hadj : Complex.exp (x * lam) ∈
      IntermediateField.adjoin ℚ
        ((expLogStage lam n : Set ℂ) ∪
          (fun y ↦ Complex.exp (y * lam)) '' (expLogStage lam n : Set ℂ) ∪
          logBranchSet lam (expLogStage lam n : Set ℂ)) :=
    IntermediateField.subset_adjoin ℚ _ (Or.inl (Or.inr ⟨x, hx, rfl⟩))
  exact le_restrictScalars_algebraicClosure _ hadj

/-- If `Complex.exp (w * lam)` lies in stage `n`, then `w` lies in stage `n + 1`. -/
theorem mem_expLogStage_succ_of_exp_mul_mem {lam w : ℂ} {n : ℕ}
    (hw : Complex.exp (w * lam) ∈ expLogStage lam n) :
    w ∈ expLogStage lam (n + 1) := by
  have hadj : w ∈
      IntermediateField.adjoin ℚ
        ((expLogStage lam n : Set ℂ) ∪
          (fun y ↦ Complex.exp (y * lam)) '' (expLogStage lam n : Set ℂ) ∪
          logBranchSet lam (expLogStage lam n : Set ℂ)) :=
    IntermediateField.subset_adjoin ℚ _ (Or.inr hw)
  exact le_restrictScalars_algebraicClosure _ hadj

/-- `PaperLib.Complex.expLogFieldOfLog lam` is closed under both `x ↦ Complex.exp (x * lam)` and
all its preimages. -/
@[simp, grind =]
theorem exp_mul_mem_expLogFieldOfLog_iff {lam x : ℂ} :
    Complex.exp (x * lam) ∈ expLogFieldOfLog lam ↔ x ∈ expLogFieldOfLog lam := by
  constructor
  · intro hx
    obtain ⟨n, hn⟩ := mem_expLogFieldOfLog_iff_exists.mp hx
    exact expLogStage_le_expLogFieldOfLog lam (n + 1) (mem_expLogStage_succ_of_exp_mul_mem hn)
  · intro hx
    obtain ⟨n, hn⟩ := mem_expLogFieldOfLog_iff_exists.mp hx
    exact expLogStage_le_expLogFieldOfLog lam (n + 1) (exp_mul_mem_expLogStage_succ hn)

/-- `PaperLib.Complex.expLogField b` is closed under `x ↦ Complex.exp (x * Complex.log b)` and
all its preimages. -/
@[simp, grind =]
theorem exp_mul_mem_expLogField_iff {b x : ℂ} :
    Complex.exp (x * Complex.log b) ∈ expLogField b ↔ x ∈ expLogField b :=
  exp_mul_mem_expLogFieldOfLog_iff

/-! ### 5. Minimality -/

private lemma restrictScalars_algebraicClosure_le_of_isAlgClosed {K F : IntermediateField ℚ ℂ}
    [IsAlgClosed F] (hKF : K ≤ F) :
    (algebraicClosure K ℂ).restrictScalars ℚ ≤ F := by
  let F' : IntermediateField K ℂ := IntermediateField.extendScalars hKF
  have heq : F'.restrictScalars ℚ = F := IntermediateField.extendScalars_restrictScalars hKF
  let e : F ≃+* F' := (IntermediateField.equivOfEq heq.symm).toRingEquiv.trans
    (restrictScalarsRingEquiv F').symm
  have : IsAlgClosed F' := e.isAlgClosed
  intro x hx
  exact IntermediateField.algebraicClosure_le_of_isAlgClosed F' hx

/-- **Minimality of `PaperLib.Complex.expLogFieldOfLog`**: every algebraically closed intermediate
field `F` of `ℂ / ℚ` that is closed under `x ↦ Complex.exp (x * lam)` and all its preimages
contains `PaperLib.Complex.expLogFieldOfLog lam`. -/
theorem expLogFieldOfLog_le_of_isAlgClosed {lam : ℂ} (F : IntermediateField ℚ ℂ) [IsAlgClosed F]
    (hclosed : ∀ x : ℂ, x ∈ F ↔ Complex.exp (x * lam) ∈ F) :
    expLogFieldOfLog lam ≤ F := by
  have hstage : ∀ n : ℕ, expLogStage lam n ≤ F := by
    intro n
    induction n with
    | zero => exact bot_le
    | succ n ih =>
      rw [expLogStage_succ]
      refine restrictScalars_algebraicClosure_le_of_isAlgClosed ?_
      rw [IntermediateField.adjoin_le_iff]
      rintro x ((hx | ⟨y, hy, rfl⟩) | hx)
      · exact ih hx
      · exact (hclosed y).mp (ih hy)
      · exact (hclosed x).mpr (ih hx)
  exact iSup_le hstage

/-- `PaperLib.Complex.expLogFieldOfLog lam` is the infimum of all algebraically closed intermediate
fields of `ℂ / ℚ` closed under `x ↦ Complex.exp (x * lam)` and all its preimages. -/
theorem expLogFieldOfLog_eq_sInf (lam : ℂ) :
    expLogFieldOfLog lam =
      sInf {F : IntermediateField ℚ ℂ |
        IsAlgClosed F ∧ ∀ x : ℂ, x ∈ F ↔ Complex.exp (x * lam) ∈ F} := by
  refine le_antisymm ?_ ?_
  · refine le_sInf ?_
    rintro F ⟨hF, hclosed⟩
    have : IsAlgClosed F := hF
    exact expLogFieldOfLog_le_of_isAlgClosed F hclosed
  · exact sInf_le ⟨instIsAlgClosedExpLogFieldOfLog lam,
      fun _ ↦ exp_mul_mem_expLogFieldOfLog_iff.symm⟩

/-! ### 6. Branch independence -/

/-- When `lam ≠ 0`, the period `2 * π * I / lam` belongs to `PaperLib.Complex.expLogFieldOfLog lam`
(already at stage `1`). -/
theorem two_pi_I_div_mem_expLogFieldOfLog {lam : ℂ} (hlam : lam ≠ 0) :
    2 * (Real.pi : ℂ) * Complex.I / lam ∈ expLogFieldOfLog lam := by
  rw [← exp_mul_mem_expLogFieldOfLog_iff, div_mul_cancel₀ _ hlam, Complex.exp_two_pi_mul_I]
  exact (expLogFieldOfLog lam).one_mem

/-- **Branch independence**: if `Complex.exp lam₁ = Complex.exp lam₂ ≠ 1`, then
`PaperLib.Complex.expLogFieldOfLog lam₁ = PaperLib.Complex.expLogFieldOfLog lam₂`. -/
theorem expLogFieldOfLog_eq_of_exp_eq {lam₁ lam₂ : ℂ} (hexp : Complex.exp lam₁ = Complex.exp lam₂)
    (hne : Complex.exp lam₁ ≠ 1) :
    expLogFieldOfLog lam₁ = expLogFieldOfLog lam₂ := by
  have hle : ∀ {a b : ℂ}, Complex.exp a = Complex.exp b → Complex.exp a ≠ 1 →
      expLogFieldOfLog a ≤ expLogFieldOfLog b := by
    intro a b hab hane
    have hbne : b ≠ 0 := by
      intro hb0
      apply hane
      rw [hab, hb0, Complex.exp_zero]
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hab
    have hperiod : 2 * (Real.pi : ℂ) * Complex.I / b ∈ expLogFieldOfLog b :=
      two_pi_I_div_mem_expLogFieldOfLog hbne
    have hratio : a / b ∈ expLogFieldOfLog b := by
      have hdiv : a / b = 1 + (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I / b) := by
        field_simp [hbne]
        simpa [mul_assoc, mul_left_comm, mul_comm] using hk
      rw [hdiv]
      exact (expLogFieldOfLog b).add_mem (expLogFieldOfLog b).one_mem
        ((expLogFieldOfLog b).mul_mem ((expLogFieldOfLog b).intCast_mem k) hperiod)
    have ha_ne : a ≠ 0 := by
      intro ha0
      apply hane
      rw [ha0, Complex.exp_zero]
    have hratio_ne : a / b ≠ 0 := div_ne_zero ha_ne hbne
    refine expLogFieldOfLog_le_of_isAlgClosed (expLogFieldOfLog b) fun x ↦ ?_
    have hmul : x * a = (x * (a / b)) * b := by
      field_simp [hbne]
    rw [hmul, exp_mul_mem_expLogFieldOfLog_iff]
    constructor
    · intro hx
      exact (expLogFieldOfLog b).mul_mem hx hratio
    · intro hxa
      have hinv : x = (x * (a / b)) * (a / b)⁻¹ := by
        field_simp [hratio_ne]
      rw [hinv]
      exact (expLogFieldOfLog b).mul_mem hxa ((expLogFieldOfLog b).inv_mem hratio)
  exact le_antisymm (hle hexp hne) (hle hexp.symm (hexp ▸ hne))

/-- For any base `b ≠ 0, 1` and any logarithm `lam` of `b` (`Complex.exp lam = b`), the field
`PaperLib.Complex.expLogField b` coincides with `PaperLib.Complex.expLogFieldOfLog lam`. -/
theorem expLogField_eq_expLogFieldOfLog_of_exp_eq {b lam : ℂ} (hb0 : b ≠ 0) (hb1 : b ≠ 1)
    (hlam : Complex.exp lam = b) :
    expLogField b = expLogFieldOfLog lam := by
  rw [expLogField_def]
  exact expLogFieldOfLog_eq_of_exp_eq (by rw [Complex.exp_log hb0, hlam])
    (by rw [Complex.exp_log hb0]; exact hb1)

/-! ### 7. Simplified stage identity -/

private lemma restrictScalars_algebraicClosure_congr {K L : IntermediateField ℚ ℂ} (hKL : K = L) :
    (algebraicClosure K ℂ).restrictScalars ℚ = (algebraicClosure L ℂ).restrictScalars ℚ :=
  le_antisymm (restrictScalars_algebraicClosure_mono hKL.le)
    (restrictScalars_algebraicClosure_mono hKL.ge)

/-- Adjoining a set `A` to the relative algebraic closure of `K` in `ℂ` and taking the relative
algebraic closure again gives the same intermediate field as adjoining `A` directly to `K` and
taking the relative algebraic closure. -/
theorem algebraicClosure_adjoin_eq (K : IntermediateField ℚ ℂ) (A : Set ℂ) :
    (algebraicClosure
      (IntermediateField.adjoin ℚ
        (((algebraicClosure K ℂ).restrictScalars ℚ : Set ℂ) ∪ A)) ℂ).restrictScalars ℚ =
      (algebraicClosure (IntermediateField.adjoin ℚ ((K : Set ℂ) ∪ A)) ℂ).restrictScalars ℚ := by
  set L₁ : IntermediateField ℚ ℂ :=
    IntermediateField.adjoin ℚ (((algebraicClosure K ℂ).restrictScalars ℚ : Set ℂ) ∪ A)
  set L₂ : IntermediateField ℚ ℂ :=
    IntermediateField.adjoin ℚ ((K : Set ℂ) ∪ A)
  have hK_le_L₂ : K ≤ L₂ := fun x hx ↦ IntermediateField.subset_adjoin ℚ _ (Or.inl hx)
  have halgK_le : (algebraicClosure K ℂ).restrictScalars ℚ ≤
      (algebraicClosure L₂ ℂ).restrictScalars ℚ :=
    restrictScalars_algebraicClosure_mono hK_le_L₂
  have hL₁_le : L₁ ≤ (algebraicClosure L₂ ℂ).restrictScalars ℚ := by
    rw [IntermediateField.adjoin_le_iff]
    rintro x (hx | hx)
    · exact halgK_le hx
    · exact le_restrictScalars_algebraicClosure L₂
        (IntermediateField.subset_adjoin ℚ _ (Or.inr hx))
  have hL₂_le_L₁ : L₂ ≤ L₁ := by
    rw [IntermediateField.adjoin_le_iff]
    rintro x (hx | hx)
    · exact IntermediateField.subset_adjoin ℚ _
        (Or.inl (le_restrictScalars_algebraicClosure K hx))
    · exact IntermediateField.subset_adjoin ℚ _ (Or.inr hx)
  refine le_antisymm ?_ (restrictScalars_algebraicClosure_mono hL₂_le_L₁)
  have : IsAlgClosed ((algebraicClosure L₂ ℂ).restrictScalars ℚ) :=
    have : IsAlgClosed (algebraicClosure L₂ ℂ) := (algebraicClosure.isAlgClosure L₂ ℂ).isAlgClosed
    (restrictScalarsRingEquiv (algebraicClosure L₂ ℂ)).isAlgClosed
  exact restrictScalars_algebraicClosure_le_of_isAlgClosed hL₁_le

/-- **Simplified stage identity**: for every `n : ℕ`, `PaperLib.Complex.expLogStage lam (n + 1)`
equals the relative algebraic closure in `ℂ` of the field generated over `ℚ` solely by the
exponential images and logarithmic preimages of `PaperLib.Complex.expLogStage lam n`, without
explicitly repeating `PaperLib.Complex.expLogStage lam n` in the generating set. -/
theorem expLogStage_succ_eq_adjoin_images (lam : ℂ) (n : ℕ) :
    expLogStage lam (n + 1) =
      (algebraicClosure
        (IntermediateField.adjoin ℚ
          ((fun x ↦ Complex.exp (x * lam)) '' (expLogStage lam n : Set ℂ) ∪
            logBranchSet lam (expLogStage lam n : Set ℂ))) ℂ).restrictScalars ℚ := by
  let B : ℕ → Set ℂ := fun k ↦
    (fun x ↦ Complex.exp (x * lam)) '' (expLogStage lam k : Set ℂ) ∪
      logBranchSet lam (expLogStage lam k : Set ℂ)
  have hB_mono : ∀ k : ℕ, B k ⊆ B (k + 1) := by
    intro k x hx
    have hle := expLogStage_le_succ lam k
    rcases hx with ⟨y, hy, rfl⟩ | hx
    · exact Or.inl ⟨y, hle hy, rfl⟩
    · exact Or.inr (hle hx)
  induction n with
  | zero =>
    rw [expLogStage_succ, expLogStage_zero]
    refine restrictScalars_algebraicClosure_congr (le_antisymm ?_ ?_)
    · rw [IntermediateField.adjoin_le_iff]
      rintro x ((hx | hx) | hx)
      · exact (bot_le : (⊥ : IntermediateField ℚ ℂ) ≤ _) hx
      · exact IntermediateField.subset_adjoin ℚ _ (Or.inl hx)
      · exact IntermediateField.subset_adjoin ℚ _ (Or.inr hx)
    · rw [IntermediateField.adjoin_le_iff]
      rintro x (hx | hx)
      · exact IntermediateField.subset_adjoin ℚ _ (Or.inl (Or.inr hx))
      · exact IntermediateField.subset_adjoin ℚ _ (Or.inr hx)
  | succ k ih =>
    have hset :
        ((expLogStage lam (k + 1) : Set ℂ) ∪
          (fun x ↦ Complex.exp (x * lam)) '' (expLogStage lam (k + 1) : Set ℂ) ∪
          logBranchSet lam (expLogStage lam (k + 1) : Set ℂ)) =
          (((algebraicClosure
            (IntermediateField.adjoin ℚ (B k)) ℂ).restrictScalars ℚ : Set ℂ) ∪ B (k + 1)) :=
      (Set.union_assoc _ _ _).trans (congrArg (· ∪ B (k + 1)) (congrArg SetLike.coe ih))
    have h12 :
        IntermediateField.adjoin ℚ
            ((expLogStage lam (k + 1) : Set ℂ) ∪
              (fun x ↦ Complex.exp (x * lam)) '' (expLogStage lam (k + 1) : Set ℂ) ∪
              logBranchSet lam (expLogStage lam (k + 1) : Set ℂ)) =
          IntermediateField.adjoin ℚ
            (((algebraicClosure
              (IntermediateField.adjoin ℚ (B k)) ℂ).restrictScalars ℚ : Set ℂ) ∪ B (k + 1)) :=
      congrArg (IntermediateField.adjoin ℚ) hset
    have h3 :
        IntermediateField.adjoin ℚ
            ((IntermediateField.adjoin ℚ (B k) : Set ℂ) ∪ B (k + 1)) =
          IntermediateField.adjoin ℚ (B (k + 1)) := by
      refine le_antisymm ?_ ?_
      · rw [IntermediateField.adjoin_le_iff]
        rintro x (hx | hx)
        · exact (IntermediateField.adjoin_le_iff.mpr
            ((hB_mono k).trans (IntermediateField.subset_adjoin ℚ _))) hx
        · exact IntermediateField.subset_adjoin ℚ _ hx
      · exact IntermediateField.adjoin_le_iff.mpr
          (Set.subset_union_right.trans (IntermediateField.subset_adjoin ℚ _))
    rw [expLogStage_succ]
    exact (restrictScalars_algebraicClosure_congr h12).trans <|
      (algebraicClosure_adjoin_eq (IntermediateField.adjoin ℚ (B k)) (B (k + 1))).trans
        (restrictScalars_algebraicClosure_congr h3)

/-! ### 8. Countability -/

private lemma countable_logBranchSet {lam : ℂ} (hlam : lam ≠ 0) {S : Set ℂ} (hS : S.Countable) :
    (logBranchSet lam S).Countable := by
  have hsub : logBranchSet lam S ⊆
      ⋃ y ∈ S, {w : ℂ | Complex.exp (w * lam) = y} := fun w hw ↦
    Set.mem_biUnion hw rfl
  refine (hS.biUnion fun y _ ↦ ?_).mono hsub
  by_cases hy : y = 0
  · subst hy
    have hemp : {w : ℂ | Complex.exp (w * lam) = 0} = ∅ := by
      ext w
      simp [Complex.exp_ne_zero]
    rw [hemp]
    exact Set.countable_empty
  · have heq : {w : ℂ | Complex.exp (w * lam) = y} ⊆
        Set.range (fun k : ℤ ↦
          (Complex.log y + (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) / lam) := by
      intro w hw
      have hexp : Complex.exp (w * lam) = Complex.exp (Complex.log y) := by
        rw [hw, Complex.exp_log hy]
      obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
      refine ⟨k, ?_⟩
      field_simp [hlam]
      simpa [mul_assoc, mul_left_comm, mul_comm] using hk.symm
    exact (Set.countable_range _).mono heq

private lemma countable_adjoin_rat {S : Set ℂ} (hS : S.Countable) :
    Countable (IntermediateField.adjoin ℚ S) := by
  have hcard : #(IntermediateField.adjoin ℚ S) ≤ ℵ₀ := by
    let e : IntermediateField.adjoin ℚ S ≃
        Subfield.closure (Set.range (algebraMap ℚ ℂ) ∪ S) :=
      { toFun := fun x ↦ ⟨x.1, x.2⟩
        invFun := fun x ↦ ⟨x.1, x.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Cardinal.mk_congr e]
    refine (Subfield.cardinalMk_closure_le_max _).trans (max_le ?_ le_rfl)
    exact Cardinal.le_aleph0_iff_set_countable.mpr ((Set.countable_range _).union hS)
  exact Cardinal.mk_le_aleph0_iff.mp hcard

private lemma countable_restrictScalars_algebraicClosure {K : IntermediateField ℚ ℂ}
    [Countable K] : Countable ((algebraicClosure K ℂ).restrictScalars ℚ) := by
  have hcard : #(algebraicClosure K ℂ) ≤ ℵ₀ :=
    (Algebra.IsAlgebraic.cardinalMk_le_max K (algebraicClosure K ℂ)).trans
      (max_le (Cardinal.mk_le_aleph0_iff.mpr inferInstance) le_rfl)
  have : Countable (algebraicClosure K ℂ) := Cardinal.mk_le_aleph0_iff.mp hcard
  exact (restrictScalarsRingEquiv (algebraicClosure K ℂ)).symm.toEquiv.countable_iff.mpr
    inferInstance

/-- When `lam ≠ 0`, every finite stage `PaperLib.Complex.expLogStage lam n` is countable. -/
theorem countable_expLogStage {lam : ℂ} (hlam : lam ≠ 0) (n : ℕ) :
    Countable (expLogStage lam n) := by
  induction n with
  | zero =>
    rw [expLogStage_zero]
    exact (IntermediateField.botEquiv (F := ℚ) (E := ℂ)).toEquiv.countable_iff.mpr inferInstance
  | succ n ih =>
    have hstage_set : (expLogStage lam n : Set ℂ).Countable :=
      Set.countable_coe_iff.mp ih
    have himg : ((fun x ↦ Complex.exp (x * lam)) '' (expLogStage lam n : Set ℂ)).Countable :=
      hstage_set.image _
    have hlog : (logBranchSet lam (expLogStage lam n : Set ℂ)).Countable :=
      countable_logBranchSet hlam hstage_set
    have hgen : ((expLogStage lam n : Set ℂ) ∪
        (fun x ↦ Complex.exp (x * lam)) '' (expLogStage lam n : Set ℂ) ∪
        logBranchSet lam (expLogStage lam n : Set ℂ)).Countable :=
      (hstage_set.union himg).union hlog
    have : Countable (IntermediateField.adjoin ℚ
        ((expLogStage lam n : Set ℂ) ∪
          (fun x ↦ Complex.exp (x * lam)) '' (expLogStage lam n : Set ℂ) ∪
          logBranchSet lam (expLogStage lam n : Set ℂ))) :=
      countable_adjoin_rat hgen
    rw [expLogStage_succ]
    exact countable_restrictScalars_algebraicClosure

/-- When `lam ≠ 0`, the carrier set `(PaperLib.Complex.expLogFieldOfLog lam : Set ℂ)` is
countable. -/
theorem countable_coe_expLogFieldOfLog {lam : ℂ} (hlam : lam ≠ 0) :
    (expLogFieldOfLog lam : Set ℂ).Countable := by
  have hdir : Directed (· ≤ ·) (expLogStage lam) := (expLogStage_mono lam).directed_le
  rw [expLogFieldOfLog_def, IntermediateField.coe_iSup_of_directed hdir]
  exact Set.countable_iUnion fun n ↦ Set.countable_coe_iff.mp (countable_expLogStage hlam n)

/-- When `lam ≠ 0`, the limit field `PaperLib.Complex.expLogFieldOfLog lam` is countable. -/
theorem countable_expLogFieldOfLog {lam : ℂ} (hlam : lam ≠ 0) :
    Countable (expLogFieldOfLog lam) :=
  Set.countable_coe_iff.mpr (countable_coe_expLogFieldOfLog hlam)

example : Complex.exp 1 ∈ expLogFieldOfLog 1 := by
  simpa using exp_mul_mem_expLogFieldOfLog_iff.mpr (expLogFieldOfLog 1).one_mem

example : (2 : ℂ) * (Real.pi : ℂ) * Complex.I ∈ expLogFieldOfLog 1 := by
  simpa using two_pi_I_div_mem_expLogFieldOfLog (lam := 1) one_ne_zero

end PaperLib.Complex

end
