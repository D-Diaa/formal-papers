module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Spaces of Bounded and Vanishing-at-Infinity `C^k` Functions on `ℝ`

For `k : ℕ` and a real normed space `E`, this module defines the Banach spaces
`PaperLib.ContDiffBounded k E` ($C_b^k(\mathbb{R}, E)$) and
`PaperLib.ContDiffZeroAtInfty k E` ($C_0^k(\mathbb{R}, E)$) under standard Lean axioms, together
with Landau's interpolation inequality, local $C^m$ Arzelà--Ascoli compactness, and compactness of
multiplication by a compactly supported continuous function.

## Main definitions

* `PaperLib.ContDiffBounded`, `PaperLib.ContDiffBounded.ofLeCLM`,
  `PaperLib.ContDiffBounded.derivCLM`, `PaperLib.ContDiffBounded.evalCLM`.
* `PaperLib.ContDiffZeroAtInfty`, `PaperLib.ContDiffZeroAtInfty.equivZeroAtInftyContinuousMap`,
  `PaperLib.ContDiffZeroAtInfty.ofLeCLM`, `PaperLib.ContDiffZeroAtInfty.derivCLM`,
  `PaperLib.ContDiffZeroAtInfty.evalCLM`, `PaperLib.ContDiffZeroAtInfty.mulCompactSupportCLM`,
  `PaperLib.ContDiffZeroAtInfty.mulCompactSupportZeroCLM`.

## Main results

* `PaperLib.ContDiffBounded.instNormedAddCommGroup`, `PaperLib.ContDiffBounded.instNormedSpace`,
  `PaperLib.ContDiffBounded.instCompleteSpace`: Banach space structure on $C_b^k(\mathbb{R}, E)$.
* `PaperLib.ContDiffBounded.norm_deriv_le_two_mul_inv_add`,
  `PaperLib.ContDiffBounded.norm_deriv_le_two_mul_sqrt`,
  `PaperLib.ContDiffBounded.iSup_norm_deriv_le_two_mul_sqrt`: Landau's inequality on `ℝ`.
* `PaperLib.ContDiffBounded.exists_subseq_tendstoUniformlyOn_of_bdd`: local $C^m$
  Arzelà--Ascoli compactness.
* `PaperLib.ContDiffZeroAtInfty.instNormedAddCommGroup`,
  `PaperLib.ContDiffZeroAtInfty.instNormedSpace`, `PaperLib.ContDiffZeroAtInfty.instCompleteSpace`.
* `PaperLib.ContDiffZeroAtInfty.isCompactOperator_mulCompactSupportCLM`,
  `PaperLib.ContDiffZeroAtInfty.isCompactOperator_mulCompactSupportZeroCLM`.

## References

* E. Landau, *Einige Ungleichungen für zweimal differentiierbare Funktionen*, Proc. London Math.
  Soc. (1914), doi:10.1112/plms/s2-13.1.43.
* B. D. Bojanov and N. Naidenov, *An extension of the Landau--Kolmogorov inequality. Solution of
  a problem of Erdős*, J. Anal. Math. (1999), doi:10.1007/bf02791137.
* P. L. Butzer and R. J. Nessel, *Fourier Analysis and Approximation*, Birkhäuser (1971),
  doi:10.1007/978-3-0348-7448-9.
* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, Springer (2003),
  doi:10.1007/978-3-642-61497-2.
* H. Brézis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, Springer
  (2010), doi:10.1007/978-0-387-70914-7.
-/

public section

noncomputable section

open Filter Metric Set Topology
open scoped BoundedContinuousFunction ContDiff NNReal ZeroAtInfty

namespace PaperLib

/-- The space $C_b^k(\mathbb{R}, E)$ of $C^k$ functions `ℝ → E` whose iterated derivatives
of all orders `j ≤ k` are globally bounded on `ℝ`. -/
structure ContDiffBounded (k : ℕ) (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] where
  /-- The underlying function `ℝ → E`. Use coercion `⇑f` instead. -/
  toFun : ℝ → E
  /-- `C^k` regularity on `ℝ`. -/
  contDiff' : ContDiff ℝ k toFun
  /-- Global uniform boundedness of all iterated derivatives of order `j ≤ k`. -/
  bdd' : ∀ j ≤ k, ∃ C : ℝ, ∀ x : ℝ, ‖iteratedDeriv j toFun x‖ ≤ C

namespace ContDiffBounded

section Basic

variable {k m n j : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `FunLike` coercion of a `ContDiffBounded k E` to a function `ℝ → E`. -/
instance instFunLike : FunLike (ContDiffBounded k E) ℝ E where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr

/-- Agreement between the structure projection `toFun` and `FunLike` coercion. -/
theorem toFun_eq_coe (f : ContDiffBounded k E) : f.toFun = ⇑f := rfl

/-- Extensionality by pointwise equality on `ℝ`. -/
@[ext] theorem ext {f g : ContDiffBounded k E} (h : ∀ x : ℝ, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- Every `f : ContDiffBounded k E` is `C^k` on `ℝ`. -/
protected theorem contDiff (f : ContDiffBounded k E) : ContDiff ℝ k f := f.contDiff'

/-- Every iterated derivative of `f : ContDiffBounded k E` of order `j ≤ k` is bounded on `ℝ`. -/
protected theorem bdd (f : ContDiffBounded k E) (hj : j ≤ k) :
    ∃ C : ℝ, ∀ x : ℝ, ‖iteratedDeriv j f x‖ ≤ C := f.bdd' j hj

/-- Every `ContDiffBounded k E` is continuous on `ℝ`. -/
@[fun_prop] protected theorem continuous (f : ContDiffBounded k E) : Continuous f :=
  f.contDiff.continuous

/-- Every iterated derivative of `f : ContDiffBounded k E` of order `j ≤ k` is continuous. -/
@[fun_prop] theorem continuous_iteratedDeriv (f : ContDiffBounded k E) (hj : j ≤ k) :
    Continuous (iteratedDeriv j f) :=
  f.contDiff.continuous_iteratedDeriv j (by exact_mod_cast hj)

/-- Lower the differentiability order of a `ContDiffBounded` along `m ≤ n`. -/
@[expose] def ofLe (hmn : m ≤ n) (f : ContDiffBounded n E) : ContDiffBounded m E where
  toFun := f
  contDiff' := f.contDiff.of_le (by exact_mod_cast hmn)
  bdd' j hj := f.bdd (hj.trans hmn)

/-- Coercion of `ContDiffBounded.ofLe` to `ℝ → E`. -/
theorem coe_ofLe (hmn : m ≤ n) (f : ContDiffBounded n E) :
    ((ofLe hmn f : ContDiffBounded m E) : ℝ → E) = f := rfl

/-- Pointwise evaluation of `ContDiffBounded.ofLe`. -/
@[simp] theorem ofLe_apply (hmn : m ≤ n) (f : ContDiffBounded n E) (x : ℝ) :
    ofLe hmn f x = f x := rfl

/-- The order-lowering inclusion `ofLe hmn` is injective. -/
theorem ofLe_injective (hmn : m ≤ n) : Function.Injective (ofLe (E := E) hmn) :=
  fun _ _ h ↦ ext fun x ↦ DFunLike.congr_fun h x

/-- View the `j`-th iterated derivative (`j ≤ k`) of `f : ContDiffBounded k E` as a bounded
continuous function `ℝ →ᵇ E`. -/
@[expose] def toBoundedContinuousFunction (f : ContDiffBounded k E) (j : ℕ) (hj : j ≤ k) :
    ℝ →ᵇ E :=
  BoundedContinuousFunction.ofNormedAddCommGroup (iteratedDeriv j f)
    (f.continuous_iteratedDeriv hj) (Classical.choose (f.bdd hj))
    (Classical.choose_spec (f.bdd hj))

/-- Coercion of `f.toBoundedContinuousFunction j hj` to `ℝ → E`. -/
theorem coe_toBoundedContinuousFunction (f : ContDiffBounded k E) (hj : j ≤ k) :
    (f.toBoundedContinuousFunction j hj : ℝ → E) = iteratedDeriv j f := rfl

@[simp] theorem toBoundedContinuousFunction_apply (f : ContDiffBounded k E) (hj : j ≤ k)
    (x : ℝ) : f.toBoundedContinuousFunction j hj x = iteratedDeriv j f x := rfl

end Basic

section Algebra

variable {k j : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem contDiffAt_of_le (f : ContDiffBounded k E) (hj : j ≤ k) (x : ℝ) :
    ContDiffAt ℝ j f x :=
  (f.contDiff.of_le (by exact_mod_cast hj)).contDiffAt

/-- Pointwise zero map in `ContDiffBounded k E`. -/
instance instZero : Zero (ContDiffBounded k E) where
  zero :=
    { toFun := 0, contDiff' := contDiff_const, bdd' := fun _ _ ↦ ⟨0, fun _ ↦ by simp⟩ }

/-- Pointwise addition of `ContDiffBounded` maps. -/
instance instAdd : Add (ContDiffBounded k E) where
  add f g :=
    { toFun := f + g
      contDiff' := f.contDiff.add g.contDiff
      bdd' := fun j hj ↦ by
        obtain ⟨Cf, hCf⟩ := f.bdd hj
        obtain ⟨Cg, hCg⟩ := g.bdd hj
        refine ⟨Cf + Cg, fun x ↦ ?_⟩
        rw [show (⇑f + ⇑g : ℝ → E) = f + g from rfl,
          iteratedDeriv_add (contDiffAt_of_le f hj x) (contDiffAt_of_le g hj x)]
        exact (norm_add_le _ _).trans (add_le_add (hCf x) (hCg x)) }

/-- Pointwise negation of a `ContDiffBounded` map. -/
instance instNeg : Neg (ContDiffBounded k E) where
  neg f :=
    { toFun := -f
      contDiff' := f.contDiff.neg
      bdd' := fun j hj ↦ by
        obtain ⟨C, hC⟩ := f.bdd hj
        exact ⟨C, fun x ↦ by
          rw [show (-⇑f : ℝ → E) = -f from rfl, iteratedDeriv_neg, norm_neg]
          exact hC x⟩ }

/-- Pointwise subtraction of `ContDiffBounded` maps. -/
instance instSub : Sub (ContDiffBounded k E) where
  sub f g :=
    { toFun := f - g
      contDiff' := f.contDiff.sub g.contDiff
      bdd' := fun j hj ↦ by
        obtain ⟨Cf, hCf⟩ := f.bdd hj
        obtain ⟨Cg, hCg⟩ := g.bdd hj
        refine ⟨Cf + Cg, fun x ↦ ?_⟩
        rw [show (⇑f - ⇑g : ℝ → E) = f - g from rfl,
          iteratedDeriv_sub (contDiffAt_of_le f hj x) (contDiffAt_of_le g hj x)]
        exact (norm_sub_le _ _).trans (add_le_add (hCf x) (hCg x)) }

/-- Pointwise `ℝ`-scalar multiplication on `ContDiffBounded k E`. -/
instance instSMulReal : SMul ℝ (ContDiffBounded k E) where
  smul c f :=
    { toFun := c • ⇑f
      contDiff' := f.contDiff.const_smul c
      bdd' := fun j hj ↦ by
        obtain ⟨C, hC⟩ := f.bdd hj
        refine ⟨|c| * C, fun x ↦ ?_⟩
        rw [iteratedDeriv_const_smul (contDiffAt_of_le f hj x) c, norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hC x) (abs_nonneg c) }

/-- Pointwise `ℕ`-scalar multiplication on `ContDiffBounded k E`. -/
instance instSMulNat : SMul ℕ (ContDiffBounded k E) where
  smul m f := (m : ℝ) • f

/-- Pointwise `ℤ`-scalar multiplication on `ContDiffBounded k E`. -/
instance instSMulInt : SMul ℤ (ContDiffBounded k E) where
  smul m f := (m : ℝ) • f

/-- Coercion of `0 : ContDiffBounded k E` to `ℝ → E`. -/
theorem coe_zero : ((0 : ContDiffBounded k E) : ℝ → E) = 0 := rfl

@[simp] theorem zero_apply (x : ℝ) : (0 : ContDiffBounded k E) x = 0 := rfl

/-- Coercion of `f + g` to `ℝ → E`. -/
theorem coe_add (f g : ContDiffBounded k E) : (⇑(f + g) : ℝ → E) = ⇑f + ⇑g := rfl

@[simp] theorem add_apply (f g : ContDiffBounded k E) (x : ℝ) : (f + g) x = f x + g x := rfl

/-- Coercion of `-f` to `ℝ → E`. -/
theorem coe_neg (f : ContDiffBounded k E) : (⇑(-f) : ℝ → E) = -⇑f := rfl

@[simp] theorem neg_apply (f : ContDiffBounded k E) (x : ℝ) : (-f) x = -f x := rfl

/-- Coercion of `f - g` to `ℝ → E`. -/
theorem coe_sub (f g : ContDiffBounded k E) : (⇑(f - g) : ℝ → E) = ⇑f - ⇑g := rfl

@[simp] theorem sub_apply (f g : ContDiffBounded k E) (x : ℝ) : (f - g) x = f x - g x := rfl

/-- Coercion of `c • f` to `ℝ → E`. -/
theorem coe_smul (c : ℝ) (f : ContDiffBounded k E) : (⇑(c • f) : ℝ → E) = c • ⇑f := rfl

@[simp] theorem smul_apply (c : ℝ) (f : ContDiffBounded k E) (x : ℝ) : (c • f) x = c • f x := rfl

/-- Pointwise additive commutative group structure on `ContDiffBounded k E`. -/
instance instAddCommGroup : AddCommGroup (ContDiffBounded k E) :=
  DFunLike.coe_injective.addCommGroup _ coe_zero coe_add coe_neg coe_sub
    (fun f m ↦ by ext x; exact Nat.cast_smul_eq_nsmul ℝ m (f x))
    (fun f m ↦ by ext x; exact Int.cast_smul_eq_zsmul ℝ m (f x))

/-- Pointwise `ℝ`-module structure on `ContDiffBounded k E`. -/
instance instModule : Module ℝ (ContDiffBounded k E) :=
  DFunLike.coe_injective.module ℝ
    ({ toFun := DFunLike.coe, map_zero' := coe_zero, map_add' := coe_add } :
      ContDiffBounded k E →+ (ℝ → E))
    coe_smul

@[simp] theorem iteratedDeriv_zero_eq (j : ℕ) (x : ℝ) :
    iteratedDeriv j (0 : ContDiffBounded k E) x = 0 := by
  rw [coe_zero, iteratedDeriv_const_zero]

/-- Additivity of `iteratedDeriv j` for `j ≤ k`. -/
theorem iteratedDeriv_add (hj : j ≤ k) (f g : ContDiffBounded k E) (x : ℝ) :
    iteratedDeriv j (f + g) x = iteratedDeriv j f x + iteratedDeriv j g x := by
  rw [coe_add, _root_.iteratedDeriv_add (contDiffAt_of_le f hj x) (contDiffAt_of_le g hj x)]

/-- Compatibility of `iteratedDeriv j` with negation. -/
theorem iteratedDeriv_neg (j : ℕ) (f : ContDiffBounded k E) (x : ℝ) :
    iteratedDeriv j (-f) x = -iteratedDeriv j f x := by
  rw [coe_neg, _root_.iteratedDeriv_neg]

/-- Compatibility of `iteratedDeriv j` with subtraction for `j ≤ k`. -/
theorem iteratedDeriv_sub (hj : j ≤ k) (f g : ContDiffBounded k E) (x : ℝ) :
    iteratedDeriv j (f - g) x = iteratedDeriv j f x - iteratedDeriv j g x := by
  rw [coe_sub, _root_.iteratedDeriv_sub (contDiffAt_of_le f hj x) (contDiffAt_of_le g hj x)]

/-- Scalar homogeneity of `iteratedDeriv j` for `j ≤ k`. -/
theorem iteratedDeriv_smul (hj : j ≤ k) (c : ℝ) (f : ContDiffBounded k E) (x : ℝ) :
    iteratedDeriv j (c • f) x = c • iteratedDeriv j f x := by
  rw [coe_smul, _root_.iteratedDeriv_const_smul (contDiffAt_of_le f hj x) c]

@[simp] theorem toBoundedContinuousFunction_zero (hj : j ≤ k) :
    (0 : ContDiffBounded k E).toBoundedContinuousFunction j hj = 0 := by ext x; simp

@[simp] theorem toBoundedContinuousFunction_add (hj : j ≤ k) (f g : ContDiffBounded k E) :
    (f + g).toBoundedContinuousFunction j hj =
      f.toBoundedContinuousFunction j hj + g.toBoundedContinuousFunction j hj := by
  ext x; simp [iteratedDeriv_add hj]

@[simp] theorem toBoundedContinuousFunction_neg (hj : j ≤ k) (f : ContDiffBounded k E) :
    (-f).toBoundedContinuousFunction j hj = -f.toBoundedContinuousFunction j hj := by
  ext x; simp [iteratedDeriv_neg]

@[simp] theorem toBoundedContinuousFunction_sub (hj : j ≤ k) (f g : ContDiffBounded k E) :
    (f - g).toBoundedContinuousFunction j hj =
      f.toBoundedContinuousFunction j hj - g.toBoundedContinuousFunction j hj := by
  ext x; simp [iteratedDeriv_sub hj]

@[simp] theorem toBoundedContinuousFunction_smul (hj : j ≤ k) (c : ℝ)
    (f : ContDiffBounded k E) :
    (c • f).toBoundedContinuousFunction j hj = c • f.toBoundedContinuousFunction j hj := by
  ext x; simp [iteratedDeriv_smul hj]

end Algebra

section NormedSpace

variable {k j : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The $C_b^k(\mathbb{R}, E)$ norm: sum over `0 ≤ j ≤ k` of the supremum norms of
`iteratedDeriv j f`. -/
instance instNorm : Norm (ContDiffBounded k E) where
  norm f := ∑ j ∈ Finset.range (k + 1), ⨆ x : ℝ, ‖iteratedDeriv j f x‖

/-- Definitional expansion of the norm on `ContDiffBounded k E`. -/
theorem norm_def (f : ContDiffBounded k E) :
    ‖f‖ = ∑ j ∈ Finset.range (k + 1), ⨆ x : ℝ, ‖iteratedDeriv j f x‖ := rfl

/-- Equality between the supremum norm of `iteratedDeriv j f` and the norm of
`f.toBoundedContinuousFunction j hj`. -/
theorem iSup_norm_iteratedDeriv_eq_norm_toBCF (f : ContDiffBounded k E) (hj : j ≤ k) :
    ⨆ x : ℝ, ‖iteratedDeriv j f x‖ = ‖f.toBoundedContinuousFunction j hj‖ := by
  simpa only [toBoundedContinuousFunction_apply] using
    (BoundedContinuousFunction.norm_eq_iSup_norm (f.toBoundedContinuousFunction j hj)).symm

/-- Express `‖f‖` as a finite sum of norms of bounded continuous functions. -/
theorem norm_eq_sum_toBCF (f : ContDiffBounded k E) :
    ‖f‖ = ∑ j ∈ (Finset.range (k + 1)).attach,
      ‖f.toBoundedContinuousFunction j.1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp j.2))‖ := by
  rw [norm_def,
    ← Finset.sum_attach (Finset.range (k + 1)) fun j ↦ ⨆ x : ℝ, ‖iteratedDeriv j f x‖]
  exact Finset.sum_congr rfl fun j _ ↦
    f.iSup_norm_iteratedDeriv_eq_norm_toBCF (Nat.lt_succ_iff.mp (Finset.mem_range.mp j.2))

/-- `NormedAddCommGroup` structure on `ContDiffBounded k E`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (ContDiffBounded k E) :=
  NormedAddCommGroup.ofCore (𝕜 := ℝ)
    { norm_nonneg := fun f ↦ by
        rw [norm_eq_sum_toBCF]; exact Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      norm_smul := fun c f ↦ by
        simp only [norm_eq_sum_toBCF, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [toBoundedContinuousFunction_smul, norm_smul]
      norm_triangle := fun f g ↦ by
        simp only [norm_eq_sum_toBCF, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun j _ ↦ by
          rw [toBoundedContinuousFunction_add]; exact norm_add_le _ _
      norm_eq_zero_iff := fun f ↦ by
        refine ⟨fun hf ↦ ext fun x ↦ ?_, fun hf ↦ ?_⟩
        · have h0 : ‖f.toBoundedContinuousFunction 0 (Nat.zero_le k)‖ ≤ ‖f‖ := by
            rw [norm_eq_sum_toBCF]
            exact Finset.single_le_sum
              (fun (i : ↥(Finset.range (k + 1))) _ ↦ norm_nonneg
                (f.toBoundedContinuousFunction i.1
                  (Nat.lt_succ_iff.mp (Finset.mem_range.mp i.2))))
              (Finset.mem_attach _ ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩)
          have hfx : ‖f x‖ ≤ ‖f‖ := by
            have hx := (f.toBoundedContinuousFunction 0 (Nat.zero_le k)).norm_coe_le_norm x
            simp only [toBoundedContinuousFunction_apply, iteratedDeriv_zero] at hx
            exact hx.trans h0
          rw [zero_apply]; exact norm_eq_zero.mp (le_antisymm (hfx.trans_eq hf) (norm_nonneg _))
        · subst hf; simp only [norm_eq_sum_toBCF, toBoundedContinuousFunction_zero, norm_zero,
            Finset.sum_const_zero] }

/-- `NormedSpace ℝ` structure on `ContDiffBounded k E`. -/
instance instNormedSpace : NormedSpace ℝ (ContDiffBounded k E) where
  norm_smul_le c f := by
    simp only [norm_eq_sum_toBCF, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ ↦ by
      rw [toBoundedContinuousFunction_smul]; exact norm_smul_le c _

/-- Uniform bound `‖iteratedDeriv j f x‖ ≤ ‖f‖` for `j ≤ k` and `x : ℝ`. -/
theorem norm_iteratedDeriv_le (f : ContDiffBounded k E) (hj : j ≤ k) (x : ℝ) :
    ‖iteratedDeriv j f x‖ ≤ ‖f‖ := by
  have h1 : ‖iteratedDeriv j f x‖ ≤ ‖f.toBoundedContinuousFunction j hj‖ := by
    simpa only [toBoundedContinuousFunction_apply] using
      (f.toBoundedContinuousFunction j hj).norm_coe_le_norm x
  have h2 : ‖f.toBoundedContinuousFunction j hj‖ ≤ ‖f‖ := by
    rw [norm_eq_sum_toBCF]
    exact Finset.single_le_sum
      (fun (i : ↥(Finset.range (k + 1))) _ ↦ norm_nonneg
        (f.toBoundedContinuousFunction i.1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp i.2))))
      (Finset.mem_attach _ ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj)⟩)
  exact h1.trans h2

/-- Pointwise bound `‖f x‖ ≤ ‖f‖`. -/
theorem norm_apply_le (f : ContDiffBounded k E) (x : ℝ) : ‖f x‖ ≤ ‖f‖ := by
  simpa only [iteratedDeriv_zero] using f.norm_iteratedDeriv_le (Nat.zero_le k) x

/-- If `‖iteratedDeriv j f x‖ ≤ C j` for all `j ≤ k` with `0 ≤ C j`, then
`‖f‖ ≤ ∑ j ∈ Finset.range (k + 1), C j`. -/
theorem norm_le_sum_bound (f : ContDiffBounded k E) {C : ℕ → ℝ} (hC0 : ∀ j ≤ k, 0 ≤ C j)
    (hC : ∀ j ≤ k, ∀ x : ℝ, ‖iteratedDeriv j f x‖ ≤ C j) :
    ‖f‖ ≤ ∑ j ∈ Finset.range (k + 1), C j := by
  rw [norm_eq_sum_toBCF, ← Finset.sum_attach (Finset.range (k + 1)) C]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hj : j.1 ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp j.2)
  exact (BoundedContinuousFunction.norm_le (hC0 j.1 hj)).mpr (fun x ↦ hC j.1 hj x)

/-- Completeness of `ContDiffBounded k E` when `E` is complete. -/
instance instCompleteSpace [CompleteSpace E] : CompleteSpace (ContDiffBounded k E) := by
  refine Metric.complete_of_cauchySeq_tendsto fun f hf ↦ ?_
  let D (j n : ℕ) : ℝ →ᵇ E :=
    if hj : j ≤ k then (f n).toBoundedContinuousFunction j hj else 0
  have hCau : ∀ j ≤ k, CauchySeq (fun n ↦ D j n) := fun j hj ↦ by
    rw [Metric.cauchySeq_iff] at hf ⊢
    intro ε hε; obtain ⟨N, hN⟩ := hf ε hε
    refine ⟨N, fun i hi m hm ↦ ?_⟩
    rw [dist_eq_norm, show D j i - D j m = (f i - f m).toBoundedContinuousFunction j hj from by
      ext x; simp [D, hj]]
    have hle : ‖(f i - f m).toBoundedContinuousFunction j hj‖ ≤ ‖f i - f m‖ := by
      rw [norm_eq_sum_toBCF]
      exact Finset.single_le_sum
        (fun (l : ↥(Finset.range (k + 1))) _ ↦ norm_nonneg
          ((f i - f m).toBoundedContinuousFunction l.1
            (Nat.lt_succ_iff.mp (Finset.mem_range.mp l.2))))
        (Finset.mem_attach _ ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj)⟩)
    exact hle.trans_lt (by simpa only [← dist_eq_norm] using hN i hi m hm)
  choose g hg using fun j hj ↦ cauchySeq_tendsto_of_complete (hCau j hj)
  have hg_hasDeriv : ∀ (j : ℕ) (hj : j + 1 ≤ k) (x : ℝ),
      HasDerivAt (g j (Nat.le_of_lt hj)) (g (j + 1) hj x) x := fun j hj x ↦ by
    have hunif : TendstoUniformly (fun n y ↦ D (j + 1) n y) (g (j + 1) hj) atTop :=
      BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp (hg (j + 1) hj)
    have hderiv : ∀ᶠ n in atTop, ∀ y : ℝ, HasDerivAt (D j n) (D (j + 1) n y) y := by
      refine Eventually.of_forall fun n y ↦ ?_
      have hdiff : DifferentiableAt ℝ (iteratedDeriv j (f n)) y :=
        ((f n).contDiff.differentiable_iteratedDeriv j (by exact_mod_cast hj)).differentiableAt
      rw [show (D j n : ℝ → E) = iteratedDeriv j (f n) from by
          ext z; simp [D, Nat.le_of_lt hj],
        show D (j + 1) n y = deriv (iteratedDeriv j (f n)) y from by
          simp [D, hj, iteratedDeriv_succ]]
      exact hdiff.hasDerivAt
    have hpt : ∀ y : ℝ, Tendsto (fun n ↦ D j n y) atTop (𝓝 (g j (Nat.le_of_lt hj) y)) :=
      fun y ↦ (BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp
        (hg j (Nat.le_of_lt hj))).tendsto_at y
    exact hasDerivAt_of_tendstoUniformly hunif hderiv hpt x
  have hiter : ∀ (j : ℕ) (hj : j ≤ k) (x : ℝ),
      iteratedDeriv j (g 0 (Nat.zero_le k)) x = g j hj x := fun j ↦ by
    induction j with
    | zero => intro _ x; simp
    | succ j ih =>
      intro hj x
      rw [iteratedDeriv_succ, show iteratedDeriv j (g 0 (Nat.zero_le k)) = g j (Nat.le_of_lt hj)
        from funext (ih (Nat.le_of_lt hj))]
      exact (hg_hasDeriv j hj x).deriv
  have hcontDiff : ContDiff ℝ k (g 0 (Nat.zero_le k)) := by
    rw [contDiff_nat_iff_iteratedDeriv]
    refine ⟨fun j hj ↦ ?_, fun j hj x ↦ ?_⟩
    · rw [show iteratedDeriv j (g 0 (Nat.zero_le k)) = g j hj from funext (hiter j hj)]
      exact (g j hj).continuous
    · rw [show iteratedDeriv j (g 0 (Nat.zero_le k)) = g j (Nat.le_of_lt hj) from
        funext (hiter j (Nat.le_of_lt hj))]
      exact (hg_hasDeriv j hj x).differentiableAt
  let flim : ContDiffBounded k E :=
    { toFun := g 0 (Nat.zero_le k)
      contDiff' := hcontDiff
      bdd' := fun j hj ↦ ⟨‖g j hj‖, fun x ↦ by
        rw [hiter j hj x]; exact (g j hj).norm_coe_le_norm x⟩ }
  refine ⟨flim, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsum_eq : (fun n ↦ ‖f n - flim‖) = fun n ↦ ∑ j ∈ (Finset.range (k + 1)).attach,
      dist (D j.1 n) (g j.1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp j.2))) := by
    ext n; rw [norm_eq_sum_toBCF]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : j.1 ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp j.2)
    rw [dist_eq_norm]; congr 1; ext x
    simp only [D, hj, ↓reduceDIte, toBoundedContinuousFunction_apply, iteratedDeriv_sub hj,
      _root_.sub_apply]
    rw [show (flim : ℝ → E) = g 0 (Nat.zero_le k) from rfl, hiter j.1 hj x]
  rw [hsum_eq]
  simpa only [Finset.sum_const_zero] using
    tendsto_finsetSum ((Finset.range (k + 1)).attach) fun j _ ↦
      tendsto_iff_dist_tendsto_zero.mp (hg j.1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp j.2)))

end NormedSpace

section Maps

variable {k m n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Continuous linear order-lowering map `ContDiffBounded n E →L[ℝ] ContDiffBounded m E` for
`m ≤ n`, with operator norm at most `1`. -/
@[expose] def ofLeCLM (hmn : m ≤ n) : ContDiffBounded n E →L[ℝ] ContDiffBounded m E :=
  LinearMap.mkContinuous
    { toFun := ofLe hmn
      map_add' := fun _ _ ↦ ext fun _ ↦ rfl
      map_smul' := fun _ _ ↦ ext fun _ ↦ rfl }
    1 fun f ↦ by
      rw [one_mul, norm_def, norm_def]
      refine Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (Nat.add_le_add_right hmn 1)) fun j hj _ ↦ ?_
      change 0 ≤ ⨆ x : ℝ, ‖iteratedDeriv j (⇑f) x‖
      rw [f.iSup_norm_iteratedDeriv_eq_norm_toBCF (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
      exact norm_nonneg _

@[simp] theorem ofLeCLM_apply (hmn : m ≤ n) (f : ContDiffBounded n E) :
    ofLeCLM hmn f = ofLe hmn f := rfl

/-- Pointwise coercion identity for `ContDiffBounded.ofLeCLM`. -/
theorem coe_ofLeCLM (hmn : m ≤ n) (f : ContDiffBounded n E) :
    ((ofLeCLM hmn f : ContDiffBounded m E) : ℝ → E) = f := rfl

/-- Operator norm bound `‖ofLeCLM hmn‖ ≤ 1`. -/
theorem norm_ofLeCLM_le_one (hmn : m ≤ n) : ‖(ofLeCLM (E := E) hmn)‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Differentiation `f ↦ deriv f` from `ContDiffBounded (k + 1) E` to `ContDiffBounded k E`. -/
@[expose] def deriv (f : ContDiffBounded (k + 1) E) : ContDiffBounded k E where
  toFun := _root_.deriv f
  contDiff' := by
    have hd := f.contDiff
    rw [show ((k + 1 : ℕ) : ℕ∞ω) = (k : ℕ∞ω) + 1 from by norm_cast] at hd
    exact (contDiff_succ_iff_deriv.mp hd).2.2
  bdd' j hj := by
    obtain ⟨C, hC⟩ := f.bdd (Nat.add_le_add_right hj 1)
    exact ⟨C, fun x ↦ by rw [← iteratedDeriv_succ']; exact hC x⟩

/-- Coercion of `ContDiffBounded.deriv` to `ℝ → E`. -/
theorem coe_deriv (f : ContDiffBounded (k + 1) E) :
    (f.deriv : ℝ → E) = _root_.deriv f := rfl

/-- Pointwise evaluation of `ContDiffBounded.deriv`. -/
@[simp] theorem deriv_apply (f : ContDiffBounded (k + 1) E) (x : ℝ) :
    f.deriv x = _root_.deriv f x := rfl

/-- Compatibility of `iteratedDeriv` with `ContDiffBounded.deriv`. -/
theorem iteratedDeriv_deriv (f : ContDiffBounded (k + 1) E) (j : ℕ) (x : ℝ) :
    iteratedDeriv j f.deriv x = iteratedDeriv (j + 1) f x :=
  (iteratedDeriv_succ' (f := f)).symm ▸ rfl

/-- Differentiation as a continuous linear map
`ContDiffBounded (k + 1) E →L[ℝ] ContDiffBounded k E` with norm `≤ 1`. -/
@[expose] def derivCLM (k : ℕ) : ContDiffBounded (k + 1) E →L[ℝ] ContDiffBounded k E :=
  LinearMap.mkContinuous
    { toFun := ContDiffBounded.deriv
      map_add' := fun f g ↦ ext fun x ↦
        _root_.deriv_add
          ((f.contDiff.differentiable_iteratedDeriv 0 (by norm_cast; omega)).differentiableAt)
          ((g.contDiff.differentiable_iteratedDeriv 0 (by norm_cast; omega)).differentiableAt)
      map_smul' := fun c f ↦ ext fun x ↦
        _root_.deriv_const_smul c
          ((f.contDiff.differentiable_iteratedDeriv 0 (by norm_cast; omega)).differentiableAt) }
    1 fun f ↦ by
      rw [one_mul, norm_def, norm_def]
      change (∑ j ∈ Finset.range (k + 1), ⨆ x : ℝ, ‖iteratedDeriv j f.deriv x‖) ≤
        ∑ j ∈ Finset.range (k + 1 + 1), ⨆ x : ℝ, ‖iteratedDeriv j f x‖
      have hsub : (∑ j ∈ Finset.range (k + 1), ⨆ x : ℝ, ‖iteratedDeriv j f.deriv x‖) =
          ∑ j ∈ Finset.range (k + 1), ⨆ x : ℝ, ‖iteratedDeriv (j + 1) f x‖ :=
        Finset.sum_congr rfl fun j _ ↦ by simp only [iteratedDeriv_deriv]
      rw [hsub, Finset.range_eq_Ico, Finset.range_eq_Ico,
        Finset.sum_Ico_add' (fun j ↦ ⨆ x : ℝ, ‖iteratedDeriv j f x‖) 0 (k + 1) 1]
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_left (Nat.zero_le 1))
        fun j hj _ ↦ ?_
      rw [f.iSup_norm_iteratedDeriv_eq_norm_toBCF (Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hj).2)]
      exact norm_nonneg _

@[simp] theorem derivCLM_apply (f : ContDiffBounded (k + 1) E) :
    derivCLM k f = f.deriv := rfl

/-- Pointwise coercion identity for `ContDiffBounded.derivCLM`. -/
theorem coe_derivCLM (f : ContDiffBounded (k + 1) E) :
    ((derivCLM k f : ContDiffBounded k E) : ℝ → E) = _root_.deriv f := rfl

/-- Operator norm bound `‖derivCLM k‖ ≤ 1`. -/
theorem norm_derivCLM_le_one (k : ℕ) : ‖(derivCLM (E := E) k)‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Pointwise evaluation `f ↦ f x` as a continuous linear map `ContDiffBounded k E →L[ℝ] E`. -/
@[expose] def evalCLM (x : ℝ) : ContDiffBounded k E →L[ℝ] E :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ f x, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 fun f ↦ show ‖f x‖ ≤ 1 * ‖f‖ from (f.norm_apply_le x).trans_eq (one_mul _).symm

@[simp] theorem evalCLM_apply (x : ℝ) (f : ContDiffBounded k E) : evalCLM x f = f x := rfl

/-- Operator norm bound `‖evalCLM x‖ ≤ 1`. -/
theorem norm_evalCLM_le_one (x : ℝ) : ‖(evalCLM (k := k) (E := E) x)‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

end Maps

section Landau

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Landau's inequality (parametric form)** on `ℝ`: for any `f : ContDiffBounded 2 E`,
`h > 0`, and `x : ℝ`,
`‖deriv f x‖ ≤ (2 / h) * ‖f‖_∞ + (h / 2) * ‖f''‖_∞`. -/
theorem norm_deriv_le_two_mul_inv_add [CompleteSpace E] (f : ContDiffBounded 2 E)
    {h : ℝ} (hh : 0 < h) (x : ℝ) :
    ‖_root_.deriv f x‖ ≤ (2 / h) * ‖f.toBoundedContinuousFunction 0 (by decide)‖ +
      (h / 2) * ‖f.toBoundedContinuousFunction 2 (by decide)‖ := by
  have hxlt : x < x + h := lt_add_of_pos_right x hh
  have huniq : UniqueDiffOn ℝ (uIcc x (x + h)) := uniqueDiffOn_uIcc hxlt.ne
  have htay := taylor_integral_remainder (n := 1) (x₀ := x) (x := x + h) f.contDiff.contDiffOn
  have hpoly : taylorWithinEval f 1 (uIcc x (x + h)) x (x + h) =
      f x + h • _root_.deriv f x := by
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one, one_mul, one_smul,
      iteratedDerivWithin_zero, Nat.factorial_one, pow_one, add_sub_cancel_left]
    have h1 : iteratedDerivWithin 1 f (uIcc x (x + h)) x = _root_.deriv f x := by
      rw [← iteratedDeriv_one]
      exact iteratedDerivWithin_eq_iteratedDeriv huniq
        ((f.contDiff.of_le (by norm_cast)).contDiffAt) left_mem_uIcc
    rw [h1]
  rw [hpoly] at htay
  let M₂ := ‖f.toBoundedContinuousFunction 2 (by decide)‖
  have hnorm_rem : ‖f (x + h) - (f x + h • _root_.deriv f x)‖ ≤ (h ^ 2 / 2) * M₂ := by
    rw [htay]
    have hbd : ∀ t ∈ uIcc x (x + h),
        ‖((x + h - t) ^ 1 / (Nat.factorial 1 : ℝ)) •
          iteratedDerivWithin (1 + 1) f (uIcc x (x + h)) t‖ ≤ (x + h - t) * M₂ := by
      intro t ht
      have ht_le : t ≤ x + h := (uIcc_of_le hxlt.le ▸ ht).2
      have hiter : iteratedDerivWithin 2 f (uIcc x (x + h)) t = iteratedDeriv 2 f t :=
        iteratedDerivWithin_eq_iteratedDeriv huniq f.contDiff.contDiffAt ht
      rw [pow_one, Nat.factorial_one, Nat.cast_one, div_one, show (1 + 1 : ℕ) = 2 from rfl,
        hiter, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht_le)]
      have hbd2 := (f.toBoundedContinuousFunction 2 (by decide)).norm_coe_le_norm t
      simp only [toBoundedContinuousFunction_apply] at hbd2
      exact mul_le_mul_of_nonneg_left hbd2 (sub_nonneg.mpr ht_le)
    have hint :
        IntervalIntegrable (fun t ↦ (x + h - t) * M₂) MeasureTheory.volume x (x + h) :=
      (Continuous.mul (continuous_const.sub continuous_id)
        continuous_const).intervalIntegrable _ _
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le hxlt.le
      (Eventually.of_forall fun t ht ↦
        hbd t (Ioc_subset_Icc_self.trans (uIcc_of_le hxlt.le).symm.subset ht)) hint
    have hcalc : (∫ t in x..(x + h), (x + h - t) * M₂) = (h ^ 2 / 2) * M₂ := by
      rw [intervalIntegral.integral_mul_const]
      congr 1
      rw [intervalIntegral.integral_comp_sub_left (fun t ↦ t) (x + h),
        sub_self, add_sub_cancel_left,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ ↦ t * t / 2) (f' :=
          fun t ↦ t)
          (fun t _ ↦ by
            simpa [two_mul] using ((hasDerivAt_id t).mul (hasDerivAt_id t)).div_const 2)
          (continuous_id.intervalIntegrable 0 h)]
      ring
    exact hnorm.trans_eq hcalc
  have hmul : h * ‖_root_.deriv f x‖ ≤
      2 * ‖f.toBoundedContinuousFunction 0 (by decide)‖ + (h ^ 2 / 2) * M₂ := by
    have hsplit : h • _root_.deriv f x =
        f (x + h) - f x - (f (x + h) - (f x + h • _root_.deriv f x)) := by abel
    have hbd0_xh := (f.toBoundedContinuousFunction 0 (by decide)).norm_coe_le_norm (x + h)
    have hbd0_x := (f.toBoundedContinuousFunction 0 (by decide)).norm_coe_le_norm x
    simp only [toBoundedContinuousFunction_apply, iteratedDeriv_zero] at hbd0_xh hbd0_x
    calc h * ‖_root_.deriv f x‖ = ‖h • _root_.deriv f x‖ := by
          rw [norm_smul, Real.norm_of_nonneg hh.le]
      _ = ‖f (x + h) - f x - (f (x + h) - (f x + h • _root_.deriv f x))‖ := by
          conv_lhs => rw [hsplit]
      _ ≤ ‖f (x + h) - f x‖ + ‖f (x + h) - (f x + h • _root_.deriv f x)‖ := norm_sub_le _ _
      _ ≤ (‖f (x + h)‖ + ‖f x‖) + (h ^ 2 / 2) * M₂ := add_le_add (norm_sub_le _ _) hnorm_rem
      _ ≤ 2 * ‖f.toBoundedContinuousFunction 0 (by decide)‖ + (h ^ 2 / 2) * M₂ := by linarith
  calc ‖_root_.deriv f x‖ ≤ (2 * ‖f.toBoundedContinuousFunction 0 (by decide)‖ +
        (h ^ 2 / 2) * M₂) / h := (le_div_iff₀' hh).mpr hmul
    _ = (2 / h) * ‖f.toBoundedContinuousFunction 0 (by decide)‖ + (h / 2) * M₂ := by field_simp

/-- **Landau's inequality** on `ℝ`: for `f : ContDiffBounded 2 E`,
`⨆ x, ‖deriv f x‖ ≤ 2 * √(‖f‖_∞ * ‖f''‖_∞)`. -/
theorem norm_deriv_le_two_mul_sqrt [CompleteSpace E] (f : ContDiffBounded 2 E) :
    ⨆ x : ℝ, ‖_root_.deriv f x‖ ≤
      2 * Real.sqrt (‖f.toBoundedContinuousFunction 0 (by decide)‖ *
        ‖f.toBoundedContinuousFunction 2 (by decide)‖) := by
  let M₀ := ‖f.toBoundedContinuousFunction 0 (by decide)‖
  let M₂ := ‖f.toBoundedContinuousFunction 2 (by decide)‖
  have hM₀ : 0 ≤ M₀ := norm_nonneg _
  have hM₂ : 0 ≤ M₂ := norm_nonneg _
  refine ciSup_le fun x ↦ ?_
  rcases eq_or_lt_of_le hM₀ with h0 | h0pos
  · have hf0 : f = 0 := by
      ext y
      have hy := (f.toBoundedContinuousFunction 0 (by decide)).norm_coe_le_norm y
      simp only [toBoundedContinuousFunction_apply, iteratedDeriv_zero] at hy
      exact norm_eq_zero.mp (le_antisymm (hy.trans_eq h0.symm) (norm_nonneg _))
    rw [hf0, coe_zero, deriv_zero, Pi.zero_apply, norm_zero]; positivity
  · rcases eq_or_lt_of_le hM₂ with h2 | h2pos
    · have hle0 : ‖_root_.deriv f x‖ ≤ 0 := by
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        have hstep := f.norm_deriv_le_two_mul_inv_add (div_pos (mul_pos zero_lt_two h0pos) hε) x
        change ‖_root_.deriv f x‖ ≤ (2 / (2 * M₀ / ε)) * M₀ + ((2 * M₀ / ε) / 2) * M₂ at hstep
        rw [← h2, mul_zero, add_zero,
          show (2 / (2 * M₀ / ε)) * M₀ = ε from by field_simp] at hstep
        linarith
      exact hle0.trans (mul_nonneg zero_le_two (Real.sqrt_nonneg _))
    · have hh : 0 < 2 * Real.sqrt (M₀ / M₂) :=
        mul_pos zero_lt_two (Real.sqrt_pos.mpr (div_pos h0pos h2pos))
      have hstep := f.norm_deriv_le_two_mul_inv_add hh x
      change ‖_root_.deriv f x‖ ≤ (2 / (2 * Real.sqrt (M₀ / M₂))) * M₀ +
        ((2 * Real.sqrt (M₀ / M₂)) / 2) * M₂ at hstep
      have hcalc : (2 / (2 * Real.sqrt (M₀ / M₂))) * M₀ +
          ((2 * Real.sqrt (M₀ / M₂)) / 2) * M₂ = 2 * Real.sqrt (M₀ * M₂) := by
        have hs₀ : Real.sqrt M₀ ≠ 0 := (Real.sqrt_pos.mpr h0pos).ne'
        have hs₂ : Real.sqrt M₂ ≠ 0 := (Real.sqrt_pos.mpr h2pos).ne'
        have hsq₀ : Real.sqrt M₀ * Real.sqrt M₀ = M₀ := Real.mul_self_sqrt hM₀
        have hsq₂ : Real.sqrt M₂ * Real.sqrt M₂ = M₂ := Real.mul_self_sqrt hM₂
        rw [Real.sqrt_div hM₀, Real.sqrt_mul hM₀]
        have h1 : (2 / (2 * (Real.sqrt M₀ / Real.sqrt M₂))) * M₀ =
            Real.sqrt M₀ * Real.sqrt M₂ := by
          conv_lhs => arg 2; rw [← hsq₀]
          field_simp [hs₀, hs₂]
        have h2' : ((2 * (Real.sqrt M₀ / Real.sqrt M₂)) / 2) * M₂ =
            Real.sqrt M₀ * Real.sqrt M₂ := by
          conv_lhs => arg 2; rw [← hsq₂]
          field_simp [hs₀, hs₂]
        rw [h1, h2', two_mul]
      exact hstep.trans_eq hcalc

/-- **Landau's inequality** in terms of supremum norms of `f` and `iteratedDeriv 2 f`. -/
theorem iSup_norm_deriv_le_two_mul_sqrt [CompleteSpace E] (f : ContDiffBounded 2 E) :
    ⨆ x : ℝ, ‖_root_.deriv f x‖ ≤
      2 * Real.sqrt ((⨆ x : ℝ, ‖f x‖) * (⨆ x : ℝ, ‖iteratedDeriv 2 f x‖)) := by
  have h0 := f.iSup_norm_iteratedDeriv_eq_norm_toBCF (j := 0) (by decide)
  have h2 := f.iSup_norm_iteratedDeriv_eq_norm_toBCF (j := 2) (by decide)
  simp only [iteratedDeriv_zero] at h0; rw [h0, h2]; exact f.norm_deriv_le_two_mul_sqrt

end Landau

section Ascoli

private lemma sum_ciSup_le_of_forall {N : ℕ} {a : Fin N → ℝ → ℝ} {M : ℝ}
    (ha0 : ∀ j x, 0 ≤ a j x) (hsum : ∀ x : Fin N → ℝ, ∑ j, a j (x j) ≤ M) :
    ∑ j : Fin N, ⨆ y : ℝ, a j y ≤ M := by
  rcases eq_or_ne N 0 with rfl | hN
  · simpa using hsum (fun _ ↦ 0)
  have hbdd : ∀ j : Fin N, BddAbove (Set.range (a j)) := fun j ↦ by
    refine ⟨M, ?_⟩
    rintro _ ⟨y, rfl⟩
    let x₀ : Fin N → ℝ := fun i ↦ if i = j then y else 0
    have hle := Finset.single_le_sum (fun i _ ↦ ha0 i (x₀ i)) (Finset.mem_univ j)
    simpa only [x₀, ↓reduceIte] using hle.trans (hsum x₀)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hex : ∀ j : Fin N, ∃ y : ℝ, (⨆ z : ℝ, a j z) - ε / (N + 1 : ℝ) < a j y :=
    fun j ↦ exists_lt_of_lt_ciSup (sub_lt_self _ (by positivity))
  choose x hx using hex
  have hne : (Finset.univ : Finset (Fin N)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hN⟩⟩
  have h1 : (∑ j : Fin N, ⨆ z : ℝ, a j z) - N * (ε / (N + 1 : ℝ)) <
      ∑ j : Fin N, a j (x j) := by
    calc (∑ j : Fin N, ⨆ z : ℝ, a j z) - N * (ε / (N + 1 : ℝ))
          = ∑ j : Fin N, ((⨆ z : ℝ, a j z) - ε / (N + 1 : ℝ)) := by
            simp [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      _ < ∑ j : Fin N, a j (x j) := Finset.sum_lt_sum_of_nonempty hne fun j _ ↦ hx j
  have h2 : (N : ℝ) * (ε / (N + 1 : ℝ)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity : (0 : ℝ) < N + 1)]
    nlinarith [Nat.cast_nonneg (α := ℝ) N]
  linarith [hsum x]

/-- **Sequential local $C^m$ Arzelà--Ascoli compactness**: any bounded sequence in
`ContDiffBounded (m + 1) ℝ` admits a subsequence `u ∘ φ` converging uniformly on every
compact subset of `ℝ` (with derivatives up to order `m`) to a limit `v : ContDiffBounded m ℝ`
with `‖v‖ ≤ M`. -/
theorem exists_subseq_tendstoUniformlyOn_of_bdd {m : ℕ}
    {u : ℕ → ContDiffBounded (m + 1) ℝ} {M : ℝ} (hM : ∀ n, ‖u n‖ ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v : ContDiffBounded m ℝ, ‖v‖ ≤ M ∧
      ∀ j ≤ m, ∀ K : Set ℝ, IsCompact K →
        TendstoUniformlyOn (fun n x ↦ iteratedDeriv j (u (φ n)) x)
          (iteratedDeriv j v) atTop K := by
  have hM0 : 0 ≤ M := (norm_nonneg (u 0)).trans (hM 0)
  let Gfun (n : ℕ) (x : ℝ) (j : Fin (m + 1)) : ℝ := iteratedDeriv j.1 (u n) x
  have hLip : ∀ x y n, dist (Gfun n x) (Gfun n y) ≤ M * dist x y := fun x y n ↦ by
    rw [dist_pi_le_iff (mul_nonneg hM0 dist_nonneg)]
    intro j
    have hj1 : j.1 + 1 ≤ m + 1 := Nat.succ_le_of_lt j.2
    have hdiff : ∀ z ∈ (Set.univ : Set ℝ), DifferentiableAt ℝ (iteratedDeriv j.1 (u n)) z :=
      fun z _ ↦ ((u n).contDiff.differentiable_iteratedDeriv j.1
        (by exact_mod_cast j.2)).differentiableAt
    have hbd : ∀ z ∈ (Set.univ : Set ℝ), ‖_root_.deriv (iteratedDeriv j.1 (u n)) z‖ ≤ M :=
      fun z _ ↦ by
        rw [← iteratedDeriv_succ]; exact ((u n).norm_iteratedDeriv_le hj1 z).trans (hM n)
    simpa only [Gfun, Real.dist_eq, Real.norm_eq_abs] using
      Convex.norm_image_sub_le_of_norm_deriv_le hdiff hbd convex_univ (mem_univ y) (mem_univ x)
  let G : ℕ → C(ℝ, Fin (m + 1) → ℝ) := fun n ↦
    ⟨Gfun n, continuous_pi fun j ↦ (u n).continuous_iteratedDeriv (Nat.le_of_lt j.2)⟩
  let Q : Set (Fin (m + 1) → ℝ) := Set.pi Set.univ fun _ ↦ Metric.closedBall (0 : ℝ) M
  have hequi : Equicontinuous Gfun :=
    Metric.equicontinuous_of_continuity_modulus (fun t : ℝ ↦ M * t)
      ((continuous_const.mul continuous_id).tendsto 0 |>.trans_eq (by simp)) Gfun hLip
  obtain ⟨g, -, φ, hφ, hlim⟩ := (ArzelaAscoli.isCompact_closure_range_of_equicontinuous
    (f := G) hequi fun x ↦ ⟨Q, isCompact_univ_pi fun _ ↦ isCompact_closedBall 0 M,
      fun n j _ ↦ by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact ((u n).norm_iteratedDeriv_le (Nat.le_of_lt j.2) x).trans (hM n)⟩).tendsto_subseq
    (fun n ↦ subset_closure (mem_range_self n))
  have hloc := ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp hlim
  rw [tendstoLocallyUniformly_iff_forall_isCompact] at hloc
  have hunif_coord : ∀ (j : Fin (m + 1)) (K : Set ℝ), IsCompact K →
      TendstoUniformlyOn (fun n x ↦ iteratedDeriv j.1 (u (φ n)) x) (fun x ↦ g x j) atTop K :=
    fun j K hK ↦
      (Pi.uniformContinuous_proj (fun _ : Fin (m + 1) ↦ ℝ) j).comp_tendstoUniformlyOn
        (hloc K hK)
  have hg_hasDeriv : ∀ (j : ℕ) (hj : j + 1 ≤ m) (x : ℝ),
      HasDerivAt (fun y ↦ g y ⟨j, Nat.lt_succ_of_le (Nat.le_of_lt hj)⟩)
        (g x ⟨j + 1, Nat.lt_succ_of_le hj⟩) x := fun j hj x ↦ by
    have hunif_s : TendstoUniformlyOn (fun n y ↦ iteratedDeriv (j + 1) (u (φ n)) y)
        (fun y ↦ g y ⟨j + 1, Nat.lt_succ_of_le hj⟩) atTop (Metric.ball x 1) :=
      (hunif_coord ⟨j + 1, Nat.lt_succ_of_le hj⟩ _ (isCompact_closedBall x 1)).mono
        Metric.ball_subset_closedBall
    have hderiv_s : ∀ᶠ n in atTop, ∀ y ∈ Metric.ball x 1,
        HasDerivAt (fun z ↦ iteratedDeriv j (u (φ n)) z)
          (iteratedDeriv (j + 1) (u (φ n)) y) y :=
      Eventually.of_forall fun n y _ ↦ by
        rw [iteratedDeriv_succ]
        exact ((u (φ n)).contDiff.differentiable_iteratedDeriv j
          (by exact_mod_cast (by omega : j < m + 1))).differentiableAt.hasDerivAt
    have hpt_s : ∀ y ∈ Metric.ball x 1, Tendsto (fun n ↦ iteratedDeriv j (u (φ n)) y) atTop
        (𝓝 (g y ⟨j, Nat.lt_succ_of_le (Nat.le_of_lt hj)⟩)) := fun y _ ↦
      (hunif_coord ⟨j, Nat.lt_succ_of_le (Nat.le_of_lt hj)⟩
        {y} isCompact_singleton).tendsto_at (Set.mem_singleton y)
    exact hasDerivAt_of_tendstoUniformlyOn Metric.isOpen_ball hunif_s hderiv_s hpt_s
      (Metric.mem_ball_self zero_lt_one)
  let v0 : ℝ → ℝ := fun x ↦ g x ⟨0, Nat.succ_pos m⟩
  have hv_iter : ∀ (j : ℕ) (hj : j ≤ m) (x : ℝ),
      iteratedDeriv j v0 x = g x ⟨j, Nat.lt_succ_of_le hj⟩ := fun j ↦ by
    induction j with
    | zero => intro _ x; simp [v0]
    | succ j ih =>
      intro hj x
      rw [iteratedDeriv_succ, show iteratedDeriv j v0 =
        fun y ↦ g y ⟨j, Nat.lt_succ_of_le (Nat.le_of_lt hj)⟩ from
          funext (ih (Nat.le_of_lt hj))]
      exact (hg_hasDeriv j hj x).deriv
  have hv_contDiff : ContDiff ℝ m v0 := by
    rw [contDiff_nat_iff_iteratedDeriv]
    refine ⟨fun j hj ↦ ?_, fun j hj x ↦ ?_⟩
    · rw [show iteratedDeriv j v0 = fun x ↦ g x ⟨j, Nat.lt_succ_of_le hj⟩ from
        funext (hv_iter j hj)]
      exact (continuous_apply _).comp g.continuous
    · rw [show iteratedDeriv j v0 =
        fun y ↦ g y ⟨j, Nat.lt_succ_of_le (Nat.le_of_lt hj)⟩ from
          funext (hv_iter j (Nat.le_of_lt hj))]
      exact (hg_hasDeriv j hj x).differentiableAt
  have hv_sum : ∀ x : Fin (m + 1) → ℝ,
      ∑ j : Fin (m + 1), ‖iteratedDeriv j.1 v0 (x j)‖ ≤ M := fun x ↦ by
    have hpt : Tendsto (fun n ↦ ∑ j : Fin (m + 1), ‖iteratedDeriv j.1 (u (φ n)) (x j)‖) atTop
          (𝓝 (∑ j : Fin (m + 1), ‖iteratedDeriv j.1 v0 (x j)‖)) := by
      refine tendsto_finsetSum Finset.univ fun j _ ↦ ?_
      rw [hv_iter j.1 (Nat.lt_succ_iff.mp j.2) (x j)]
      exact ((hunif_coord j {x j} isCompact_singleton).tendsto_at
        (Set.mem_singleton (x j))).norm
    refine le_of_tendsto hpt (Eventually.of_forall fun n ↦ ?_)
    have hle1 : (∑ j : Fin (m + 1), ‖iteratedDeriv j.1 (u (φ n)) (x j)‖) ≤
        ∑ j ∈ Finset.range (m + 1), ⨆ y : ℝ, ‖iteratedDeriv j (u (φ n)) y‖ := by
      rw [← Fin.sum_univ_eq_sum_range (fun j ↦ ⨆ y : ℝ, ‖iteratedDeriv j (u (φ n)) y‖)]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hj1 : j.1 ≤ m + 1 := Nat.le_of_lt (Nat.lt_succ_of_le (Nat.lt_succ_iff.mp j.2))
      rw [(u (φ n)).iSup_norm_iteratedDeriv_eq_norm_toBCF hj1]
      simpa only [toBoundedContinuousFunction_apply] using
        ((u (φ n)).toBoundedContinuousFunction j.1 hj1).norm_coe_le_norm (x j)
    have hle2 : (∑ j ∈ Finset.range (m + 1), ⨆ y : ℝ, ‖iteratedDeriv j (u (φ n)) y‖) ≤
          ‖u (φ n)‖ := by
      rw [norm_def]
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ (m + 1)))
        fun j hj _ ↦ ?_
      rw [(u (φ n)).iSup_norm_iteratedDeriv_eq_norm_toBCF
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
      exact norm_nonneg _
    exact (hle1.trans hle2).trans (hM (φ n))
  let v : ContDiffBounded m ℝ :=
    { toFun := v0
      contDiff' := hv_contDiff
      bdd' := fun j hj ↦ ⟨M, fun y ↦ by
        let x : Fin (m + 1) → ℝ := fun _ ↦ y
        have hjf : (⟨j, Nat.lt_succ_of_le hj⟩ : Fin (m + 1)) ∈ Finset.univ := Finset.mem_univ _
        exact (Finset.single_le_sum (fun i _ ↦ norm_nonneg (iteratedDeriv i.1 v0 (x i)))
          hjf).trans (hv_sum x)⟩ }
  have hv_norm : ‖v‖ ≤ M := by
    rw [norm_def, ← Fin.sum_univ_eq_sum_range (fun j ↦ ⨆ y : ℝ, ‖iteratedDeriv j v y‖)]
    exact sum_ciSup_le_of_forall (fun _ _ ↦ norm_nonneg _) hv_sum
  refine ⟨φ, hφ, v, hv_norm, fun j hj K hK ↦ ?_⟩
  rw [show iteratedDeriv j v = fun x ↦ g x ⟨j, Nat.lt_succ_of_le hj⟩ from
    funext (hv_iter j hj)]
  exact hunif_coord ⟨j, Nat.lt_succ_of_le hj⟩ K hK

end Ascoli

end ContDiffBounded

/-- The space $C_0^k(\mathbb{R}, E)$ of $C^k$ functions `ℝ → E` whose iterated derivatives
of all orders `j ≤ k` vanish at infinity (along `cocompact ℝ`). -/
structure ContDiffZeroAtInfty (k : ℕ) (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] where
  /-- The underlying bounded `C^k` function. -/
  toContDiffBounded : ContDiffBounded k E
  /-- All iterated derivatives of order `j ≤ k` tend to `0` along `cocompact ℝ`. -/
  tendsto_zero' :
    ∀ j ≤ k, Tendsto (iteratedDeriv j toContDiffBounded) (cocompact ℝ) (𝓝 0)

namespace ContDiffZeroAtInfty

section Basic

variable {k m n j : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `FunLike` coercion of a `ContDiffZeroAtInfty k E` to a function `ℝ → E`. -/
instance instFunLike : FunLike (ContDiffZeroAtInfty k E) ℝ E where
  coe f := f.toContDiffBounded
  coe_injective f g h := by
    obtain ⟨f', _⟩ := f; obtain ⟨g', _⟩ := g; congr 1; exact DFunLike.coe_injective h

/-- Agreement between the coercion of `toContDiffBounded` and `FunLike` coercion. -/
theorem coe_toContDiffBounded (f : ContDiffZeroAtInfty k E) :
    (f.toContDiffBounded : ℝ → E) = f := rfl

/-- Extensionality by pointwise equality on `ℝ`. -/
@[ext] theorem ext {f g : ContDiffZeroAtInfty k E} (h : ∀ x : ℝ, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- Every `f : ContDiffZeroAtInfty k E` is `C^k` on `ℝ`. -/
protected theorem contDiff (f : ContDiffZeroAtInfty k E) : ContDiff ℝ k f :=
  f.toContDiffBounded.contDiff

/-- Every iterated derivative of `f : ContDiffZeroAtInfty k E` of order `j ≤ k` is
bounded on `ℝ`. -/
protected theorem bdd (f : ContDiffZeroAtInfty k E) (hj : j ≤ k) :
    ∃ C : ℝ, ∀ x : ℝ, ‖iteratedDeriv j f x‖ ≤ C :=
  f.toContDiffBounded.bdd hj

/-- Every iterated derivative of `f : ContDiffZeroAtInfty k E` of order `j ≤ k` vanishes
at infinity. -/
protected theorem tendsto_zero (f : ContDiffZeroAtInfty k E) (hj : j ≤ k) :
    Tendsto (iteratedDeriv j f) (cocompact ℝ) (𝓝 0) :=
  f.tendsto_zero' j hj

/-- Every `ContDiffZeroAtInfty k E` is continuous on `ℝ`. -/
@[fun_prop] protected theorem continuous (f : ContDiffZeroAtInfty k E) : Continuous f :=
  f.toContDiffBounded.continuous

/-- Every iterated derivative of `f : ContDiffZeroAtInfty k E` of order `j ≤ k` is
continuous. -/
@[fun_prop] theorem continuous_iteratedDeriv (f : ContDiffZeroAtInfty k E) (hj : j ≤ k) :
    Continuous (iteratedDeriv j f) :=
  f.toContDiffBounded.continuous_iteratedDeriv hj

/-- Lower the differentiability order of a `ContDiffZeroAtInfty` along `m ≤ n`. -/
@[expose] def ofLe (hmn : m ≤ n) (f : ContDiffZeroAtInfty n E) : ContDiffZeroAtInfty m E where
  toContDiffBounded := f.toContDiffBounded.ofLe hmn
  tendsto_zero' _ hj := f.tendsto_zero (hj.trans hmn)

/-- Coercion of `ContDiffZeroAtInfty.ofLe` to `ℝ → E`. -/
theorem coe_ofLe (hmn : m ≤ n) (f : ContDiffZeroAtInfty n E) :
    ((ofLe hmn f : ContDiffZeroAtInfty m E) : ℝ → E) = f := rfl

/-- Pointwise evaluation of `ContDiffZeroAtInfty.ofLe`. -/
@[simp] theorem ofLe_apply (hmn : m ≤ n) (f : ContDiffZeroAtInfty n E) (x : ℝ) :
    ofLe hmn f x = f x := rfl

/-- View `f : ContDiffZeroAtInfty k E` as a continuous function vanishing at infinity
`C₀(ℝ, E)`. -/
@[expose] def toZeroAtInftyContinuousMap (f : ContDiffZeroAtInfty k E) : C₀(ℝ, E) where
  toFun := f
  continuous_toFun := f.continuous
  zero_at_infty' := by simpa only [iteratedDeriv_zero] using f.tendsto_zero (Nat.zero_le k)

@[simp] theorem coe_toZeroAtInftyContinuousMap (f : ContDiffZeroAtInfty k E) :
    (f.toZeroAtInftyContinuousMap : ℝ → E) = f := rfl

@[simp] theorem toZeroAtInftyContinuousMap_apply (f : ContDiffZeroAtInfty k E) (x : ℝ) :
    f.toZeroAtInftyContinuousMap x = f x := rfl

end Basic

section Algebra

variable {k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Pointwise zero map in `ContDiffZeroAtInfty k E`. -/
instance instZero : Zero (ContDiffZeroAtInfty k E) where
  zero :=
    { toContDiffBounded := 0
      tendsto_zero' := fun j _ ↦ by
        simp only [ContDiffBounded.coe_zero]
        rw [show iteratedDeriv j (0 : ℝ → E) = fun _ ↦ (0 : E) from
          funext fun _ ↦ iteratedDeriv_const_zero]
        exact tendsto_const_nhds }

/-- Pointwise addition of `ContDiffZeroAtInfty` maps. -/
instance instAdd : Add (ContDiffZeroAtInfty k E) where
  add f g :=
    { toContDiffBounded := f.toContDiffBounded + g.toContDiffBounded
      tendsto_zero' := fun j hj ↦ by
        rw [funext (ContDiffBounded.iteratedDeriv_add hj f.toContDiffBounded g.toContDiffBounded)]
        simpa only [add_zero, coe_toContDiffBounded] using
          (f.tendsto_zero hj).add (g.tendsto_zero hj) }

/-- Pointwise negation of a `ContDiffZeroAtInfty` map. -/
instance instNeg : Neg (ContDiffZeroAtInfty k E) where
  neg f :=
    { toContDiffBounded := -f.toContDiffBounded
      tendsto_zero' := fun j hj ↦ by
        rw [funext (ContDiffBounded.iteratedDeriv_neg j f.toContDiffBounded)]
        simpa only [neg_zero, coe_toContDiffBounded] using (f.tendsto_zero hj).neg }

/-- Pointwise subtraction of `ContDiffZeroAtInfty` maps. -/
instance instSub : Sub (ContDiffZeroAtInfty k E) where
  sub f g :=
    { toContDiffBounded := f.toContDiffBounded - g.toContDiffBounded
      tendsto_zero' := fun j hj ↦ by
        rw [funext (ContDiffBounded.iteratedDeriv_sub hj f.toContDiffBounded g.toContDiffBounded)]
        simpa only [sub_zero, coe_toContDiffBounded] using
          (f.tendsto_zero hj).sub (g.tendsto_zero hj) }

/-- Pointwise `ℝ`-scalar multiplication on `ContDiffZeroAtInfty k E`. -/
instance instSMulReal : SMul ℝ (ContDiffZeroAtInfty k E) where
  smul c f :=
    { toContDiffBounded := c • f.toContDiffBounded
      tendsto_zero' := fun j hj ↦ by
        rw [funext (ContDiffBounded.iteratedDeriv_smul hj c f.toContDiffBounded)]
        simpa only [smul_zero, coe_toContDiffBounded] using
          (f.tendsto_zero hj).const_smul c }

/-- Pointwise `ℕ`-scalar multiplication on `ContDiffZeroAtInfty k E`. -/
instance instSMulNat : SMul ℕ (ContDiffZeroAtInfty k E) where
  smul m f := (m : ℝ) • f

/-- Pointwise `ℤ`-scalar multiplication on `ContDiffZeroAtInfty k E`. -/
instance instSMulInt : SMul ℤ (ContDiffZeroAtInfty k E) where
  smul m f := (m : ℝ) • f

/-- Coercion of `0 : ContDiffZeroAtInfty k E` to `ℝ → E`. -/
theorem coe_zero : ((0 : ContDiffZeroAtInfty k E) : ℝ → E) = 0 := rfl

@[simp] theorem zero_apply (x : ℝ) : (0 : ContDiffZeroAtInfty k E) x = 0 := rfl

/-- Coercion of `f + g` to `ℝ → E`. -/
theorem coe_add (f g : ContDiffZeroAtInfty k E) : (⇑(f + g) : ℝ → E) = ⇑f + ⇑g := rfl

@[simp] theorem add_apply (f g : ContDiffZeroAtInfty k E) (x : ℝ) : (f + g) x = f x + g x := rfl

/-- Coercion of `-f` to `ℝ → E`. -/
theorem coe_neg (f : ContDiffZeroAtInfty k E) : (⇑(-f) : ℝ → E) = -⇑f := rfl

@[simp] theorem neg_apply (f : ContDiffZeroAtInfty k E) (x : ℝ) : (-f) x = -f x := rfl

/-- Coercion of `f - g` to `ℝ → E`. -/
theorem coe_sub (f g : ContDiffZeroAtInfty k E) : (⇑(f - g) : ℝ → E) = ⇑f - ⇑g := rfl

@[simp] theorem sub_apply (f g : ContDiffZeroAtInfty k E) (x : ℝ) : (f - g) x = f x - g x := rfl

/-- Coercion of `c • f` to `ℝ → E`. -/
theorem coe_smul (c : ℝ) (f : ContDiffZeroAtInfty k E) : (⇑(c • f) : ℝ → E) = c • ⇑f := rfl

@[simp] theorem smul_apply (c : ℝ) (f : ContDiffZeroAtInfty k E) (x : ℝ) :
    (c • f) x = c • f x := rfl

/-- Pointwise additive commutative group structure on `ContDiffZeroAtInfty k E`. -/
instance instAddCommGroup : AddCommGroup (ContDiffZeroAtInfty k E) :=
  DFunLike.coe_injective.addCommGroup _ coe_zero coe_add coe_neg coe_sub
    (fun f m ↦ by ext x; exact Nat.cast_smul_eq_nsmul ℝ m (f x))
    (fun f m ↦ by ext x; exact Int.cast_smul_eq_zsmul ℝ m (f x))

/-- Pointwise `ℝ`-module structure on `ContDiffZeroAtInfty k E`. -/
instance instModule : Module ℝ (ContDiffZeroAtInfty k E) :=
  DFunLike.coe_injective.module ℝ
    ({ toFun := DFunLike.coe, map_zero' := coe_zero, map_add' := coe_add } :
      ContDiffZeroAtInfty k E →+ (ℝ → E))
    coe_smul

end Algebra

section NormedSpace

variable {k j : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Norm on `ContDiffZeroAtInfty k E`, inherited from `ContDiffBounded k E`. -/
instance instNorm : Norm (ContDiffZeroAtInfty k E) where
  norm f := ‖f.toContDiffBounded‖

/-- Definitional expansion of the norm on `ContDiffZeroAtInfty k E`. -/
theorem norm_def (f : ContDiffZeroAtInfty k E) : ‖f‖ = ‖f.toContDiffBounded‖ := rfl

/-- `NormedAddCommGroup` structure on `ContDiffZeroAtInfty k E`, inherited from
`ContDiffBounded k E`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (ContDiffZeroAtInfty k E) :=
  NormedAddCommGroup.ofCore (𝕜 := ℝ)
    { norm_nonneg := fun f ↦ norm_nonneg f.toContDiffBounded
      norm_smul := fun c f ↦ show ‖c • f.toContDiffBounded‖ = ‖c‖ * ‖f.toContDiffBounded‖ from
        norm_smul c f.toContDiffBounded
      norm_triangle := fun f g ↦
        show ‖f.toContDiffBounded + g.toContDiffBounded‖ ≤
            ‖f.toContDiffBounded‖ + ‖g.toContDiffBounded‖ from
          norm_add_le f.toContDiffBounded g.toContDiffBounded
      norm_eq_zero_iff := fun f ↦ by
        rw [norm_def, norm_eq_zero]
        exact ⟨fun h ↦ ext fun x ↦ DFunLike.congr_fun h x, fun h ↦ by subst h; rfl⟩ }

/-- `NormedSpace ℝ` structure on `ContDiffZeroAtInfty k E`. -/
instance instNormedSpace : NormedSpace ℝ (ContDiffZeroAtInfty k E) where
  norm_smul_le c f := show ‖c • f.toContDiffBounded‖ ≤ ‖c‖ * ‖f.toContDiffBounded‖ from
    norm_smul_le c f.toContDiffBounded

/-- Uniform bound `‖iteratedDeriv j f x‖ ≤ ‖f‖` for `j ≤ k` and `x : ℝ`. -/
theorem norm_iteratedDeriv_le (f : ContDiffZeroAtInfty k E) (hj : j ≤ k) (x : ℝ) :
    ‖iteratedDeriv j f x‖ ≤ ‖f‖ :=
  f.toContDiffBounded.norm_iteratedDeriv_le hj x

/-- Pointwise bound `‖f x‖ ≤ ‖f‖`. -/
theorem norm_apply_le (f : ContDiffZeroAtInfty k E) (x : ℝ) : ‖f x‖ ≤ ‖f‖ :=
  f.toContDiffBounded.norm_apply_le x

/-- The embedding `toContDiffBounded : ContDiffZeroAtInfty k E → ContDiffBounded k E` is an
isometry. -/
theorem isometry_toContDiffBounded :
    Isometry (toContDiffBounded : ContDiffZeroAtInfty k E → ContDiffBounded k E) :=
  Isometry.of_dist_eq fun _ _ ↦ rfl

/-- The image of `ContDiffZeroAtInfty k E` inside `ContDiffBounded k E` is closed. -/
theorem isClosed_range_toContDiffBounded :
    IsClosed (Set.range (toContDiffBounded :
      ContDiffZeroAtInfty k E → ContDiffBounded k E)) := by
  refine isClosed_iff_clusterPt.mpr fun f hf ↦ ?_
  rw [clusterPt_principal_iff] at hf
  have hzero : ∀ j ≤ k, Tendsto (iteratedDeriv j f) (cocompact ℝ) (𝓝 0) := fun j hj ↦ by
      refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
      obtain ⟨_, hmem, g, rfl⟩ := hf (Metric.ball f (ε / 2)) (Metric.ball_mem_nhds f (half_pos hε))
      refine (Metric.tendsto_nhds.mp (g.tendsto_zero hj) (ε / 2) (half_pos hε)).mono fun x hx ↦ ?_
      have hdiff : ‖iteratedDeriv j f x - iteratedDeriv j g x‖ < ε / 2 := by
        have h1 := (f - g.toContDiffBounded).norm_iteratedDeriv_le hj x
        rw [ContDiffBounded.iteratedDeriv_sub hj] at h1
        rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hmem
        exact h1.trans_lt hmem
      calc dist (iteratedDeriv j f x) 0 = ‖iteratedDeriv j f x‖ := dist_zero_right _
        _ ≤ ‖iteratedDeriv j f x - iteratedDeriv j g x‖ + ‖iteratedDeriv j g x‖ :=
          norm_le_norm_sub_add _ _
        _ < ε / 2 + ε / 2 := add_lt_add hdiff (by simpa [dist_zero_right] using hx)
        _ = ε := add_halves ε
  exact ⟨⟨f, hzero⟩, rfl⟩

/-- Completeness of `ContDiffZeroAtInfty k E` when `E` is complete. -/
instance instCompleteSpace [CompleteSpace E] : CompleteSpace (ContDiffZeroAtInfty k E) :=
  (completeSpace_iff_isComplete_range isometry_toContDiffBounded.isUniformInducing).mpr
    isClosed_range_toContDiffBounded.isComplete

end NormedSpace

section Maps

variable {k m n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Canonical isometric linear inclusion `ContDiffZeroAtInfty k E →L[ℝ] ContDiffBounded k E`. -/
@[expose] def toContDiffBoundedCLM : ContDiffZeroAtInfty k E →L[ℝ] ContDiffBounded k E :=
  LinearMap.mkContinuous
    { toFun := toContDiffBounded, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 fun f ↦ by simp [norm_def]

@[simp] theorem toContDiffBoundedCLM_apply (f : ContDiffZeroAtInfty k E) :
    toContDiffBoundedCLM f = f.toContDiffBounded := rfl

/-- `toContDiffBoundedCLM` is an isometry. -/
theorem isometry_toContDiffBoundedCLM :
    Isometry (toContDiffBoundedCLM (k := k) (E := E)) := isometry_toContDiffBounded

/-- Continuous linear inclusion `ContDiffZeroAtInfty k E →L[ℝ] C₀(ℝ, E)` with norm `≤ 1`. -/
@[expose] def toZeroAtInftyContinuousMapCLM : ContDiffZeroAtInfty k E →L[ℝ] C₀(ℝ, E) :=
  LinearMap.mkContinuous
    { toFun := toZeroAtInftyContinuousMap
      map_add' := fun _ _ ↦ ZeroAtInftyContinuousMap.ext fun _ ↦ rfl
      map_smul' := fun _ _ ↦ ZeroAtInftyContinuousMap.ext fun _ ↦ rfl }
    1 fun f ↦ by
      rw [one_mul, ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm,
        BoundedContinuousFunction.norm_le (norm_nonneg f)]
      exact fun x ↦ f.norm_apply_le x

@[simp] theorem toZeroAtInftyContinuousMapCLM_apply (f : ContDiffZeroAtInfty k E) :
    toZeroAtInftyContinuousMapCLM f = f.toZeroAtInftyContinuousMap := rfl

/-- Operator norm bound `‖toZeroAtInftyContinuousMapCLM‖ ≤ 1`. -/
theorem norm_toZeroAtInftyContinuousMapCLM_le_one :
    ‖(toZeroAtInftyContinuousMapCLM (k := k) (E := E))‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Isometric linear equivalence `ContDiffZeroAtInfty 0 E ≃ₗᵢ[ℝ] C₀(ℝ, E)`. -/
@[expose] def equivZeroAtInftyContinuousMap :
    ContDiffZeroAtInfty 0 E ≃ₗᵢ[ℝ] C₀(ℝ, E) where
  toFun := toZeroAtInftyContinuousMap
  invFun f :=
    { toContDiffBounded :=
        { toFun := f
          contDiff' := contDiff_zero.mpr f.continuous
          bdd' := fun j hj ↦ by
            obtain rfl : j = 0 := Nat.le_zero.mp hj
            refine ⟨‖f‖, fun x ↦ ?_⟩
            rw [iteratedDeriv_zero, ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
            exact f.toBCF.norm_coe_le_norm x }
      tendsto_zero' := fun j hj ↦ by
        obtain rfl : j = 0 := Nat.le_zero.mp hj
        rw [iteratedDeriv_zero]
        exact ZeroAtInftyContinuousMapClass.zero_at_infty f }
  left_inv _ := ext fun _ ↦ rfl
  right_inv _ := ZeroAtInftyContinuousMap.ext fun _ ↦ rfl
  map_add' _ _ := ZeroAtInftyContinuousMap.ext fun _ ↦ rfl
  map_smul' _ _ := ZeroAtInftyContinuousMap.ext fun _ ↦ rfl
  norm_map' f := by
    rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm,
      BoundedContinuousFunction.norm_eq_iSup_norm, norm_def, ContDiffBounded.norm_def,
      Finset.range_one, Finset.sum_singleton]
    simp only [iteratedDeriv_zero, ZeroAtInftyContinuousMap.toBCF_apply]
    rfl

@[simp] theorem equivZeroAtInftyContinuousMap_apply (f : ContDiffZeroAtInfty 0 E) :
    equivZeroAtInftyContinuousMap f = f.toZeroAtInftyContinuousMap := rfl

/-- Continuous linear order-lowering map
`ContDiffZeroAtInfty n E →L[ℝ] ContDiffZeroAtInfty m E` for `m ≤ n`. -/
@[expose] def ofLeCLM (hmn : m ≤ n) :
    ContDiffZeroAtInfty n E →L[ℝ] ContDiffZeroAtInfty m E :=
  LinearMap.mkContinuous
    { toFun := ofLe hmn
      map_add' := fun _ _ ↦ ext fun _ ↦ rfl
      map_smul' := fun _ _ ↦ ext fun _ ↦ rfl }
    1 fun f ↦ by
      rw [one_mul, norm_def, norm_def]
      exact ((ContDiffBounded.ofLeCLM hmn).le_opNorm f.toContDiffBounded).trans
        (mul_le_of_le_one_left (norm_nonneg _) (ContDiffBounded.norm_ofLeCLM_le_one hmn))

@[simp] theorem ofLeCLM_apply (hmn : m ≤ n) (f : ContDiffZeroAtInfty n E) :
    ofLeCLM hmn f = ofLe hmn f := rfl

/-- Operator norm bound `‖ofLeCLM hmn‖ ≤ 1`. -/
theorem norm_ofLeCLM_le_one (hmn : m ≤ n) : ‖(ofLeCLM (E := E) hmn)‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Differentiation `f ↦ deriv f` from `ContDiffZeroAtInfty (k + 1) E` to
`ContDiffZeroAtInfty k E`. -/
@[expose] def deriv (f : ContDiffZeroAtInfty (k + 1) E) : ContDiffZeroAtInfty k E where
  toContDiffBounded := f.toContDiffBounded.deriv
  tendsto_zero' j hj := by
    rw [funext (f.toContDiffBounded.iteratedDeriv_deriv j)]
    exact f.tendsto_zero (Nat.add_le_add_right hj 1)

@[simp] theorem coe_deriv (f : ContDiffZeroAtInfty (k + 1) E) :
    (f.deriv : ℝ → E) = _root_.deriv f := rfl

/-- Pointwise evaluation of `ContDiffZeroAtInfty.deriv`. -/
theorem deriv_apply (f : ContDiffZeroAtInfty (k + 1) E) (x : ℝ) :
    f.deriv x = _root_.deriv f x := rfl

/-- Differentiation as a continuous linear map
`ContDiffZeroAtInfty (k + 1) E →L[ℝ] ContDiffZeroAtInfty k E` with norm `≤ 1`. -/
@[expose] def derivCLM (k : ℕ) :
    ContDiffZeroAtInfty (k + 1) E →L[ℝ] ContDiffZeroAtInfty k E :=
  LinearMap.mkContinuous
    { toFun := ContDiffZeroAtInfty.deriv
      map_add' := fun f g ↦ ext fun x ↦
        congrArg (fun h : ContDiffBounded k E ↦ h x)
          ((ContDiffBounded.derivCLM k).map_add f.toContDiffBounded g.toContDiffBounded)
      map_smul' := fun c f ↦ ext fun x ↦
        congrArg (fun h : ContDiffBounded k E ↦ h x)
          ((ContDiffBounded.derivCLM k).map_smul c f.toContDiffBounded) }
    1 fun f ↦ by
      rw [one_mul, norm_def, norm_def]
      exact ((ContDiffBounded.derivCLM k).le_opNorm f.toContDiffBounded).trans
        (mul_le_of_le_one_left (norm_nonneg _) (ContDiffBounded.norm_derivCLM_le_one k))

@[simp] theorem derivCLM_apply (f : ContDiffZeroAtInfty (k + 1) E) :
    derivCLM k f = f.deriv := rfl

/-- Operator norm bound `‖derivCLM k‖ ≤ 1`. -/
theorem norm_derivCLM_le_one (k : ℕ) : ‖(derivCLM (E := E) k)‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Pointwise evaluation `f ↦ f x` as a continuous linear map `ContDiffZeroAtInfty k E →L[ℝ] E`. -/
@[expose] def evalCLM (x : ℝ) : ContDiffZeroAtInfty k E →L[ℝ] E :=
  (ContDiffBounded.evalCLM x).comp toContDiffBoundedCLM

@[simp] theorem evalCLM_apply (x : ℝ) (f : ContDiffZeroAtInfty k E) : evalCLM x f = f x := rfl

/-- Operator norm bound `‖evalCLM x‖ ≤ 1`. -/
theorem norm_evalCLM_le_one (x : ℝ) : ‖(evalCLM (k := k) (E := E) x)‖ ≤ 1 := by
  have h1 : ‖toContDiffBoundedCLM (k := k) (E := E)‖ ≤ 1 :=
    LinearMap.mkContinuous_norm_le _ zero_le_one _
  have h2 : ‖ContDiffBounded.evalCLM (k := k) (E := E) x‖ ≤ 1 :=
    ContDiffBounded.norm_evalCLM_le_one x
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul h2 h1 (norm_nonneg _) zero_le_one).trans (by norm_num))

end Maps

section Compactness

private lemma abs_le_sSup_Icc {R : ℝ} {b : ℝ → ℝ} (hb : Continuous b)
    (hsupp : ∀ x : ℝ, R < |x| → b x = 0) (x : ℝ) :
    |b x| ≤ sSup ((fun y ↦ |b y|) '' Set.Icc (-max R 0) (max R 0)) := by
  have hK : IsCompact (Set.Icc (-max R 0) (max R 0)) := isCompact_Icc
  by_cases hx : x ∈ Set.Icc (-max R 0) (max R 0)
  · exact le_csSup (hK.image hb.abs).bddAbove ⟨x, hx, rfl⟩
  · have hgt : R < |x| := by
      by_contra hle; push Not at hle; exact hx (abs_le.mp (hle.trans (le_max_left R 0)))
    rw [hsupp x hgt, abs_zero]
    exact (abs_nonneg (b 0)).trans (le_csSup (hK.image hb.abs).bddAbove ⟨0, by simp, rfl⟩)

/-- Multiplication by a continuous compactly supported function `b : ℝ → ℝ` (vanishing for
`|x| > R`) as a continuous linear map
`ContDiffZeroAtInfty (k + 1) ℝ →L[ℝ] C₀(ℝ, ℝ)`. -/
@[expose] def mulCompactSupportCLM {k : ℕ} {R : ℝ} (b : ℝ → ℝ) (hb : Continuous b)
    (hsupp : ∀ x : ℝ, R < |x| → b x = 0) :
    ContDiffZeroAtInfty (k + 1) ℝ →L[ℝ] C₀(ℝ, ℝ) :=
  let K : Set ℝ := Set.Icc (-max R 0) (max R 0)
  let M : ℝ := sSup ((fun x ↦ |b x|) '' K)
  have hK : IsCompact K := isCompact_Icc
  have hM_nonneg : 0 ≤ M :=
    (abs_nonneg (b 0)).trans (le_csSup (hK.image hb.abs).bddAbove ⟨0, by simp [K], rfl⟩)
  LinearMap.mkContinuous
    { toFun := fun f ↦
        { toFun := fun x ↦ b x * f x
          continuous_toFun := hb.mul f.continuous
          zero_at_infty' := by
            refine _root_.tendsto_nhds.mpr fun s _ hs0 ↦
              mem_cocompact.mpr ⟨K, hK, fun x hx ↦ ?_⟩
            have hgt : R < |x| := by
              by_contra hle; push Not at hle; exact hx (abs_le.mp (hle.trans (le_max_left R 0)))
            simpa only [mem_preimage, hsupp x hgt, zero_mul] using hs0 }
      map_add' := fun _ _ ↦ ZeroAtInftyContinuousMap.ext fun _ ↦ mul_add _ _ _
      map_smul' := fun c f ↦ ZeroAtInftyContinuousMap.ext fun x ↦ by
        change b x * (c • f) x = (c • (fun y ↦ b y * f y)) x
        rw [smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]; ring }
    M fun f ↦ by
      rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm,
        BoundedContinuousFunction.norm_le (mul_nonneg hM_nonneg (norm_nonneg f))]
      intro x
      change |b x * f x| ≤ M * ‖f‖
      rw [abs_mul]
      by_cases hx : x ∈ K
      · exact mul_le_mul (le_csSup (hK.image hb.abs).bddAbove ⟨x, hx, rfl⟩)
          (f.norm_apply_le x) (abs_nonneg _) hM_nonneg
      · have hgt : R < |x| := by
          by_contra hle; push Not at hle; exact hx (abs_le.mp (hle.trans (le_max_left R 0)))
        rw [hsupp x hgt, abs_zero, zero_mul]
        exact mul_nonneg hM_nonneg (norm_nonneg f)

@[simp] theorem mulCompactSupportCLM_apply {k : ℕ} {R : ℝ} (b : ℝ → ℝ)
    (hb : Continuous b) (hsupp : ∀ x : ℝ, R < |x| → b x = 0)
    (f : ContDiffZeroAtInfty (k + 1) ℝ) (x : ℝ) :
    mulCompactSupportCLM b hb hsupp f x = b x * f x := rfl

/-- Multiplication by a continuous compactly supported function `b : ℝ → ℝ` is a compact
operator from `ContDiffZeroAtInfty (k + 1) ℝ` to `C₀(ℝ, ℝ)`. -/
theorem isCompactOperator_mulCompactSupportCLM {k : ℕ} {R : ℝ} (b : ℝ → ℝ)
    (hb : Continuous b) (hsupp : ∀ x : ℝ, R < |x| → b x = 0) :
    IsCompactOperator (mulCompactSupportCLM (k := k) b hb hsupp) := by
  let T : ContDiffZeroAtInfty (k + 1) ℝ →L[ℝ] C₀(ℝ, ℝ) := mulCompactSupportCLM b hb hsupp
  change IsCompactOperator (T : ContDiffZeroAtInfty (k + 1) ℝ →ₗ[ℝ] C₀(ℝ, ℝ))
  rw [isCompactOperator_iff_isCompact_closure_image_closedBall
    (T : ContDiffZeroAtInfty (k + 1) ℝ →ₗ[ℝ] C₀(ℝ, ℝ)) zero_lt_one]
  let K : Set ℝ := Set.Icc (-max R 0) (max R 0)
  have hK : IsCompact K := isCompact_Icc
  have _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let M : ℝ := sSup ((fun x ↦ |b x|) '' K)
  have hM_nonneg : 0 ≤ M :=
    (abs_nonneg (b 0)).trans (le_csSup (hK.image hb.abs).bddAbove ⟨0, by simp [K], rfl⟩)
  let B : Set C₀(ℝ, ℝ) :=
    (T : ContDiffZeroAtInfty (k + 1) ℝ →ₗ[ℝ] C₀(ℝ, ℝ)) '' Metric.closedBall 0 1
  let res (g : C₀(ℝ, ℝ)) : K →ᵇ ℝ :=
    BoundedContinuousFunction.mkOfCompact
      ⟨fun x : K ↦ g x.1, g.continuous.comp continuous_subtype_val⟩
  let BK : Set (K →ᵇ ℝ) := res '' B
  have hBK_comp : IsCompact (closure BK) := by
    refine BoundedContinuousFunction.arzela_ascoli (Metric.closedBall (0 : ℝ) M)
      (isCompact_closedBall 0 M) BK ?_ ?_
    · rintro _ x ⟨g, ⟨f, hf, rfl⟩, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
      change |b x.1 * f x.1| ≤ M
      rw [abs_mul]; rw [Metric.mem_closedBall, dist_zero_right] at hf
      exact (mul_le_mul (abs_le_sSup_Icc hb hsupp x.1) ((f.norm_apply_le x.1).trans hf)
        (abs_nonneg _) hM_nonneg).trans (mul_one M).le
    · simp_rw [Equicontinuous, Metric.equicontinuousAt_iff_pair]
      intro x₀ ε hε
      obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ :=
        Metric.uniformContinuousOn_iff.mp (hK.uniformContinuousOn_of_continuous hb.continuousOn)
          (ε / 2) (half_pos hε)
      let δ : ℝ := min δ₁ (ε / (2 * (M + 1)))
      have hδ : 0 < δ := lt_min hδ₁ (div_pos hε (by positivity))
      refine ⟨Metric.ball x₀ (δ / 2), Metric.ball_mem_nhds x₀ (half_pos hδ),
        fun y hy z hz ⟨_, g, ⟨f, hf, hfg⟩, hgres⟩ ↦ ?_⟩
      subst hgres; subst hfg
      rw [Metric.mem_closedBall, dist_zero_right] at hf
      have hyz : dist y.1 z.1 < δ :=
        (dist_triangle_right y.1 z.1 x₀.1).trans_lt
          ((add_lt_add (Metric.mem_ball.mp hy) (Metric.mem_ball.mp hz)).trans_eq (add_halves δ))
      have hbyz : |b y.1 - b z.1| < ε / 2 :=
        hδ₁_spec y.1 y.2 z.1 z.2 (hyz.trans_le (min_le_left _ _))
      have hfyz : |f y.1 - f z.1| ≤ ‖f‖ * dist y.1 z.1 := by
        have hdiff : ∀ t ∈ (Set.univ : Set ℝ), DifferentiableAt ℝ f t := fun t _ ↦
          (f.contDiff.differentiable_iteratedDeriv 0 (by norm_cast; omega)).differentiableAt
        have hbd : ∀ t ∈ (Set.univ : Set ℝ), ‖_root_.deriv f t‖ ≤ ‖f‖ := fun t _ ↦ by
          rw [← iteratedDeriv_one]
          exact f.norm_iteratedDeriv_le (Nat.succ_le_succ (Nat.zero_le k)) t
        simpa only [Real.norm_eq_abs, Real.dist_eq] using
          Convex.norm_image_sub_le_of_norm_deriv_le hdiff hbd convex_univ (mem_univ z.1)
            (mem_univ y.1)
      have h1 : |b y.1 - b z.1| * |f y.1| < ε / 2 :=
        (mul_le_mul_of_nonneg_left ((f.norm_apply_le y.1).trans hf) (abs_nonneg _)).trans_lt
          (by simpa using hbyz)
      have h2 : |b z.1| * |f y.1 - f z.1| < ε / 2 := by
        have hfz : |f y.1 - f z.1| < ε / (2 * (M + 1)) :=
          (hfyz.trans (mul_le_of_le_one_left dist_nonneg hf)).trans_lt
            (hyz.trans_le (min_le_right _ _))
        calc |b z.1| * |f y.1 - f z.1| ≤ M * |f y.1 - f z.1| :=
              mul_le_mul_of_nonneg_right (abs_le_sSup_Icc hb hsupp z.1) (abs_nonneg _)
          _ < (M + 1) * (ε / (2 * (M + 1))) := by
              rcases eq_or_lt_of_le hM_nonneg with hM0 | hMpos
              · rw [← hM0, zero_mul]; positivity
              · exact (mul_lt_mul_of_pos_left hfz hMpos).trans_le
                  (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
          _ = ε / 2 := by field_simp
      change |b y.1 * f y.1 - b z.1 * f z.1| < ε
      have htri : |b y.1 * f y.1 - b z.1 * f z.1| ≤
          |b y.1 - b z.1| * |f y.1| + |b z.1| * |f y.1 - f z.1| := by
        calc |b y.1 * f y.1 - b z.1 * f z.1|
              = |(b y.1 - b z.1) * f y.1 + b z.1 * (f y.1 - f z.1)| := by ring_nf
          _ ≤ |(b y.1 - b z.1) * f y.1| + |b z.1 * (f y.1 - f z.1)| := abs_add_le _ _
          _ = |b y.1 - b z.1| * |f y.1| + |b z.1| * |f y.1 - f z.1| := by rw [abs_mul, abs_mul]
      exact (htri.trans_lt (add_lt_add h1 h2)).trans_eq (add_halves ε)
  have hB_tb : TotallyBounded B := by
    rw [Metric.totallyBounded_iff]
    intro ε hε
    obtain ⟨tK, htK_sub, htK_fin, htK_cov⟩ :=
      Metric.finite_approx_of_totallyBounded (hBK_comp.totallyBounded.subset subset_closure) ε hε
    have hex : ∀ h : K →ᵇ ℝ, ∃ g : C₀(ℝ, ℝ), h ∈ BK → g ∈ B ∧ res g = h := fun h ↦ by
        by_cases hh : h ∈ BK
        · obtain ⟨g, hgB, rfl⟩ := hh; exact ⟨g, fun _ ↦ ⟨hgB, rfl⟩⟩
        · exact ⟨0, fun h' ↦ absurd h' hh⟩
    choose g_of hg_of using hex
    refine ⟨g_of '' tK, htK_fin.image g_of, fun g hgB ↦ ?_⟩
    obtain ⟨h, hh_mem, hgh⟩ := mem_iUnion₂.mp (htK_cov (mem_image_of_mem res hgB))
    refine mem_iUnion₂.mpr ⟨g_of h, mem_image_of_mem g_of hh_mem, ?_⟩
    obtain ⟨hg0B, hg0_eq⟩ := hg_of h (htK_sub hh_mem)
    have _ : Nonempty K := ⟨0, by simp [K]⟩
    have hdist_eq : dist g (g_of h) = dist (res g) (res (g_of h)) := by
      rw [dist_eq_norm, dist_eq_norm, ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm,
        BoundedContinuousFunction.norm_eq_iSup_norm, BoundedContinuousFunction.norm_eq_iSup_norm]
      refine le_antisymm (ciSup_le fun x ↦ ?_) (ciSup_le fun x ↦ ?_)
      · by_cases hx : x ∈ K
        · have hpt : ‖(g - g_of h).toBCF x‖ = ‖(res g - res (g_of h)) ⟨x, hx⟩‖ := rfl
          rw [hpt]
          exact (res g - res (g_of h)).norm_coe_le_norm ⟨x, hx⟩ |>.trans_eq
            (BoundedContinuousFunction.norm_eq_iSup_norm _)
        · have hgt : R < |x| := by
            by_contra hle; push Not at hle; exact hx (abs_le.mp (hle.trans (le_max_left R 0)))
          obtain ⟨f₁, _, hf₁⟩ := hgB
          obtain ⟨f₂, _, hf₂⟩ := hg0B
          rw [← hf₁, ← hf₂]
          simp only [_root_.sub_apply, ZeroAtInftyContinuousMap.toBCF_apply,
            ContinuousLinearMap.coe_coe, T, mulCompactSupportCLM_apply,
            hsupp x hgt, zero_mul, sub_self, norm_zero]
          exact Real.iSup_nonneg fun _ ↦ norm_nonneg _
      · have hpt : ‖(res g - res (g_of h)) x‖ = ‖(g - g_of h).toBCF x.1‖ := rfl
        rw [hpt]
        exact (g - g_of h).toBCF.norm_coe_le_norm x.1 |>.trans_eq
          (BoundedContinuousFunction.norm_eq_iSup_norm _)
    simpa only [Metric.mem_ball, hdist_eq, hg0_eq] using hgh
  exact hB_tb.closure.isCompact_of_isClosed isClosed_closure

/-- Multiplication by a continuous compactly supported function `b : ℝ → ℝ` as a compact
operator `ContDiffZeroAtInfty (k + 1) ℝ →L[ℝ] ContDiffZeroAtInfty 0 ℝ`. -/
@[expose] def mulCompactSupportZeroCLM {k : ℕ} {R : ℝ} (b : ℝ → ℝ) (hb : Continuous b)
    (hsupp : ∀ x : ℝ, R < |x| → b x = 0) :
    ContDiffZeroAtInfty (k + 1) ℝ →L[ℝ] ContDiffZeroAtInfty 0 ℝ :=
  (equivZeroAtInftyContinuousMap.symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
    (mulCompactSupportCLM b hb hsupp)

@[simp] theorem mulCompactSupportZeroCLM_apply {k : ℕ} {R : ℝ} (b : ℝ → ℝ)
    (hb : Continuous b) (hsupp : ∀ x : ℝ, R < |x| → b x = 0)
    (f : ContDiffZeroAtInfty (k + 1) ℝ) (x : ℝ) :
    mulCompactSupportZeroCLM b hb hsupp f x = b x * f x := rfl

/-- Multiplication by a continuous compactly supported function `b : ℝ → ℝ` is a compact
operator from `ContDiffZeroAtInfty (k + 1) ℝ` to `ContDiffZeroAtInfty 0 ℝ`. -/
theorem isCompactOperator_mulCompactSupportZeroCLM {k : ℕ} {R : ℝ} (b : ℝ → ℝ)
    (hb : Continuous b) (hsupp : ∀ x : ℝ, R < |x| → b x = 0) :
    IsCompactOperator (mulCompactSupportZeroCLM (k := k) b hb hsupp) := by
  change IsCompactOperator
    (⇑(equivZeroAtInftyContinuousMap.symm.toContinuousLinearEquiv.toContinuousLinearMap) ∘
      ⇑(mulCompactSupportCLM (k := k) b hb hsupp))
  exact (isCompactOperator_mulCompactSupportCLM b hb hsupp).clm_comp _

end Compactness

end ContDiffZeroAtInfty

end PaperLib
