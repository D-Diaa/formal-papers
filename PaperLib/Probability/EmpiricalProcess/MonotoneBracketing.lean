/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.EmpiricalProcess.L2Bracketing
public import Mathlib.Topology.EMetricSpace.BoundedVariation

import PaperLib.Probability.EmpiricalProcess.LinearSubgraph
import Mathlib.Analysis.BoundedVariation
import TauCeti.Probability.Quantile

/-!
# Quantile-Grid Bracketing for Monotone and Bounded-Variation Classes

This module develops measure-independent finite $L^1(P)$ and $L^2(P)$ bracketing entropy bounds
for bounded monotone, antitone, and bounded-variation function classes on $\mathbb{R}$ and on
compact intervals $[c, d]$, without assuming atomlessness of the finite Borel measure $P$. As
applications, it establishes unconditional Blum–DeHardt Glivenko–Cantelli theorems and a mixed
atomic-continuous separation theorem contrasting monotone and bounded-variation classes against
finite-set indicators.

All results are proved under standard Lean axioms.

## Main definitions

- `PaperLib.ProbabilityTheory.monotoneBoundedClass`: monotone functions
  $f : \mathbb{R} \to [a, b]$.
- `PaperLib.ProbabilityTheory.antitoneBoundedClass`: antitone functions
  $f : \mathbb{R} \to [a, b]$.
- `PaperLib.ProbabilityTheory.boundedVariationClass`: bounded functions
  $f : \mathbb{R} \to [-M, M]$ of total variation at most $V \ge 0$ on $\mathbb{R}$.
- `PaperLib.ProbabilityTheory.monotoneOnIccBoundedClass`: functions monotone on $[c, d]$ with
  values in $[a, b]$ on $[c, d]$ and vanishing outside $[c, d]$.
- `PaperLib.ProbabilityTheory.boundedVariationOnIccClass`: functions bounded by $M$ with
  variation at most $V \ge 0$ on $[c, d]$ and vanishing outside $[c, d]$.

## Main results

- `PaperLib.ProbabilityTheory.bracketingNumber_monotoneBoundedClass_le`,
  `PaperLib.ProbabilityTheory.bracketingNumberL2_monotoneBoundedClass_le`: measure-independent
  finite $L^1(P)$ and $L^2(P)$ quantile-grid bracketing bounds for monotone functions.
- `PaperLib.ProbabilityTheory.bracketingNumber_antitoneBoundedClass_le`,
  `PaperLib.ProbabilityTheory.bracketingNumberL2_antitoneBoundedClass_le`: corresponding bounds
  for antitone functions.
- `PaperLib.ProbabilityTheory.bracketingNumber_boundedVariationClass_lt_top`,
  `PaperLib.ProbabilityTheory.bracketingNumberL2_boundedVariationClass_lt_top`,
  `PaperLib.ProbabilityTheory.bracketingNumber_monotoneOnIccBoundedClass_lt_top`,
  `PaperLib.ProbabilityTheory.bracketingNumber_boundedVariationOnIccClass_lt_top`: finiteness of
  $L^1(P)$ and $L^2(P)$ bracketing numbers for bounded-variation and interval-supported classes.
- `PaperLib.ProbabilityTheory.isGlivenkoCantelli_monotoneBoundedClass`,
  `PaperLib.ProbabilityTheory.isGlivenkoCantelli_antitoneBoundedClass`,
  `PaperLib.ProbabilityTheory.isGlivenkoCantelli_boundedVariationClass`,
  `PaperLib.ProbabilityTheory.isGlivenkoCantelli_monotoneOnIccBoundedClass`,
  `PaperLib.ProbabilityTheory.isGlivenkoCantelli_boundedVariationOnIccClass`: unconditional
  Blum–DeHardt Glivenko–Cantelli laws for any Borel probability measure on $\mathbb{R}$.
- `PaperLib.ProbabilityTheory.exists_nontrivial_monotone_bv_bracketing_separation`: separation on
  $\frac{1}{2}\delta_0 + \frac{1}{2}\mathrm{Leb}|_{[0, 1]}$ between monotone/bounded-variation
  classes and finite-set indicators.

## References

- A. W. van der Vaart and J. A. Wellner, *Weak Convergence and Empirical Processes*, Springer,
  1996, doi:10.1007/978-1-4757-2545-2.
- R. M. Dudley, *Uniform Central Limit Theorems*, Cambridge University Press, 1999,
  doi:10.1017/cbo9780511665622.
- M. Ossiander, *A Central Limit Theorem Under Metric Entropy with $L^2$ Bracketing*,
  Ann. Probab. 15 (1987), 897–919, doi:10.1214/aop/1176992072.
- R. M. Dudley, *Central Limit Theorems for Empirical Measures*,
  Ann. Probab. 6 (1978), 899–929, doi:10.1214/aop/1176995384.
- X. Shen and W. H. Wong, *Convergence Rate of Sieve Estimates*,
  Ann. Statist. 22 (1994), 580–615, doi:10.1214/aos/1176325486.
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Pointwise ProbabilityTheory

namespace PaperLib.ProbabilityTheory

/-! ### Monotone, Antitone, and Bounded-Variation Function Classes -/

section MonotoneBVClasses

/-- Monotone functions $f : \mathbb{R} \to [a, b]$. -/
def monotoneBoundedClass (a b : ℝ) : Set (ℝ → ℝ) :=
  { f | Monotone f ∧ ∀ x, a ≤ f x ∧ f x ≤ b }

/-- Unfolding identity for `monotoneBoundedClass`. -/
theorem monotoneBoundedClass_def (a b : ℝ) :
    monotoneBoundedClass a b = { f | Monotone f ∧ ∀ x, a ≤ f x ∧ f x ≤ b } := by rfl

/-- Membership characterization for `monotoneBoundedClass`. -/
theorem mem_monotoneBoundedClass_iff {a b : ℝ} {f : ℝ → ℝ} :
    f ∈ monotoneBoundedClass a b ↔ Monotone f ∧ ∀ x, a ≤ f x ∧ f x ≤ b := Iff.rfl

/-- Every function in `monotoneBoundedClass a b` is monotone. -/
theorem monotone_of_mem_monotoneBoundedClass {a b : ℝ} {f : ℝ → ℝ}
    (hf : f ∈ monotoneBoundedClass a b) : Monotone f :=
  hf.1

/-- Lower pointwise bound for functions in `monotoneBoundedClass a b`. -/
theorem le_apply_of_mem_monotoneBoundedClass {a b : ℝ} {f : ℝ → ℝ}
    (hf : f ∈ monotoneBoundedClass a b) (x : ℝ) : a ≤ f x :=
  (hf.2 x).1

/-- Upper pointwise bound for functions in `monotoneBoundedClass a b`. -/
theorem apply_le_of_mem_monotoneBoundedClass {a b : ℝ} {f : ℝ → ℝ}
    (hf : f ∈ monotoneBoundedClass a b) (x : ℝ) : f x ≤ b :=
  (hf.2 x).2

/-- Every function in `monotoneBoundedClass a b` is Borel measurable. -/
theorem measurable_of_mem_monotoneBoundedClass {a b : ℝ} {f : ℝ → ℝ}
    (hf : f ∈ monotoneBoundedClass a b) : Measurable f :=
  hf.1.measurable

/-- Monotonicity of `monotoneBoundedClass` in the value bounds. -/
@[gcongr]
theorem monotoneBoundedClass_mono {a a' b b' : ℝ} (ha : a' ≤ a) (hb : b ≤ b') :
    monotoneBoundedClass a b ⊆ monotoneBoundedClass a' b' :=
  fun _ hf ↦ ⟨hf.1, fun x ↦ ⟨ha.trans (hf.2 x).1, (hf.2 x).2.trans hb⟩⟩

/-- When $b < a$, `monotoneBoundedClass a b` is empty. -/
theorem monotoneBoundedClass_eq_empty_of_lt {a b : ℝ} (hba : b < a) :
    monotoneBoundedClass a b = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ hf ↦ hba.not_ge ((hf.2 0).1.trans (hf.2 0).2)

/-- Antitone functions $f : \mathbb{R} \to [a, b]$. -/
def antitoneBoundedClass (a b : ℝ) : Set (ℝ → ℝ) :=
  { f | Antitone f ∧ ∀ x, a ≤ f x ∧ f x ≤ b }

/-- Unfolding identity for `antitoneBoundedClass`. -/
theorem antitoneBoundedClass_def (a b : ℝ) :
    antitoneBoundedClass a b = { f | Antitone f ∧ ∀ x, a ≤ f x ∧ f x ≤ b } := by rfl

/-- Membership characterization for `antitoneBoundedClass`. -/
theorem mem_antitoneBoundedClass_iff {a b : ℝ} {f : ℝ → ℝ} :
    f ∈ antitoneBoundedClass a b ↔ Antitone f ∧ ∀ x, a ≤ f x ∧ f x ≤ b := Iff.rfl

/-- Every function in `antitoneBoundedClass a b` is antitone. -/
theorem antitone_of_mem_antitoneBoundedClass {a b : ℝ} {f : ℝ → ℝ}
    (hf : f ∈ antitoneBoundedClass a b) : Antitone f :=
  hf.1

/-- Lower pointwise bound for functions in `antitoneBoundedClass a b`. -/
theorem le_apply_of_mem_antitoneBoundedClass {a b : ℝ} {f : ℝ → ℝ}
    (hf : f ∈ antitoneBoundedClass a b) (x : ℝ) : a ≤ f x :=
  (hf.2 x).1

/-- Upper pointwise bound for functions in `antitoneBoundedClass a b`. -/
theorem apply_le_of_mem_antitoneBoundedClass {a b : ℝ} {f : ℝ → ℝ}
    (hf : f ∈ antitoneBoundedClass a b) (x : ℝ) : f x ≤ b :=
  (hf.2 x).2

/-- Every function in `antitoneBoundedClass a b` is Borel measurable. -/
theorem measurable_of_mem_antitoneBoundedClass {a b : ℝ} {f : ℝ → ℝ}
    (hf : f ∈ antitoneBoundedClass a b) : Measurable f :=
  hf.1.measurable

/-- Monotonicity of `antitoneBoundedClass` in the value bounds. -/
@[gcongr]
theorem antitoneBoundedClass_mono {a a' b b' : ℝ} (ha : a' ≤ a) (hb : b ≤ b') :
    antitoneBoundedClass a b ⊆ antitoneBoundedClass a' b' :=
  fun _ hf ↦ ⟨hf.1, fun x ↦ ⟨ha.trans (hf.2 x).1, (hf.2 x).2.trans hb⟩⟩

/-- When $b < a$, `antitoneBoundedClass a b` is empty. -/
theorem antitoneBoundedClass_eq_empty_of_lt {a b : ℝ} (hba : b < a) :
    antitoneBoundedClass a b = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ hf ↦ hba.not_ge ((hf.2 0).1.trans (hf.2 0).2)

/-- Negation identifies `antitoneBoundedClass a b` with `-monotoneBoundedClass (-b) (-a)`. -/
theorem antitoneBoundedClass_eq_neg (a b : ℝ) :
    antitoneBoundedClass a b = -(monotoneBoundedClass (-b) (-a)) := by
  ext f
  simp only [Set.mem_neg, mem_antitoneBoundedClass_iff, mem_monotoneBoundedClass_iff]
  refine ⟨fun ⟨hanti, hbnd⟩ ↦ ⟨fun x y hxy ↦ neg_le_neg (hanti hxy), fun x ↦ ?_⟩,
    fun ⟨hmono, hbnd⟩ ↦ ⟨fun x y hxy ↦ ?_, fun x ↦ ?_⟩⟩
  · simp only [Pi.neg_apply]
    exact ⟨by linarith [(hbnd x).2], by linarith [(hbnd x).1]⟩
  · have h := hmono hxy
    simp only [Pi.neg_apply] at h
    linarith
  · have h := hbnd x
    simp only [Pi.neg_apply] at h
    exact ⟨by linarith [h.2], by linarith [h.1]⟩

/-- Bounded functions $f : \mathbb{R} \to [-M, M]$ with total variation at most $V \ge 0$ on
$\mathbb{R}$. The explicit guard $0 \le V$ prevents `ENNReal.ofReal V = 0` from admitting
constant functions when $V < 0$. -/
def boundedVariationClass (M V : ℝ) : Set (ℝ → ℝ) :=
  { f | 0 ≤ V ∧ (∀ x, |f x| ≤ M) ∧ eVariationOn f Set.univ ≤ ENNReal.ofReal V }

/-- Unfolding identity for `boundedVariationClass`. -/
theorem boundedVariationClass_def (M V : ℝ) :
    boundedVariationClass M V =
      { f | 0 ≤ V ∧ (∀ x, |f x| ≤ M) ∧ eVariationOn f Set.univ ≤ ENNReal.ofReal V } := by rfl

/-- Membership characterization for `boundedVariationClass`. -/
theorem mem_boundedVariationClass_iff {M V : ℝ} {f : ℝ → ℝ} :
    f ∈ boundedVariationClass M V ↔
      0 ≤ V ∧ (∀ x, |f x| ≤ M) ∧ eVariationOn f Set.univ ≤ ENNReal.ofReal V := Iff.rfl

/-- Any inhabited `boundedVariationClass M V` has $0 \le V$. -/
theorem nonneg_of_mem_boundedVariationClass {M V : ℝ} {f : ℝ → ℝ}
    (hf : f ∈ boundedVariationClass M V) : 0 ≤ V :=
  hf.1

/-- Pointwise uniform bound for functions in `boundedVariationClass M V`. -/
theorem abs_apply_le_of_mem_boundedVariationClass {M V : ℝ} {f : ℝ → ℝ}
    (hf : f ∈ boundedVariationClass M V) (x : ℝ) : |f x| ≤ M :=
  hf.2.1 x

/-- Total variation bound for functions in `boundedVariationClass M V`. -/
theorem eVariationOn_le_of_mem_boundedVariationClass {M V : ℝ} {f : ℝ → ℝ}
    (hf : f ∈ boundedVariationClass M V) : eVariationOn f Set.univ ≤ ENNReal.ofReal V :=
  hf.2.2

/-- Every function in `boundedVariationClass M V` has bounded variation on $\mathbb{R}$. -/
theorem boundedVariationOn_of_mem_boundedVariationClass {M V : ℝ} {f : ℝ → ℝ}
    (hf : f ∈ boundedVariationClass M V) : BoundedVariationOn f Set.univ :=
  (hf.2.2.trans_lt ENNReal.ofReal_lt_top).ne

/-- Every function in `boundedVariationClass M V` is Borel measurable. -/
theorem measurable_of_mem_boundedVariationClass {M V : ℝ} {f : ℝ → ℝ}
    (hf : f ∈ boundedVariationClass M V) : Measurable f :=
  (boundedVariationOn_of_mem_boundedVariationClass hf).measurable

/-- Monotonicity of `boundedVariationClass` in the amplitude and variation bounds. -/
@[gcongr]
theorem boundedVariationClass_mono {M M' V V' : ℝ} (hM : M ≤ M') (hV : V ≤ V') :
    boundedVariationClass M V ⊆ boundedVariationClass M' V' :=
  fun _ hf ↦ ⟨hf.1.trans hV, fun x ↦ (hf.2.1 x).trans hM,
    hf.2.2.trans (ENNReal.ofReal_le_ofReal hV)⟩

/-- When $V < 0$, `boundedVariationClass M V` is empty. -/
theorem boundedVariationClass_eq_empty_of_lt_zero {M V : ℝ} (hV : V < 0) :
    boundedVariationClass M V = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ hf ↦ hV.not_ge hf.1

/-- Jordan variation decomposition: every function in `boundedVariationClass M V` is a difference
of two monotone functions valued in $[-(V + M)/2, (V + M)/2]$. -/
theorem boundedVariationClass_subset_sub (M V : ℝ) :
    boundedVariationClass M V ⊆
      monotoneBoundedClass (-(V + M) / 2) ((V + M) / 2) -
        monotoneBoundedClass (-(V + M) / 2) ((V + M) / 2) := by
  rintro f ⟨hV, hbnd, hvar⟩
  have hbv : BoundedVariationOn f Set.univ := (hvar.trans_lt ENNReal.ofReal_lt_top).ne
  have hloc := hbv.locallyBoundedVariationOn
  let p : ℝ → ℝ := fun x ↦ (variationOnFromTo f Set.univ 0 x + f x) / 2
  let q : ℝ → ℝ := fun x ↦ (variationOnFromTo f Set.univ 0 x - f x) / 2
  have hp_mono : Monotone p := fun x y hxy ↦ div_le_div_of_nonneg_right
    (variationOnFromTo.add_self_monotoneOn hloc (Set.mem_univ 0) (Set.mem_univ x)
      (Set.mem_univ y) hxy)
    zero_le_two
  have hq_mono : Monotone q := fun x y hxy ↦ div_le_div_of_nonneg_right
    (variationOnFromTo.sub_self_monotoneOn hloc (Set.mem_univ 0) (Set.mem_univ x)
      (Set.mem_univ y) hxy)
    zero_le_two
  have hvar_toReal : (eVariationOn f Set.univ).toReal ≤ V :=
    ENNReal.toReal_le_of_le_ofReal hV hvar
  have hp_bnd : ∀ x, -(V + M) / 2 ≤ p x ∧ p x ≤ (V + M) / 2 := fun x ↦ by
    have hv := abs_le.mp ((variationOnFromTo.abs_le_eVariationOn (a := 0) (b := x) hbv).trans
      hvar_toReal)
    have hf := abs_le.mp (hbnd x)
    exact ⟨by dsimp [p]; linarith [hv.1, hf.1], by dsimp [p]; linarith [hv.2, hf.2]⟩
  have hq_bnd : ∀ x, -(V + M) / 2 ≤ q x ∧ q x ≤ (V + M) / 2 := fun x ↦ by
    have hv := abs_le.mp ((variationOnFromTo.abs_le_eVariationOn (a := 0) (b := x) hbv).trans
      hvar_toReal)
    have hf := abs_le.mp (hbnd x)
    exact ⟨by dsimp [q]; linarith [hv.1, hf.2], by dsimp [q]; linarith [hv.2, hf.1]⟩
  refine ⟨p, ⟨hp_mono, hp_bnd⟩, q, ⟨hq_mono, hq_bnd⟩, funext fun x ↦ by dsimp [p, q]; ring⟩

/-- Functions $f : \mathbb{R} \to \mathbb{R}$ monotone on $[c, d]$ with values in $[a, b]$ on
$[c, d]$ and vanishing outside $[c, d]$. -/
def monotoneOnIccBoundedClass (c d a b : ℝ) : Set (ℝ → ℝ) :=
  { f | MonotoneOn f (Set.Icc c d) ∧ (∀ x ∈ Set.Icc c d, a ≤ f x ∧ f x ≤ b) ∧
      ∀ x ∉ Set.Icc c d, f x = 0 }

/-- Unfolding identity for `monotoneOnIccBoundedClass`. -/
theorem monotoneOnIccBoundedClass_def (c d a b : ℝ) :
    monotoneOnIccBoundedClass c d a b =
      { f | MonotoneOn f (Set.Icc c d) ∧ (∀ x ∈ Set.Icc c d, a ≤ f x ∧ f x ≤ b) ∧
          ∀ x ∉ Set.Icc c d, f x = 0 } := by rfl

/-- Membership characterization for `monotoneOnIccBoundedClass`. -/
theorem mem_monotoneOnIccBoundedClass_iff {c d a b : ℝ} {f : ℝ → ℝ} :
    f ∈ monotoneOnIccBoundedClass c d a b ↔
      MonotoneOn f (Set.Icc c d) ∧ (∀ x ∈ Set.Icc c d, a ≤ f x ∧ f x ≤ b) ∧
        ∀ x ∉ Set.Icc c d, f x = 0 := Iff.rfl

/-- Every function in `monotoneOnIccBoundedClass c d a b` is monotone on $[c, d]$. -/
theorem monotoneOn_of_mem_monotoneOnIccBoundedClass {c d a b : ℝ} {f : ℝ → ℝ}
    (hf : f ∈ monotoneOnIccBoundedClass c d a b) : MonotoneOn f (Set.Icc c d) :=
  hf.1

/-- Lower pointwise bound on $[c, d]$ for functions in `monotoneOnIccBoundedClass c d a b`. -/
theorem le_apply_of_mem_monotoneOnIccBoundedClass {c d a b : ℝ} {f : ℝ → ℝ}
    (hf : f ∈ monotoneOnIccBoundedClass c d a b) {x : ℝ} (hx : x ∈ Set.Icc c d) : a ≤ f x :=
  (hf.2.1 x hx).1

/-- Upper pointwise bound on $[c, d]$ for functions in `monotoneOnIccBoundedClass c d a b`. -/
theorem apply_le_of_mem_monotoneOnIccBoundedClass {c d a b : ℝ} {f : ℝ → ℝ}
    (hf : f ∈ monotoneOnIccBoundedClass c d a b) {x : ℝ} (hx : x ∈ Set.Icc c d) : f x ≤ b :=
  (hf.2.1 x hx).2

/-- Functions in `monotoneOnIccBoundedClass c d a b` vanish outside $[c, d]$. -/
theorem eq_zero_of_not_mem_monotoneOnIccBoundedClass {c d a b : ℝ} {f : ℝ → ℝ}
    (hf : f ∈ monotoneOnIccBoundedClass c d a b) {x : ℝ} (hx : x ∉ Set.Icc c d) : f x = 0 :=
  hf.2.2 x hx

/-- Monotonicity of `monotoneOnIccBoundedClass` in the value bounds. -/
@[gcongr]
theorem monotoneOnIccBoundedClass_mono {c d a a' b b' : ℝ} (ha : a' ≤ a) (hb : b ≤ b') :
    monotoneOnIccBoundedClass c d a b ⊆ monotoneOnIccBoundedClass c d a' b' :=
  fun _ hf ↦ ⟨hf.1, fun x hx ↦ ⟨ha.trans (hf.2.1 x hx).1, (hf.2.1 x hx).2.trans hb⟩, hf.2.2⟩

/-- Functions $f : \mathbb{R} \to \mathbb{R}$ bounded by $M$ with variation at most $V \ge 0$ on
$[c, d]$ and vanishing outside $[c, d]$. The explicit guard $0 \le V$ prevents
`ENNReal.ofReal V = 0` from admitting constant functions on $[c, d]$ when $V < 0$. -/
def boundedVariationOnIccClass (c d M V : ℝ) : Set (ℝ → ℝ) :=
  { f | 0 ≤ V ∧ (∀ x ∈ Set.Icc c d, |f x| ≤ M) ∧
      eVariationOn f (Set.Icc c d) ≤ ENNReal.ofReal V ∧ ∀ x ∉ Set.Icc c d, f x = 0 }

/-- Unfolding identity for `boundedVariationOnIccClass`. -/
theorem boundedVariationOnIccClass_def (c d M V : ℝ) :
    boundedVariationOnIccClass c d M V =
      { f | 0 ≤ V ∧ (∀ x ∈ Set.Icc c d, |f x| ≤ M) ∧
          eVariationOn f (Set.Icc c d) ≤ ENNReal.ofReal V ∧
            ∀ x ∉ Set.Icc c d, f x = 0 } := by rfl

/-- Membership characterization for `boundedVariationOnIccClass`. -/
theorem mem_boundedVariationOnIccClass_iff {c d M V : ℝ} {f : ℝ → ℝ} :
    f ∈ boundedVariationOnIccClass c d M V ↔
      0 ≤ V ∧ (∀ x ∈ Set.Icc c d, |f x| ≤ M) ∧
        eVariationOn f (Set.Icc c d) ≤ ENNReal.ofReal V ∧ ∀ x ∉ Set.Icc c d, f x = 0 := Iff.rfl

/-- Any inhabited `boundedVariationOnIccClass c d M V` has $0 \le V$. -/
theorem nonneg_of_mem_boundedVariationOnIccClass {c d M V : ℝ} {f : ℝ → ℝ}
    (hf : f ∈ boundedVariationOnIccClass c d M V) : 0 ≤ V :=
  hf.1

/-- Pointwise bound on $[c, d]$ for functions in `boundedVariationOnIccClass c d M V`. -/
theorem abs_apply_le_of_mem_boundedVariationOnIccClass {c d M V : ℝ} {f : ℝ → ℝ}
    (hf : f ∈ boundedVariationOnIccClass c d M V) {x : ℝ} (hx : x ∈ Set.Icc c d) : |f x| ≤ M :=
  hf.2.1 x hx

/-- Total variation bound on $[c, d]$ for functions in `boundedVariationOnIccClass c d M V`. -/
theorem eVariationOn_le_of_mem_boundedVariationOnIccClass {c d M V : ℝ} {f : ℝ → ℝ}
    (hf : f ∈ boundedVariationOnIccClass c d M V) :
    eVariationOn f (Set.Icc c d) ≤ ENNReal.ofReal V :=
  hf.2.2.1

/-- Functions in `boundedVariationOnIccClass c d M V` vanish outside $[c, d]$. -/
theorem eq_zero_of_not_mem_boundedVariationOnIccClass {c d M V : ℝ} {f : ℝ → ℝ}
    (hf : f ∈ boundedVariationOnIccClass c d M V) {x : ℝ} (hx : x ∉ Set.Icc c d) : f x = 0 :=
  hf.2.2.2 x hx

/-- Monotonicity of `boundedVariationOnIccClass` in the amplitude and variation bounds. -/
@[gcongr]
theorem boundedVariationOnIccClass_mono {c d M M' V V' : ℝ} (hM : M ≤ M') (hV : V ≤ V') :
    boundedVariationOnIccClass c d M V ⊆ boundedVariationOnIccClass c d M' V' :=
  fun _ hf ↦ ⟨hf.1.trans hV, fun x hx ↦ (hf.2.1 x hx).trans hM,
    hf.2.2.1.trans (ENNReal.ofReal_le_ofReal hV), hf.2.2.2⟩

/-- When $V < 0$, `boundedVariationOnIccClass c d M V` is empty. -/
theorem boundedVariationOnIccClass_eq_empty_of_lt_zero {c d M V : ℝ} (hV : V < 0) :
    boundedVariationOnIccClass c d M V = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ hf ↦ hV.not_ge hf.1

private lemma monotone_clampIcc (c d : ℝ) : Monotone (fun x : ℝ ↦ max c (min d x)) :=
  fun _ _ hxy ↦ max_le_max_left c (min_le_min_left d hxy)

private lemma mapsTo_clampIcc {c d : ℝ} (hcd : c ≤ d) :
    MapsTo (fun x : ℝ ↦ max c (min d x)) Set.univ (Set.Icc c d) :=
  fun _ _ ↦ ⟨le_max_left _ _, max_le hcd (min_le_left _ _)⟩

private lemma clampIcc_eq_self {c d x : ℝ} (hx : x ∈ Set.Icc c d) :
    max c (min d x) = x := by
  rw [min_eq_right hx.2, max_eq_right hx.1]

/-- Clamping embeds `monotoneOnIccBoundedClass c d a b` into indicator products of
`monotoneBoundedClass a b`. -/
theorem monotoneOnIccBoundedClass_subset_indicator (c d a b : ℝ) (hab : a ≤ b) :
    monotoneOnIccBoundedClass c d a b ⊆
      (fun g x ↦ (Set.Icc c d).indicator (1 : ℝ → ℝ) x * g x) '' monotoneBoundedClass a b := by
  rintro f ⟨hmono, hbnd, hzero⟩
  rcases le_or_gt c d with hcd | hdc
  · refine ⟨fun x ↦ f (max c (min d x)),
      ⟨fun x y hxy ↦ hmono (mapsTo_clampIcc hcd (Set.mem_univ x))
        (mapsTo_clampIcc hcd (Set.mem_univ y)) (monotone_clampIcc c d hxy),
      fun x ↦ hbnd _ (mapsTo_clampIcc hcd (Set.mem_univ x))⟩, funext fun x ↦ ?_⟩
    by_cases hx : x ∈ Set.Icc c d
    · simp [hx, clampIcc_eq_self hx]
    · simp [hx, hzero x hx]
  · refine ⟨fun _ ↦ a, ⟨monotone_const, fun _ ↦ ⟨le_rfl, hab⟩⟩, funext fun x ↦ ?_⟩
    have hx : x ∉ Set.Icc c d := fun h ↦ hdc.not_ge (h.1.trans h.2)
    simp [hx, hzero x hx]

/-- Every function in `monotoneOnIccBoundedClass c d a b` is Borel measurable. -/
theorem measurable_of_mem_monotoneOnIccBoundedClass {c d a b : ℝ} {f : ℝ → ℝ}
    (hf : f ∈ monotoneOnIccBoundedClass c d a b) : Measurable f := by
  rcases le_or_gt c d with hcd | hdc
  · let g : ℝ → ℝ := fun x ↦ f (max c (min d x))
    have hg : Monotone g := fun x y hxy ↦ hf.1 (mapsTo_clampIcc hcd (Set.mem_univ x))
      (mapsTo_clampIcc hcd (Set.mem_univ y)) (monotone_clampIcc c d hxy)
    have heq : f = (Set.Icc c d).indicator g := funext fun x ↦ by
      by_cases hx : x ∈ Set.Icc c d
      · simp [g, hx, clampIcc_eq_self hx]
      · simp [hx, hf.2.2 x hx]
    rw [heq]
    exact hg.measurable.indicator measurableSet_Icc
  · have hzero : f = 0 := funext fun x ↦ hf.2.2 x fun h ↦ hdc.not_ge (h.1.trans h.2)
    rw [hzero]
    exact measurable_const

/-- Clamping and Jordan decomposition embed `boundedVariationOnIccClass c d M V` into indicator
products of differences of bounded monotone classes. -/
theorem boundedVariationOnIccClass_subset_indicator (c d M V : ℝ) (hM : 0 ≤ M) (hV : 0 ≤ V) :
    boundedVariationOnIccClass c d M V ⊆
      (fun g x ↦ (Set.Icc c d).indicator (1 : ℝ → ℝ) x * g x) ''
        (monotoneBoundedClass (-(V + M) / 2) ((V + M) / 2) -
          monotoneBoundedClass (-(V + M) / 2) ((V + M) / 2)) := by
  rintro f ⟨_, hbnd, hvar, hzero⟩
  rcases le_or_gt c d with hcd | hdc
  · let fext : ℝ → ℝ := fun x ↦ f (max c (min d x))
    have hfext_bv : fext ∈ boundedVariationClass M V :=
      ⟨hV, fun x ↦ hbnd _ (mapsTo_clampIcc hcd (Set.mem_univ x)),
       (eVariationOn.comp_le_of_monotoneOn f _ ((monotone_clampIcc c d).monotoneOn Set.univ)
         (mapsTo_clampIcc hcd)).trans hvar⟩
    obtain ⟨p, hp, q, hq, hfg⟩ :=
      Set.mem_sub.mp (boundedVariationClass_subset_sub M V hfext_bv)
    refine ⟨p - q, Set.mem_sub.mpr ⟨p, hp, q, hq, rfl⟩, funext fun x ↦ ?_⟩
    by_cases hx : x ∈ Set.Icc c d
    · have hxg : (p - q) x = fext x := congrFun hfg x
      simp [hx, hxg, fext, clampIcc_eq_self hx]
    · simp [hx, hzero x hx]
  · refine ⟨0, Set.mem_sub.mpr
        ⟨fun _ ↦ 0, ⟨monotone_const, fun _ ↦ ⟨by linarith, by linarith⟩⟩,
         fun _ ↦ 0, ⟨monotone_const, fun _ ↦ ⟨by linarith, by linarith⟩⟩, sub_self _⟩,
      funext fun x ↦ ?_⟩
    have hx : x ∉ Set.Icc c d := fun h ↦ hdc.not_ge (h.1.trans h.2)
    simp [hx, hzero x hx]

/-- Every function in `boundedVariationOnIccClass c d M V` is Borel measurable. -/
theorem measurable_of_mem_boundedVariationOnIccClass {c d M V : ℝ} {f : ℝ → ℝ}
    (hf : f ∈ boundedVariationOnIccClass c d M V) : Measurable f := by
  rcases le_or_gt c d with hcd | hdc
  · let fext : ℝ → ℝ := fun x ↦ f (max c (min d x))
    have hbv : BoundedVariationOn fext Set.univ :=
      (((eVariationOn.comp_le_of_monotoneOn f _ ((monotone_clampIcc c d).monotoneOn Set.univ)
        (mapsTo_clampIcc hcd)).trans hf.2.2.1).trans_lt ENNReal.ofReal_lt_top).ne
    have heq : f = (Set.Icc c d).indicator fext := funext fun x ↦ by
      by_cases hx : x ∈ Set.Icc c d
      · simp [fext, hx, clampIcc_eq_self hx]
      · simp [hx, hf.2.2.2 x hx]
    rw [heq]
    exact hbv.measurable.indicator measurableSet_Icc
  · have hzero : f = 0 := funext fun x ↦ hf.2.2.2 x fun h ↦ hdc.not_ge (h.1.trans h.2)
    rw [hzero]
    exact measurable_const

end MonotoneBVClasses

/-! ### Quantile-Grid Bracketing Machinery -/

section QuantileGridHelper

private lemma norm_le_max_abs_of_mem_Icc {a b y : ℝ} (ha : a ≤ y) (hb : y ≤ b) :
    ‖y‖ ≤ max |a| |b| :=
  (Real.norm_eq_abs y).trans_le (abs_le.mpr
    ⟨by linarith [neg_le_abs a, le_max_left |a| |b|],
     by linarith [le_abs_self b, le_max_right |a| |b|]⟩)

private lemma grid_t_mono (Q : Measure ℝ) {N : ℕ} (hN : 2 ≤ N) {j k : ℕ}
    (hj : 1 ≤ j) (hjk : j ≤ k) (hk : k < N) :
    Q.quantile ((j : ℝ) / N) ≤ Q.quantile ((k : ℝ) / N) := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hj0 : (0 : ℝ) < (j : ℝ) / N := div_pos (Nat.cast_pos.mpr hj) hN0
  have hk0 : (0 : ℝ) < (k : ℝ) / N := div_pos (Nat.cast_pos.mpr (hj.trans hjk)) hN0
  exact Measure.monotoneOn_quantile Q
    ⟨hj0, (div_lt_one hN0).mpr (by exact_mod_cast hjk.trans_lt hk)⟩
    ⟨hk0, (div_lt_one hN0).mpr (by exact_mod_cast hk)⟩
    (div_le_div_of_nonneg_right (by exact_mod_cast hjk) hN0.le)

private lemma loIdx_eq_of_mem_image {t : ℕ → ℝ} {N : ℕ}
    (ht : ∀ {j k}, 1 ≤ j → j ≤ k → k < N → t j ≤ t k) {x : ℝ}
    (hx : x ∈ ((Finset.Ico 1 N).image t : Set ℝ)) :
    let F := (Finset.Ico 1 N).filter (fun k ↦ t k < x)
    F.card < N - 1 ∧ t (F.card + 1) = x := by
  have hne : ((Finset.Ico 1 N).filter (fun k ↦ t k = x)).Nonempty := by
    obtain ⟨k, hk, htk⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    exact ⟨k, Finset.mem_filter.mpr ⟨hk, htk⟩⟩
  let S₀ := (Finset.Ico 1 N).filter (fun k ↦ t k = x)
  let k₀ := S₀.min' hne
  have hk₀_mem := Finset.min'_mem S₀ hne
  have hk₀_ico := (Finset.mem_filter.mp hk₀_mem).1
  have hk₀_eq : t k₀ = x := (Finset.mem_filter.mp hk₀_mem).2
  have hk₀_1 : 1 ≤ k₀ := (Finset.mem_Ico.mp hk₀_ico).1
  have hk₀_N : k₀ < N := (Finset.mem_Ico.mp hk₀_ico).2
  have hF_eq : (Finset.Ico 1 N).filter (fun k ↦ t k < x) = Finset.Ico 1 k₀ := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Ico]
    refine ⟨fun ⟨⟨hk1, hkN⟩, hlt⟩ ↦ ⟨hk1, ?_⟩,
      fun ⟨hk1, hkk₀⟩ ↦ ⟨⟨hk1, hkk₀.trans hk₀_N⟩, ?_⟩⟩
    · by_contra! hge
      exact hlt.not_ge (hk₀_eq ▸ ht hk₀_1 hge hkN)
    · refine lt_of_le_of_ne (hk₀_eq ▸ ht hk1 hkk₀.le hk₀_N) fun heq ↦ ?_
      have hmem : k ∈ S₀ :=
        Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hk1, hkk₀.trans hk₀_N⟩, heq⟩
      have hle : k₀ ≤ k := Finset.min'_le S₀ k hmem
      omega
  have hcard : ((Finset.Ico 1 N).filter (fun k ↦ t k < x)).card = k₀ - 1 := by
    rw [hF_eq, Nat.card_Ico]
  refine ⟨by omega, ?_⟩
  rw [hcard, Nat.sub_add_cancel hk₀_1, hk₀_eq]

private lemma loIdx_bounds_of_not_mem {t : ℕ → ℝ} {N : ℕ} (hN : 2 ≤ N)
    (ht : ∀ {j k}, 1 ≤ j → j ≤ k → k < N → t j ≤ t k) {x : ℝ}
    (hx : x ∉ ((Finset.Ico 1 N).image t : Set ℝ)) :
    let k := ((Finset.Ico 1 N).filter (fun j ↦ t j < x)).card
    k ≤ N - 1 ∧ (k = 0 → x < t 1) ∧ (1 ≤ k → k < N - 1 → t k < x ∧ x < t (k + 1)) ∧
      (k = N - 1 → t (N - 1) < x) := by
  let F := (Finset.Ico 1 N).filter (fun j ↦ t j < x)
  have hle : F.card ≤ N - 1 := (Finset.card_filter_le _ _).trans (by rw [Nat.card_Ico])
  have hne_t : ∀ j ∈ Finset.Ico 1 N, t j ≠ x := fun j hj heq ↦
    hx (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨j, hj, heq⟩))
  have hlt_of_ge : ∀ m, 1 ≤ m → m ≤ F.card → t m < x := fun m hm1 hmF ↦ by
    by_contra! hle_x
    have hsub : F ⊆ Finset.Ico 1 m := fun j hj ↦ by
      obtain ⟨hj_ico, htj⟩ := Finset.mem_filter.mp hj
      refine Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hj_ico).1, ?_⟩
      by_contra! hmj
      exact htj.not_ge (hle_x.trans (ht hm1 hmj (Finset.mem_Ico.mp hj_ico).2))
    have hc := (Finset.card_le_card hsub).trans (by rw [Nat.card_Ico])
    omega
  have hnot_lt : ∀ m, m < N → F.card < m → ¬ t m < x := fun m hmN hmF htm ↦ by
    have hsub : Finset.Ico 1 (m + 1) ⊆ F := fun j hj ↦ by
      obtain ⟨hj1, hjm⟩ := Finset.mem_Ico.mp hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hj1, by omega⟩,
        (ht hj1 (by omega) hmN).trans_lt htm⟩
    have hc := (Finset.card_le_card hsub).trans' (by rw [Nat.card_Ico])
    simp only [Nat.add_sub_cancel] at hc
    omega
  refine ⟨hle, fun h0 ↦ ?_, fun hk1 hkN ↦ ⟨hlt_of_ge _ hk1 le_rfl, ?_⟩,
    fun htop ↦ hlt_of_ge (N - 1) (by omega) htop.ge⟩
  · have hnot : ¬ t 1 < x := hnot_lt 1 (by omega) (by rw [show F.card = 0 from h0]; omega)
    exact lt_of_le_of_ne (not_lt.mp hnot) (hne_t 1 (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)).symm
  · have hlt_m : F.card < F.card + 1 := Nat.lt_succ_self _
    have hkN' : F.card + 1 < N := by change F.card < N - 1 at hkN; omega
    have hnot : ¬ t (F.card + 1) < x := hnot_lt (F.card + 1) hkN' hlt_m
    exact lt_of_le_of_ne (not_lt.mp hnot)
      (hne_t (F.card + 1) (Finset.mem_Ico.mpr ⟨by omega, hkN'⟩)).symm

private lemma prob_interval_piece_le (Q : Measure ℝ) [IsProbabilityMeasure Q] {N : ℕ}
    (hN : 2 ≤ N) (k : Fin N) :
    let t : ℕ → ℝ := fun j ↦ Q.quantile ((j : ℝ) / N)
    let J : Fin N → Set ℝ := fun j ↦
      if j.val = 0 then Set.Iio (t 1)
      else if j.val = N - 1 then Set.Ioi (t (N - 1))
      else Set.Ioo (t j.val) (t (j.val + 1))
    Q.real (J k) ≤ (1 : ℝ) / N := by
  dsimp only
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  by_cases hk0 : k.val = 0
  · rw [ite_eq_left hk0, Nat.cast_one]
    exact Measure.measureReal_Iio_quantile_le Q (by positivity)
  · by_cases hkN : k.val = N - 1
    · rw [ite_eq_right hk0, ite_eq_left hkN, ← compl_Iic, measureReal_compl measurableSet_Iic,
        probReal_univ, ← cdf_eq_real]
      have hsubN : ((N - 1 : ℕ) : ℝ) < N := by exact_mod_cast Nat.sub_lt (by omega) Nat.zero_lt_one
      have hle := Measure.le_cdf_quantile Q ((div_lt_one hN0).mpr hsubN)
      have hsub : ((N - 1 : ℕ) : ℝ) / N = 1 - (1 : ℝ) / N := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
        field_simp [hN0.ne']
      linarith
    · rw [ite_eq_right hk0, ite_eq_right hkN, Nat.cast_add, Nat.cast_one]
      rcases le_or_gt (Q.quantile (((k.val : ℝ) + 1) / N)) (Q.quantile ((k.val : ℝ) / N)) with
          hle | hlt
      · rw [Set.Ioo_eq_empty (not_lt.mpr hle), measureReal_empty]
        positivity
      · have hdiff : Set.Ioo (Q.quantile ((k.val : ℝ) / N)) (Q.quantile (((k.val : ℝ) + 1) / N)) =
            Set.Iio (Q.quantile (((k.val : ℝ) + 1) / N)) \
              Set.Iic (Q.quantile ((k.val : ℝ) / N)) := by
          ext y
          simp only [Set.mem_Ioo, Set.mem_sdiff, Set.mem_Iio, Set.mem_Iic, not_le]
          tauto
        have hsub : Set.Iic (Q.quantile ((k.val : ℝ) / N)) ⊆
            Set.Iio (Q.quantile (((k.val : ℝ) + 1) / N)) := fun y hy ↦ lt_of_le_of_lt hy hlt
        rw [hdiff, measureReal_sdiff hsub measurableSet_Iic (measure_ne_top Q _)]
        have h1 := Measure.measureReal_Iio_quantile_le Q
          (t := ((k.val : ℝ) + 1) / N) (by positivity)
        have h2 := Measure.le_cdf_quantile Q (t := (k.val : ℝ) / N)
          ((div_lt_one hN0).mpr (by exact_mod_cast k.isLt))
        rw [cdf_eq_real] at h2
        have hdiv : ((k.val : ℝ) + 1) / N - (k.val : ℝ) / N = 1 / N := by ring
        linarith

private lemma measurable_loIdx (t : ℕ → ℝ) (N : ℕ) :
    Measurable fun x : ℝ ↦ ((Finset.Ico 1 N).filter (fun k ↦ t k < x)).card := by
  have heq : (fun x : ℝ ↦ ((Finset.Ico 1 N).filter (fun k ↦ t k < x)).card) =
      fun x ↦ ∑ k ∈ Finset.Ico 1 N, (Set.Ioi (t k)).indicator (fun _ ↦ (1 : ℕ)) x := by
    ext x
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases h : t k < x <;> simp [h]
  rw [heq]
  exact Finset.measurable_sum _ fun k _ ↦ measurable_const.indicator measurableSet_Ioi

private lemma quantileGrid_telescoping_sum {N : ℕ} (hN : 2 ≤ N)
    (r : Fin (N - 1) → Fin (N + 1)) :
    let rLo : Fin N → ℕ := fun k ↦ if k.val = 0 then 0 else (r ⟨k.val - 1, by omega⟩).val
    let rHi : Fin N → ℕ :=
      fun k ↦ if hk : k.val < N - 1 then min N ((r ⟨k.val, hk⟩).val + 1) else N
    ∑ k : Fin N, ((rHi k : ℝ) - (rLo k : ℝ)) ≤ 2 * (N : ℝ) := by
  dsimp only
  let rLo : Fin N → ℕ := fun k ↦ if k.val = 0 then 0 else (r ⟨k.val - 1, by omega⟩).val
  let rHi : Fin N → ℕ :=
    fun k ↦ if hk : k.val < N - 1 then min N ((r ⟨k.val, hk⟩).val + 1) else N
  let g : ℕ → ℝ := fun k ↦
    if k = 0 then 0 else if hk : k - 1 < N - 1 then (r ⟨k - 1, hk⟩).val else N
  have hrLo_eq : ∀ k : Fin N, (rLo k : ℝ) = g k.val := fun k ↦ by
    dsimp only [rLo, g]
    by_cases hk0 : k.val = 0
    · rw [ite_eq_left hk0, ite_eq_left hk0, Nat.cast_zero]
    · rw [ite_eq_right hk0, ite_eq_right hk0, dite_eq_left (by omega : k.val - 1 < N - 1)]
  have hrHi_le : ∀ k : Fin N, (rHi k : ℝ) ≤ g (k.val + 1) + 1 := fun k ↦ by
    dsimp only [rHi, g]
    by_cases hlt : k.val < N - 1
    · rw [dite_eq_left hlt, ite_eq_right (Nat.succ_ne_zero k.val),
        dite_eq_left (by omega : k.val + 1 - 1 < N - 1)]
      have hmin : ((min N ((r ⟨k.val, hlt⟩).val + 1) : ℕ) : ℝ) ≤ (r ⟨k.val, hlt⟩).val + 1 := by
        exact_mod_cast min_le_right _ _
      have hfin : (⟨k.val + 1 - 1, by omega⟩ : Fin (N - 1)) = ⟨k.val, hlt⟩ :=
        Fin.ext (Nat.add_sub_cancel k.val 1)
      rw [hfin]
      exact hmin
    · rw [dite_eq_right hlt, ite_eq_right (Nat.succ_ne_zero k.val),
        dite_eq_right (by omega : ¬(k.val + 1 - 1 < N - 1))]
      linarith
  have hstep : ∀ k : Fin N, (rHi k : ℝ) - (rLo k : ℝ) ≤ (g (k.val + 1) - g k.val) + 1 :=
    fun k ↦ by linarith [hrHi_le k, hrLo_eq k]
  refine (Finset.sum_le_sum fun k _ ↦ hstep k).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ g (k + 1) - g k) N,
    Finset.sum_range_sub g N]
  have hg0 : g 0 = 0 := by simp [g]
  have hgN : g N = N := by
    dsimp only [g]
    rw [ite_eq_right (by omega : N ≠ 0), dite_eq_right (by omega : ¬(N - 1 < N - 1))]
  rw [hg0, hgN, sub_zero]
  linarith

private lemma exists_monotone_grid_cover_prob (Q : Measure ℝ) [IsProbabilityMeasure Q]
    {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 2 ≤ N) :
    ∃ B : Finset ((ℝ → ℝ) × (ℝ → ℝ)), B.card ≤ (N + 1) ^ (N - 1) ∧
      (∀ p ∈ B, Measurable p.1 ∧ Measurable p.2 ∧ (∀ x, a ≤ p.1 x ∧ p.1 x ≤ p.2 x ∧ p.2 x ≤ b) ∧
        ∫ x, (p.2 x - p.1 x) ∂Q ≤ 3 * (b - a) / N) ∧
      (∀ f ∈ monotoneBoundedClass a b, ∃ p ∈ B, ∀ x, p.1 x ≤ f x ∧ f x ≤ p.2 x) := by
  classical
  -- Step 1: Set up the quantile knot grid `t`, value grid `gridVal`, and piecewise bracket family.
  let t : ℕ → ℝ := fun k ↦ Q.quantile ((k : ℝ) / N)
  let gridVal : ℕ → ℝ := fun r ↦ a + (b - a) * ((r : ℝ) / N)
  let S : Finset ℝ := (Finset.Ico 1 N).image t
  let loIdx (x : ℝ) : ℕ := ((Finset.Ico 1 N).filter (fun k ↦ t k < x)).card
  have ht_mono : ∀ {j k}, 1 ≤ j → j ≤ k → k < N → t j ≤ t k := fun hj hjk hk ↦
    grid_t_mono Q hN hj hjk hk
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hgrid_mono : Monotone gridVal := fun m n hmn ↦ by dsimp [gridVal]; gcongr
  have hgrid0 : gridVal 0 = a := by simp [gridVal]
  have hgridN : gridVal N = b := by dsimp [gridVal]; rw [div_self hN0.ne', mul_one]; ring
  have hgrid_le_b : ∀ r ≤ N, gridVal r ≤ b := fun r hr ↦ hgridN ▸ hgrid_mono hr
  have ha_le_grid : ∀ r, a ≤ gridVal r := fun r ↦ hgrid0 ▸ hgrid_mono (Nat.zero_le r)
  let valS (r : Fin (N - 1) → Fin (N + 1)) (k : ℕ) : ℝ :=
    gridVal (r ⟨min k (N - 2), by omega⟩).val
  let valNotS_lo (r : Fin (N - 1) → Fin (N + 1)) (k : ℕ) : ℝ :=
    if k = 0 then a else gridVal (r ⟨min (k - 1) (N - 2), by omega⟩).val
  let valS_hi (r : Fin (N - 1) → Fin (N + 1)) (k : ℕ) : ℝ :=
    gridVal (min N ((r ⟨min k (N - 2), by omega⟩).val + 1))
  let valNotS_hi (r : Fin (N - 1) → Fin (N + 1)) (k : ℕ) : ℝ :=
    if hlt : k < N - 1 then gridVal (min N ((r ⟨k, hlt⟩).val + 1)) else b
  let mkLo (r : Fin (N - 1) → Fin (N + 1)) (x : ℝ) : ℝ :=
    if x ∈ S then valS r (loIdx x) else valNotS_lo r (loIdx x)
  let mkHi (r : Fin (N - 1) → Fin (N + 1)) (x : ℝ) : ℝ :=
    if x ∈ S then valS_hi r (loIdx x) else valNotS_hi r (loIdx x)
  let Rfin : Finset (Fin (N - 1) → Fin (N + 1)) := Finset.univ.filter fun r ↦ Monotone r
  let B : Finset ((ℝ → ℝ) × (ℝ → ℝ)) := Rfin.image fun r ↦ (mkLo r, mkHi r)
  refine ⟨B, (Finset.card_image_le.trans (Finset.card_filter_le _ _)).trans_eq ?_, ?_, ?_⟩
  · simp [Fintype.card_fin]
  · -- Step 2: Verify measurability, pointwise bounds, and the L¹(Q) bracket-width bound 3(b-a)/N.
    intro p hp
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hp
    have hr_mono : Monotone r := (Finset.mem_filter.mp hr).2
    have hml := measurable_loIdx t N
    have hm_lo : Measurable (mkLo r) := Measurable.ite S.measurableSet
      ((measurable_from_top (f := valS r)).comp hml)
      ((measurable_from_top (f := valNotS_lo r)).comp hml)
    have hm_hi : Measurable (mkHi r) := Measurable.ite S.measurableSet
      ((measurable_from_top (f := valS_hi r)).comp hml)
      ((measurable_from_top (f := valNotS_hi r)).comp hml)
    have hpw : ∀ x, a ≤ mkLo r x ∧ mkLo r x ≤ mkHi r x ∧ mkHi r x ≤ b := fun x ↦ by
      by_cases hxS : x ∈ S
      · simp only [mkLo, mkHi, hxS, ↓reduceIte, valS, valS_hi]
        exact ⟨ha_le_grid _, hgrid_mono (le_min (Nat.le_of_lt_succ (r _).isLt) (Nat.le_succ _)),
          hgrid_le_b _ (min_le_left _ _)⟩
      · simp only [mkLo, mkHi, hxS, ↓reduceIte, valNotS_lo, valNotS_hi]
        by_cases h0 : loIdx x = 0
        · simp only [h0, ↓reduceIte, show 0 < N - 1 by omega, ↓reduceDIte]
          exact ⟨le_rfl, ha_le_grid _, hgrid_le_b _ (min_le_left _ _)⟩
        · by_cases hlt : loIdx x < N - 1
          · simp only [h0, ↓reduceIte, hlt, ↓reduceDIte]
            have hle := hr_mono (show (⟨min (loIdx x - 1) (N - 2), by omega⟩ : Fin (N - 1)) ≤
                ⟨loIdx x, hlt⟩ from (min_le_left _ _).trans (Nat.sub_le _ 1))
            exact ⟨ha_le_grid _, hgrid_mono (le_min (Nat.le_of_lt_succ (r _).isLt)
              ((Fin.le_iff_val_le_val.mp hle).trans (Nat.le_succ _))),
              hgrid_le_b _ (min_le_left _ _)⟩
          · simp only [h0, ↓reduceIte, hlt, ↓reduceDIte]
            exact ⟨ha_le_grid _, hgrid_le_b _ (Nat.le_of_lt_succ (r _).isLt), le_rfl⟩
    refine ⟨hm_lo, hm_hi, hpw, ?_⟩
    let J : Fin N → Set ℝ := fun j ↦
      if j.val = 0 then Set.Iio (t 1)
      else if j.val = N - 1 then Set.Ioi (t (N - 1))
      else Set.Ioo (t j.val) (t (j.val + 1))
    let rLo : Fin N → ℕ := fun k ↦ if k.val = 0 then 0 else (r ⟨k.val - 1, by omega⟩).val
    let rHi : Fin N → ℕ :=
      fun k ↦ if hk : k.val < N - 1 then min N ((r ⟨k.val, hk⟩).val + 1) else N
    let w : Fin N → ℝ := fun k ↦ gridVal (rHi k) - gridVal (rLo k)
    have hw_nn : ∀ k, 0 ≤ w k := fun k ↦ by
      refine sub_nonneg.mpr (hgrid_mono ?_)
      by_cases hk0 : k.val = 0
      · simp [rLo, rHi, hk0]
      · by_cases hk : k.val < N - 1
        · simp only [rLo, rHi, hk0, ↓reduceIte, ↓reduceDIte, hk]
          have hle := hr_mono
            (show (⟨k.val - 1, by omega⟩ : Fin (N - 1)) ≤ ⟨k.val, hk⟩ from Nat.sub_le _ 1)
          exact le_min (Nat.le_of_lt_succ (r _).isLt)
            ((Fin.le_iff_val_le_val.mp hle).trans (Nat.le_succ _))
        · simp only [rLo, rHi, hk0, ↓reduceIte, ↓reduceDIte, hk]
          exact Nat.le_of_lt_succ (r _).isLt
    have hpt_le : ∀ x, mkHi r x - mkLo r x ≤
        (S : Set ℝ).indicator (fun _ ↦ (b - a) / N) x +
          ∑ k : Fin N, (J k).indicator (fun _ ↦ w k) x := fun x ↦ by
      by_cases hxS : x ∈ S
      · have hsum_nn : 0 ≤ ∑ k : Fin N, (J k).indicator (fun _ ↦ w k) x :=
          Finset.sum_nonneg fun k _ ↦ Set.indicator_nonneg (fun _ _ ↦ hw_nn k) _
        have hdiff : mkHi r x - mkLo r x ≤ (b - a) / N := by
          simp only [mkHi, mkLo, hxS, ↓reduceIte, valS_hi, valS, gridVal]
          set m := (r ⟨min (loIdx x) (N - 2), by omega⟩).val
          have hsub_le : ((min N (m + 1) : ℕ) : ℝ) - (m : ℝ) ≤ 1 := by
            have hle_m : ((min N (m + 1) : ℕ) : ℝ) ≤ (m : ℝ) + 1 := by
              exact_mod_cast min_le_right N (m + 1)
            linarith
          calc (a + (b - a) * ((min N (m + 1) : ℕ) / (N : ℝ))) -
                (a + (b - a) * ((m : ℝ) / N))
              = (b - a) / N * (((min N (m + 1) : ℕ) : ℝ) - m) := by ring
            _ ≤ (b - a) / N * 1 :=
              mul_le_mul_of_nonneg_left hsub_le (div_nonneg (sub_pos.mpr hab).le hN0.le)
            _ = (b - a) / N := mul_one _
        simpa [hxS] using hdiff.trans (le_add_of_nonneg_right hsum_nn)
      · have hbd := loIdx_bounds_of_not_mem hN ht_mono (by simpa [S] using hxS)
        have hlo_le : loIdx x ≤ N - 1 := hbd.1
        let k₀ : Fin N := ⟨loIdx x, by omega⟩
        have hJk₀ : x ∈ J k₀ := by
          dsimp [J, k₀]
          by_cases h0 : loIdx x = 0
          · rw [ite_eq_left h0]; exact hbd.2.1 h0
          · by_cases htop : loIdx x = N - 1
            · rw [ite_eq_right h0, ite_eq_left htop]; exact hbd.2.2.2 htop
            · rw [ite_eq_right h0, ite_eq_right htop]
              exact hbd.2.2.1 (Nat.pos_of_ne_zero h0) (lt_of_le_of_ne hlo_le htop)
        have hval_eq : mkHi r x - mkLo r x = w k₀ := by
          simp only [w, rHi, rLo, k₀, mkHi, mkLo, valNotS_hi, valNotS_lo, hxS, ↓reduceIte]
          by_cases h0 : loIdx x = 0
          · simp only [h0, show (0 : ℕ) < N - 1 by omega, ↓reduceDIte, ↓reduceIte, hgrid0]
          · by_cases hlt : loIdx x < N - 1
            · have hle2 : loIdx x - 1 ≤ N - 2 := by
                have h := Nat.sub_le_sub_right hlo_le 1
                rwa [Nat.sub_sub] at h
              simp only [h0, hlt, ↓reduceDIte, ↓reduceIte, min_eq_left hle2]
            · have heq : loIdx x = N - 1 := le_antisymm hlo_le (not_lt.mp hlt)
              simp only [heq, lt_self_iff_false, ↓reduceDIte, hgridN,
                ite_eq_right (by omega : N - 1 ≠ 0),
                min_eq_left (by omega : N - 1 - 1 ≤ N - 2)]
        have hterm : w k₀ ≤ ∑ k : Fin N, (J k).indicator (fun _ ↦ w k) x :=
          (Finset.single_le_sum (fun k _ ↦ Set.indicator_nonneg (fun _ _ ↦ hw_nn k) _)
            (Finset.mem_univ k₀)).trans_eq' (by simp [hJk₀])
        have hS0 : (S : Set ℝ).indicator (fun _ ↦ (b - a) / N) x = 0 := by simp [hxS]
        linarith
    have hIJ : ∀ k : Fin N, Integrable ((J k).indicator (fun _ ↦ w k)) Q := fun k ↦
      (integrable_const _).indicator (by
        dsimp [J]; split_ifs <;>
          [exact measurableSet_Iio; exact measurableSet_Ioi; exact measurableSet_Ioo])
    have hint_rhs : ∫ x, ((S : Set ℝ).indicator (fun _ ↦ (b - a) / N) x +
          ∑ k : Fin N, (J k).indicator (fun _ ↦ w k) x) ∂Q ≤ 3 * (b - a) / N := by
      have hIS : Integrable ((S : Set ℝ).indicator (fun _ ↦ (b - a) / N)) Q :=
        (integrable_const _).indicator S.measurableSet
      rw [integral_add hIS (integrable_finsetSum _ fun k _ ↦ hIJ k),
        integral_finsetSum _ fun k _ ↦ hIJ k]
      have hS_int : ∫ x, (S : Set ℝ).indicator (fun _ ↦ (b - a) / N) x ∂Q ≤ (b - a) / N := by
        rw [integral_indicator S.measurableSet, setIntegral_const, smul_eq_mul]
        exact mul_le_of_le_one_left (div_nonneg (sub_pos.mpr hab).le hN0.le) measureReal_le_one
      have hJ_int : ∑ k : Fin N, ∫ x, (J k).indicator (fun _ ↦ w k) x ∂Q ≤ 2 * (b - a) / N := by
        have hterm_le : ∀ k : Fin N,
            ∫ x, (J k).indicator (fun _ ↦ w k) x ∂Q ≤ (1 / (N : ℝ)) * w k := fun k ↦ by
            have hmJ : MeasurableSet (J k) := by
              dsimp [J]; split_ifs <;>
                [exact measurableSet_Iio; exact measurableSet_Ioi; exact measurableSet_Ioo]
            rw [integral_indicator hmJ, setIntegral_const, smul_eq_mul]
            exact mul_le_mul_of_nonneg_right (prob_interval_piece_le Q hN k) (hw_nn k)
        refine (Finset.sum_le_sum fun k _ ↦ hterm_le k).trans ?_
        rw [← Finset.mul_sum]
        have hsum_w : ∑ k : Fin N, w k ≤ 2 * (b - a) := by
          have hw_le : ∀ k : Fin N, w k ≤ (b - a) / N * ((rHi k : ℝ) - (rLo k : ℝ)) := fun k ↦ by
            dsimp [w, gridVal]; ring_nf; rfl
          refine (Finset.sum_le_sum fun k _ ↦ hw_le k).trans ?_
          rw [← Finset.mul_sum]
          calc (b - a) / N * ∑ k : Fin N, ((rHi k : ℝ) - (rLo k : ℝ))
              ≤ (b - a) / N * (2 * N) :=
                mul_le_mul_of_nonneg_left (quantileGrid_telescoping_sum hN r)
                  (div_nonneg (sub_pos.mpr hab).le hN0.le)
            _ = 2 * (b - a) := by field_simp [hN0.ne']
        calc (1 / (N : ℝ)) * ∑ k : Fin N, w k ≤ (1 / (N : ℝ)) * (2 * (b - a)) :=
            mul_le_mul_of_nonneg_left hsum_w (by positivity)
          _ = 2 * (b - a) / N := by ring
      have hadd : (b - a) / N + 2 * (b - a) / N = 3 * (b - a) / N := by ring
      linarith
    have hint_diff : Integrable (fun x ↦ mkHi r x - mkLo r x) Q :=
      (Integrable.of_bound hm_hi.aestronglyMeasurable (max |a| |b|) (ae_of_all Q fun x ↦
        norm_le_max_abs_of_mem_Icc ((hpw x).1.trans (hpw x).2.1) (hpw x).2.2)).sub
      (Integrable.of_bound hm_lo.aestronglyMeasurable (max |a| |b|) (ae_of_all Q fun x ↦
        norm_le_max_abs_of_mem_Icc (hpw x).1 ((hpw x).2.1.trans (hpw x).2.2)))
    have hint_rhs_int : Integrable (fun x ↦ (S : Set ℝ).indicator (fun _ ↦ (b - a) / N) x +
        ∑ k : Fin N, (J k).indicator (fun _ ↦ w k) x) Q :=
      ((integrable_const _).indicator S.measurableSet).add (integrable_finsetSum _ fun k _ ↦ hIJ k)
    exact (integral_mono hint_diff hint_rhs_int hpt_le).trans hint_rhs
  · -- Step 3: Bracket every `f ∈ monotoneBoundedClass a b` by rounding knot heights on the grid.
    rintro f ⟨hf_mono, hf_bnd⟩
    let idxVal (k : Fin (N - 1)) : ℕ :=
      min N (Nat.floor ((f (t (k.val + 1)) - a) / (b - a) * N))
    let r : Fin (N - 1) → Fin (N + 1) := fun k ↦ ⟨idxVal k, Nat.lt_succ_of_le (min_le_left _ _)⟩
    have hr_mono : Monotone r := fun j k hjk ↦ by
      refine min_le_min_left N (Nat.floor_mono ?_)
      have htk := ht_mono (by omega : 1 ≤ j.val + 1) (Nat.add_le_add_right hjk 1) (by omega)
      gcongr
      exact hf_mono htk
    have hcell : ∀ k : ℕ, (hk1 : 1 ≤ k) → (hkN : k < N) →
        gridVal (r ⟨k - 1, Nat.sub_lt_sub_right hk1 hkN⟩).val ≤ f (t k) ∧
          f (t k) ≤ gridVal (min N ((r ⟨k - 1, Nat.sub_lt_sub_right hk1 hkN⟩).val + 1)) :=
      fun k hk1 hkN ↦ by
      have hk' : k - 1 < N - 1 := Nat.sub_lt_sub_right hk1 hkN
      have h0 : 0 ≤ (f (t k) - a) / (b - a) * N :=
        mul_nonneg (div_nonneg (sub_nonneg.mpr (hf_bnd (t k)).1) (sub_pos.mpr hab).le) hN0.le
      have hleN : (f (t k) - a) / (b - a) * N ≤ N := by
        have h1 : (f (t k) - a) / (b - a) ≤ 1 :=
          (div_le_one (sub_pos.mpr hab)).mpr (sub_le_sub_right (hf_bnd (t k)).2 a)
        nlinarith
      let fl := Nat.floor ((f (t k) - a) / (b - a) * N)
      have hfl_le : fl ≤ N := Nat.floor_le_of_le (by exact_mod_cast hleN)
      have hval_eq : (r ⟨k - 1, hk'⟩).val = fl := by
        dsimp [r, idxVal]
        rw [Nat.sub_add_cancel hk1]
        exact min_eq_right hfl_le
      rw [hval_eq]
      have hlo_fl : (fl : ℝ) ≤ (f (t k) - a) / (b - a) * N := Nat.floor_le h0
      have hhi_fl : (f (t k) - a) / (b - a) * N < (fl : ℝ) + 1 := Nat.lt_floor_add_one _
      refine ⟨?_, ?_⟩
      · dsimp [gridVal]
        have h1 : (fl : ℝ) / N ≤ (f (t k) - a) / (b - a) := (div_le_iff₀ hN0).mpr hlo_fl
        have h2 : (b - a) * ((fl : ℝ) / N) ≤ f (t k) - a := (le_div_iff₀' (sub_pos.mpr hab)).mp h1
        linarith
      · by_cases hflN : fl = N
        · rw [hflN, min_eq_left (Nat.le_succ N), hgridN]
          exact (hf_bnd (t k)).2
        · rw [min_eq_right (by omega : fl + 1 ≤ N)]
          dsimp [gridVal]
          have h1 : (f (t k) - a) / (b - a) ≤ ((fl + 1 : ℕ) : ℝ) / N := by
            rw [le_div_iff₀ hN0]
            push_cast
            exact hhi_fl.le
          have h2 : f (t k) - a ≤ (b - a) * (((fl + 1 : ℕ) : ℝ) / N) :=
            (div_le_iff₀' (sub_pos.mpr hab)).mp h1
          linarith
    refine ⟨(mkLo r, mkHi r),
      Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr_mono⟩, rfl⟩,
      fun x ↦ ?_⟩
    by_cases hxS : x ∈ S
    · have hS' := loIdx_eq_of_mem_image ht_mono (by simpa [S] using hxS)
      have hltS : loIdx x < N - 1 := hS'.1
      have hx_eq : t (loIdx x + 1) = x := hS'.2
      have hcell' := hcell (loIdx x + 1) (by omega) (by omega)
      rw [hx_eq] at hcell'
      simp only [mkLo, mkHi, hxS, ↓reduceIte, valS, valS_hi]
      have hle2 : loIdx x ≤ N - 2 := Nat.le_sub_one_of_lt hltS
      have hfin : (⟨min (loIdx x) (N - 2), by omega⟩ : Fin (N - 1)) =
          ⟨(loIdx x + 1) - 1, Nat.sub_lt_sub_right (by omega) (by omega)⟩ :=
        Fin.ext (by dsimp; rw [min_eq_left hle2])
      rw [hfin]
      exact hcell'
    · have hbd := loIdx_bounds_of_not_mem hN ht_mono (by simpa [S] using hxS)
      have hle_bd : loIdx x ≤ N - 1 := hbd.1
      simp only [mkLo, mkHi, hxS, ↓reduceIte, valNotS_lo, valNotS_hi]
      by_cases h0 : loIdx x = 0
      · simp only [h0, ↓reduceIte, show 0 < N - 1 by omega, ↓reduceDIte]
        have hcell1 := hcell 1 le_rfl (by omega)
        exact ⟨(hf_bnd x).1, (hf_mono (hbd.2.1 h0).le).trans (by simpa using hcell1.2)⟩
      · by_cases hlt : loIdx x < N - 1
        · simp only [h0, ↓reduceIte, hlt, ↓reduceDIte, min_eq_left (by omega : loIdx x - 1 ≤ N - 2)]
          have hl := hcell (loIdx x) (Nat.pos_of_ne_zero h0) (by omega)
          have hu := hcell (loIdx x + 1) (by omega) (by omega)
          have hI := hbd.2.2.1 (Nat.pos_of_ne_zero h0) hlt
          exact ⟨hl.1.trans (hf_mono hI.1.le), (hf_mono hI.2.le).trans (by simpa using hu.2)⟩
        · have heq : loIdx x = N - 1 := by omega
          rw [dite_eq_right hlt, ite_eq_right h0]
          have hl := hcell (N - 1) (by omega) (by omega)
          have hfin : (⟨min (loIdx x - 1) (N - 2), by omega⟩ : Fin (N - 1)) =
              ⟨N - 1 - 1, Nat.sub_lt_sub_right (by omega) (by omega)⟩ :=
            Fin.ext (by simp [heq, min_eq_left (by omega : N - 1 - 1 ≤ N - 2)])
          rw [hfin]
          exact ⟨hl.1.trans (hf_mono (hbd.2.2.2 heq).le), (hf_bnd x).2⟩

end QuantileGridHelper

/-! ### Measure-Independent Bracketing Bounds and Glivenko–Cantelli Laws -/

section MonotoneBVBracketing

/-- Measure-independent finite $L^1(P)$ quantile-grid bracketing bound for
`monotoneBoundedClass a b` (valid without atomlessness). -/
theorem bracketingNumber_monotoneBoundedClass_le (P : Measure ℝ) [IsFiniteMeasure P]
    {a b ε : ℝ} (hab : a ≤ b) (hε : 0 < ε) :
    let c := P.real Set.univ
    let N := Nat.ceil (3 * (b - a) * c / ε) + 2
    bracketingNumber P ε (monotoneBoundedClass a b) ≤ ((N + 1) ^ (N - 1) : ℕ) := by
  classical
  dsimp only
  rcases eq_or_lt_of_le hab with rfl | hlt
  · refine (bracketingNumber_le_card (B := {(fun _ ↦ a, fun _ ↦ a)})
        ⟨fun p hp ↦ ?_, fun f hf ↦ ?_⟩).trans (by simp)
    · rcases Finset.mem_singleton.mp hp with rfl
      exact ⟨integrable_const a, integrable_const a, fun _ ↦ le_rfl, by simp [hε.le]⟩
    · exact ⟨(fun _ ↦ a, fun _ ↦ a), Finset.mem_singleton_self _, fun x ↦ hf.2 x⟩
  · by_cases hc0 : P Set.univ = 0
    · refine (bracketingNumber_le_card (B := {(fun _ ↦ a, fun _ ↦ b)})
          ⟨fun p hp ↦ ?_, fun f hf ↦ ?_⟩).trans ?_
      · rcases Finset.mem_singleton.mp hp with rfl
        have hP0 : P = 0 := Measure.measure_univ_eq_zero.mp hc0
        exact ⟨integrable_const a, integrable_const b, fun _ ↦ hlt.le, by simp [hP0, hε.le]⟩
      · exact ⟨(fun _ ↦ a, fun _ ↦ b), Finset.mem_singleton_self _, fun x ↦ hf.2 x⟩
      · exact_mod_cast Nat.one_le_pow _ _ (Nat.succ_pos _)
    · have hc_pos : 0 < P.real Set.univ := ENNReal.toReal_pos hc0 (measure_ne_top P _)
      let c := P.real Set.univ
      let N := Nat.ceil (3 * (b - a) * c / ε) + 2
      have hN : 2 ≤ N := by omega
      let Q : Measure ℝ := (P Set.univ)⁻¹ • P
      have hQ : IsProbabilityMeasure Q :=
        ⟨by simp [Q, ENNReal.inv_mul_cancel hc0 (measure_ne_top P _)]⟩
      have hP_eq : P = (ENNReal.ofReal c) • Q := by
        dsimp [c, Q]
        rw [Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top P _), smul_smul,
          ENNReal.mul_inv_cancel hc0 (measure_ne_top P _), one_smul]
      obtain ⟨B, hB_card, hB_br, hB_cov⟩ := exists_monotone_grid_cover_prob Q hlt hN
      refine (bracketingNumber_le_card (B := B) ⟨fun p hp ↦ ?_, hB_cov⟩).trans
        (Nat.cast_le.mpr hB_card)
      obtain ⟨hm1, hm2, hpw, hintQ⟩ := hB_br p hp
      have hbdd1 : Integrable p.1 P := Integrable.of_bound hm1.aestronglyMeasurable (max |a| |b|)
        (ae_of_all P fun x ↦ norm_le_max_abs_of_mem_Icc (hpw x).1 ((hpw x).2.1.trans (hpw x).2.2))
      have hbdd2 : Integrable p.2 P := Integrable.of_bound hm2.aestronglyMeasurable (max |a| |b|)
        (ae_of_all P fun x ↦ norm_le_max_abs_of_mem_Icc ((hpw x).1.trans (hpw x).2.1) (hpw x).2.2)
      refine ⟨hbdd1, hbdd2, fun x ↦ (hpw x).2.1, ?_⟩
      have hintP : ∫ x, (p.2 x - p.1 x) ∂P = c * ∫ x, (p.2 x - p.1 x) ∂Q := by
        conv_lhs => rw [hP_eq]
        rw [integral_smul_measure, ENNReal.toReal_ofReal hc_pos.le, smul_eq_mul]
      rw [hintP]
      have hN_ge : 3 * (b - a) * c / ε ≤ (N : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (3 * (b - a) * c / ε) ≤ N))
      calc c * ∫ x, (p.2 x - p.1 x) ∂Q ≤ c * (3 * (b - a) / N) :=
          mul_le_mul_of_nonneg_left hintQ hc_pos.le
        _ = 3 * (b - a) * c / N := by ring
        _ ≤ ε := by
          rw [div_le_iff₀ (by positivity)]
          exact (div_le_iff₀ hε).mp hN_ge |>.trans_eq (by ring)

/-- Measure-independent finite $L^2(P)$ quantile-grid bracketing bound for
`monotoneBoundedClass a b` (valid without atomlessness). -/
theorem bracketingNumberL2_monotoneBoundedClass_le (P : Measure ℝ) [IsFiniteMeasure P]
    {a b ε : ℝ} (hab : a ≤ b) (hε : 0 < ε) :
    let c := P.real Set.univ
    let N := Nat.ceil (3 * (b - a) ^ 2 * c / ε ^ 2) + 2
    bracketingNumberL2 P ε (monotoneBoundedClass a b) ≤ ((N + 1) ^ (N - 1) : ℕ) := by
  classical
  dsimp only
  rcases eq_or_lt_of_le hab with rfl | hlt
  · refine (bracketingNumberL2_le_card (B := {(fun _ ↦ a, fun _ ↦ a)})
        ⟨fun p hp ↦ ?_, fun f hf ↦ ?_⟩).trans (by simp)
    · rcases Finset.mem_singleton.mp hp with rfl
      exact ⟨memLp_const a, memLp_const a, fun _ ↦ le_rfl, by simp [l2Norm_def, hε.le]⟩
    · exact ⟨(fun _ ↦ a, fun _ ↦ a), Finset.mem_singleton_self _, fun x ↦ hf.2 x⟩
  · by_cases hc0 : P Set.univ = 0
    · refine (bracketingNumberL2_le_card (B := {(fun _ ↦ a, fun _ ↦ b)})
          ⟨fun p hp ↦ ?_, fun f hf ↦ ?_⟩).trans ?_
      · rcases Finset.mem_singleton.mp hp with rfl
        have hP0 : P = 0 := Measure.measure_univ_eq_zero.mp hc0
        exact ⟨memLp_const a, memLp_const b, fun _ ↦ hlt.le, by simp [l2Norm_def, hP0, hε.le]⟩
      · exact ⟨(fun _ ↦ a, fun _ ↦ b), Finset.mem_singleton_self _, fun x ↦ hf.2 x⟩
      · exact_mod_cast Nat.one_le_pow _ _ (Nat.succ_pos _)
    · have hc_pos : 0 < P.real Set.univ := ENNReal.toReal_pos hc0 (measure_ne_top P _)
      let c := P.real Set.univ
      let N := Nat.ceil (3 * (b - a) ^ 2 * c / ε ^ 2) + 2
      have hN : 2 ≤ N := by omega
      let Q : Measure ℝ := (P Set.univ)⁻¹ • P
      have hQ : IsProbabilityMeasure Q :=
        ⟨by simp [Q, ENNReal.inv_mul_cancel hc0 (measure_ne_top P _)]⟩
      have hP_eq : P = (ENNReal.ofReal c) • Q := by
        dsimp [c, Q]
        rw [Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top P _), smul_smul,
          ENNReal.mul_inv_cancel hc0 (measure_ne_top P _), one_smul]
      obtain ⟨B, hB_card, hB_br, hB_cov⟩ := exists_monotone_grid_cover_prob Q hlt hN
      refine (bracketingNumberL2_le_card (B := B) ⟨fun p hp ↦ ?_, hB_cov⟩).trans
        (Nat.cast_le.mpr hB_card)
      obtain ⟨hm1, hm2, hpw, hintQ⟩ := hB_br p hp
      have hbdd1 : MemLp p.1 2 P := MemLp.of_bound hm1.aestronglyMeasurable (max |a| |b|)
        (ae_of_all P fun x ↦ norm_le_max_abs_of_mem_Icc (hpw x).1 ((hpw x).2.1.trans (hpw x).2.2))
      have hbdd2 : MemLp p.2 2 P := MemLp.of_bound hm2.aestronglyMeasurable (max |a| |b|)
        (ae_of_all P fun x ↦ norm_le_max_abs_of_mem_Icc ((hpw x).1.trans (hpw x).2.1) (hpw x).2.2)
      refine ⟨hbdd1, hbdd2, fun x ↦ (hpw x).2.1, ?_⟩
      rw [l2Norm_def]
      refine Real.sqrt_le_iff.mpr ⟨hε.le, ?_⟩
      have hsq_le : ∀ x, (p.2 x - p.1 x) ^ 2 ≤ (b - a) * (p.2 x - p.1 x) := fun x ↦ by
        have h1 := (hpw x).1; have h2 := (hpw x).2.1; have h3 := (hpw x).2.2; nlinarith
      have hmonoQ : ∫ x, (p.2 x - p.1 x) ^ 2 ∂Q ≤ (b - a) * ∫ x, (p.2 x - p.1 x) ∂Q := by
        have hm1Q : MemLp p.1 2 Q := MemLp.of_bound hm1.aestronglyMeasurable (max |a| |b|)
          (ae_of_all Q fun x ↦ norm_le_max_abs_of_mem_Icc (hpw x).1 ((hpw x).2.1.trans (hpw x).2.2))
        have hm2Q : MemLp p.2 2 Q := MemLp.of_bound hm2.aestronglyMeasurable (max |a| |b|)
          (ae_of_all Q fun x ↦ norm_le_max_abs_of_mem_Icc ((hpw x).1.trans (hpw x).2.1) (hpw x).2.2)
        exact (integral_mono (hm2Q.sub hm1Q).integrable_sq
          ((hm2Q.integrable one_le_two).sub (hm1Q.integrable one_le_two) |>.const_mul (b - a))
          hsq_le).trans_eq (integral_const_mul _ _)
      have hintP : ∫ x, (p.2 x - p.1 x) ^ 2 ∂P = c * ∫ x, (p.2 x - p.1 x) ^ 2 ∂Q := by
        conv_lhs => rw [hP_eq]
        rw [integral_smul_measure, ENNReal.toReal_ofReal hc_pos.le, smul_eq_mul]
      have hN_ge : 3 * (b - a) ^ 2 * c / ε ^ 2 ≤ (N : ℝ) :=
        (Nat.le_ceil _).trans
          (by exact_mod_cast (by omega : Nat.ceil (3 * (b - a) ^ 2 * c / ε ^ 2) ≤ N))
      calc ∫ x, (p.2 x - p.1 x) ^ 2 ∂P = c * ∫ x, (p.2 x - p.1 x) ^ 2 ∂Q := hintP
        _ ≤ c * ((b - a) * ∫ x, (p.2 x - p.1 x) ∂Q) := mul_le_mul_of_nonneg_left hmonoQ hc_pos.le
        _ ≤ c * ((b - a) * (3 * (b - a) / N)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hintQ (sub_pos.mpr hlt).le) hc_pos.le
        _ = 3 * (b - a) ^ 2 * c / N := by ring
        _ ≤ ε ^ 2 := by
          rw [div_le_iff₀ (by positivity)]
          exact (div_le_iff₀ (pow_pos hε 2)).mp hN_ge |>.trans_eq (by ring)

/-- Finite $L^1(P)$ bracketing bound for `antitoneBoundedClass a b`. -/
theorem bracketingNumber_antitoneBoundedClass_le (P : Measure ℝ) [IsFiniteMeasure P]
    {a b ε : ℝ} (hab : a ≤ b) (hε : 0 < ε) :
    let c := P.real Set.univ
    let N := Nat.ceil (3 * (b - a) * c / ε) + 2
    bracketingNumber P ε (antitoneBoundedClass a b) ≤ ((N + 1) ^ (N - 1) : ℕ) := by
  dsimp only
  rw [antitoneBoundedClass_eq_neg, bracketingNumber_neg]
  have h := bracketingNumber_monotoneBoundedClass_le P (neg_le_neg hab) hε
  rwa [show -a - -b = b - a by ring] at h

/-- Finite $L^2(P)$ bracketing bound for `antitoneBoundedClass a b`. -/
theorem bracketingNumberL2_antitoneBoundedClass_le (P : Measure ℝ) [IsFiniteMeasure P]
    {a b ε : ℝ} (hab : a ≤ b) (hε : 0 < ε) :
    let c := P.real Set.univ
    let N := Nat.ceil (3 * (b - a) ^ 2 * c / ε ^ 2) + 2
    bracketingNumberL2 P ε (antitoneBoundedClass a b) ≤ ((N + 1) ^ (N - 1) : ℕ) := by
  dsimp only
  rw [antitoneBoundedClass_eq_neg, bracketingNumberL2_neg]
  have h := bracketingNumberL2_monotoneBoundedClass_le P (neg_le_neg hab) hε
  rwa [show -a - -b = b - a by ring] at h

/-- Finite $L^1(P)$ bracketing entropy for bounded-variation functions on $\mathbb{R}$. -/
theorem bracketingNumber_boundedVariationClass_lt_top (P : Measure ℝ) [IsFiniteMeasure P]
    {M V ε : ℝ} (hM : 0 ≤ M) (hV : 0 ≤ V) (hε : 0 < ε) :
    bracketingNumber P ε (boundedVariationClass M V) < ⊤ := by
  have hsub := bracketingNumber_mono_set ε (boundedVariationClass_subset_sub M V) (P := P)
  have hsum := bracketingNumber_sub_le P (ε / 2) (ε / 2)
    (monotoneBoundedClass (-(V + M) / 2) ((V + M) / 2))
    (monotoneBoundedClass (-(V + M) / 2) ((V + M) / 2))
  rw [add_halves] at hsum
  have hfin : bracketingNumber P (ε / 2)
      (monotoneBoundedClass (-(V + M) / 2) ((V + M) / 2)) < ⊤ :=
    (bracketingNumber_monotoneBoundedClass_le P (by linarith) (half_pos hε)).trans_lt
      (ENat.natCast_lt_top _)
  exact (hsub.trans hsum).trans_lt (WithTop.mul_lt_top hfin hfin)

/-- Finite $L^2(P)$ bracketing entropy for bounded-variation functions on $\mathbb{R}$. -/
theorem bracketingNumberL2_boundedVariationClass_lt_top (P : Measure ℝ) [IsFiniteMeasure P]
    {M V ε : ℝ} (hM : 0 ≤ M) (hV : 0 ≤ V) (hε : 0 < ε) :
    bracketingNumberL2 P ε (boundedVariationClass M V) < ⊤ := by
  have hsub := bracketingNumberL2_mono_set (μ := P) ε (boundedVariationClass_subset_sub M V)
  have hsum := bracketingNumberL2_sub_le P (ε / 2) (ε / 2)
    (monotoneBoundedClass (-(V + M) / 2) ((V + M) / 2))
    (monotoneBoundedClass (-(V + M) / 2) ((V + M) / 2))
  rw [add_halves] at hsum
  have hfin : bracketingNumberL2 P (ε / 2)
      (monotoneBoundedClass (-(V + M) / 2) ((V + M) / 2)) < ⊤ :=
    (bracketingNumberL2_monotoneBoundedClass_le P (by linarith) (half_pos hε)).trans_lt
      (ENat.natCast_lt_top _)
  exact (hsub.trans hsum).trans_lt (WithTop.mul_lt_top hfin hfin)

/-- Finite $L^1(P)$ bracketing entropy for `monotoneOnIccBoundedClass c d a b`. -/
theorem bracketingNumber_monotoneOnIccBoundedClass_lt_top (P : Measure ℝ) [IsFiniteMeasure P]
    {c d a b ε : ℝ} (hab : a ≤ b) (hε : 0 < ε) :
    bracketingNumber P ε (monotoneOnIccBoundedClass c d a b) < ⊤ := by
  have hsub := bracketingNumber_mono_set ε (monotoneOnIccBoundedClass_subset_indicator c d a b hab)
    (P := P)
  have hmul := bracketingNumber_mul_left_le P (h := (Set.Icc c d).indicator (1 : ℝ → ℝ))
    (measurable_one.indicator measurableSet_Icc).aestronglyMeasurable
    zero_le_one (fun x ↦ by by_cases hx : x ∈ Set.Icc c d <;> simp [hx])
    (monotoneBoundedClass a b) (ε := ε)
  rw [one_mul] at hmul
  have hfin : bracketingNumber P ε (monotoneBoundedClass a b) < ⊤ :=
    (bracketingNumber_monotoneBoundedClass_le P hab hε).trans_lt (ENat.natCast_lt_top _)
  exact (hsub.trans hmul).trans_lt hfin

/-- Finite $L^1(P)$ bracketing entropy for `boundedVariationOnIccClass c d M V`. -/
theorem bracketingNumber_boundedVariationOnIccClass_lt_top (P : Measure ℝ) [IsFiniteMeasure P]
    {c d M V ε : ℝ} (hM : 0 ≤ M) (hV : 0 ≤ V) (hε : 0 < ε) :
    bracketingNumber P ε (boundedVariationOnIccClass c d M V) < ⊤ := by
  have hsub := bracketingNumber_mono_set ε
    (boundedVariationOnIccClass_subset_indicator c d M V hM hV) (P := P)
  have hmul := bracketingNumber_mul_left_le P (h := (Set.Icc c d).indicator (1 : ℝ → ℝ))
    (measurable_one.indicator measurableSet_Icc).aestronglyMeasurable
    zero_le_one (fun x ↦ by by_cases hx : x ∈ Set.Icc c d <;> simp [hx])
    (monotoneBoundedClass (-(V + M) / 2) ((V + M) / 2) -
      monotoneBoundedClass (-(V + M) / 2) ((V + M) / 2)) (ε := ε)
  rw [one_mul] at hmul
  have hfin : bracketingNumber P (ε / 2)
      (monotoneBoundedClass (-(V + M) / 2) ((V + M) / 2)) < ⊤ :=
    (bracketingNumber_monotoneBoundedClass_le P (by linarith) (half_pos hε)).trans_lt
      (ENat.natCast_lt_top _)
  have hdiff := bracketingNumber_sub_le P (ε / 2) (ε / 2)
    (monotoneBoundedClass (-(V + M) / 2) ((V + M) / 2))
    (monotoneBoundedClass (-(V + M) / 2) ((V + M) / 2))
  rw [add_halves] at hdiff
  exact (hsub.trans hmul).trans_lt (hdiff.trans_lt (WithTop.mul_lt_top hfin hfin))

/-- Unconditional Blum–DeHardt Glivenko–Cantelli theorem for `monotoneBoundedClass a b`. -/
theorem isGlivenkoCantelli_monotoneBoundedClass (P : Measure ℝ) [IsProbabilityMeasure P]
    {a b : ℝ} (hab : a ≤ b) : IsGlivenkoCantelli P (monotoneBoundedClass a b) :=
  isGlivenkoCantelli_of_bracketingNumber_lt_top P
    (fun _ hf ↦ (measurable_of_mem_monotoneBoundedClass hf).aemeasurable)
    (fun _ hε ↦
      (bracketingNumber_monotoneBoundedClass_le P hab hε).trans_lt (ENat.natCast_lt_top _))

/-- Unconditional Blum–DeHardt Glivenko–Cantelli theorem for `antitoneBoundedClass a b`. -/
theorem isGlivenkoCantelli_antitoneBoundedClass (P : Measure ℝ) [IsProbabilityMeasure P]
    {a b : ℝ} (hab : a ≤ b) : IsGlivenkoCantelli P (antitoneBoundedClass a b) :=
  isGlivenkoCantelli_of_bracketingNumber_lt_top P
    (fun _ hf ↦ (measurable_of_mem_antitoneBoundedClass hf).aemeasurable)
    (fun _ hε ↦
      (bracketingNumber_antitoneBoundedClass_le P hab hε).trans_lt (ENat.natCast_lt_top _))

/-- Unconditional Blum–DeHardt Glivenko–Cantelli theorem for `boundedVariationClass M V`. -/
theorem isGlivenkoCantelli_boundedVariationClass (P : Measure ℝ) [IsProbabilityMeasure P]
    {M V : ℝ} (hM : 0 ≤ M) (hV : 0 ≤ V) : IsGlivenkoCantelli P (boundedVariationClass M V) :=
  isGlivenkoCantelli_of_bracketingNumber_lt_top P
    (fun _ hf ↦ (measurable_of_mem_boundedVariationClass hf).aemeasurable)
    (fun _ hε ↦ bracketingNumber_boundedVariationClass_lt_top P hM hV hε)

/-- Unconditional Blum–DeHardt Glivenko–Cantelli theorem for `monotoneOnIccBoundedClass`. -/
theorem isGlivenkoCantelli_monotoneOnIccBoundedClass (P : Measure ℝ) [IsProbabilityMeasure P]
    {c d a b : ℝ} (hab : a ≤ b) : IsGlivenkoCantelli P (monotoneOnIccBoundedClass c d a b) :=
  isGlivenkoCantelli_of_bracketingNumber_lt_top P
    (fun _ hf ↦ (measurable_of_mem_monotoneOnIccBoundedClass hf).aemeasurable)
    (fun _ hε ↦ bracketingNumber_monotoneOnIccBoundedClass_lt_top P hab hε)

/-- Unconditional Blum–DeHardt Glivenko–Cantelli theorem for `boundedVariationOnIccClass`. -/
theorem isGlivenkoCantelli_boundedVariationOnIccClass (P : Measure ℝ) [IsProbabilityMeasure P]
    {c d M V : ℝ} (hM : 0 ≤ M) (hV : 0 ≤ V) :
    IsGlivenkoCantelli P (boundedVariationOnIccClass c d M V) :=
  isGlivenkoCantelli_of_bracketingNumber_lt_top P
    (fun _ hf ↦ (measurable_of_mem_boundedVariationOnIccClass hf).aemeasurable)
    (fun _ hε ↦ bracketingNumber_boundedVariationOnIccClass_lt_top P hM hV hε)

/-- Concrete `[Nontrivial]` separation theorem on a mixed atomic-continuous law
$P = \frac{1}{2}\delta_0 + \frac{1}{2}\mathrm{Leb}|_{[0, 1]}$: `monotoneBoundedClass 0 1` and
`boundedVariationClass 1 2` are nontrivial, have finite $L^1(P)$ and $L^2(P)$ bracketing numbers at
every scale $\varepsilon > 0$, and satisfy `IsGlivenkoCantelli`, whereas `finiteIndicatorClass ℝ`
fails Glivenko–Cantelli on the continuous component. -/
theorem exists_nontrivial_monotone_bv_bracketing_separation :
    let P : Measure ℝ := (1 / 2 : ℝ≥0∞) • Measure.dirac 0 +
      (1 / 2 : ℝ≥0∞) • (volume.restrict (Set.Icc (0 : ℝ) 1))
    Nontrivial ℝ ∧ IsProbabilityMeasure P ∧
      (monotoneBoundedClass 0 1).Nontrivial ∧ (boundedVariationClass 1 2).Nontrivial ∧
      (∀ ε > 0, bracketingNumber P ε (monotoneBoundedClass 0 1) < ⊤ ∧
        bracketingNumberL2 P ε (monotoneBoundedClass 0 1) < ⊤ ∧
        bracketingNumber P ε (boundedVariationClass 1 2) < ⊤ ∧
        bracketingNumberL2 P ε (boundedVariationClass 1 2) < ⊤) ∧
      IsGlivenkoCantelli P (monotoneBoundedClass 0 1) ∧
      IsGlivenkoCantelli P (boundedVariationClass 1 2) ∧
      ¬ IsGlivenkoCantelli (volume.restrict (Set.Icc (0 : ℝ) 1)) (finiteIndicatorClass ℝ) := by
  let P : Measure ℝ := (1 / 2 : ℝ≥0∞) • Measure.dirac 0 +
    (1 / 2 : ℝ≥0∞) • (volume.restrict (Set.Icc (0 : ℝ) 1))
  have hP : IsProbabilityMeasure P := ⟨by simp [P, ENNReal.inv_two_add_inv_two]⟩
  have hmono_nt : (monotoneBoundedClass 0 1).Nontrivial :=
    ⟨fun _ ↦ 0, ⟨monotone_const, fun _ ↦ ⟨le_rfl, zero_le_one⟩⟩,
     fun _ ↦ 1, ⟨monotone_const, fun _ ↦ ⟨zero_le_one, le_rfl⟩⟩,
     fun h ↦ by have := congrFun h 0; norm_num at this⟩
  have hbv_nt : (boundedVariationClass 1 2).Nontrivial :=
    ⟨fun _ ↦ 0, ⟨zero_le_two, fun _ ↦ by norm_num, by
        rw [eVariationOn.constant_on (by rintro _ ⟨_, _, rfl⟩ _ ⟨_, _, rfl⟩; rfl)]; simp⟩,
     fun _ ↦ 1, ⟨zero_le_two, fun _ ↦ by norm_num, by
        rw [eVariationOn.constant_on (by rintro _ ⟨_, _, rfl⟩ _ ⟨_, _, rfl⟩; rfl)]; simp⟩,
     fun h ↦ by have := congrFun h 0; norm_num at this⟩
  have hLeb : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩
  exact ⟨inferInstance, hP, hmono_nt, hbv_nt, fun ε hε ↦
    ⟨(bracketingNumber_monotoneBoundedClass_le P zero_le_one hε).trans_lt (ENat.natCast_lt_top _),
     (bracketingNumberL2_monotoneBoundedClass_le P zero_le_one hε).trans_lt (ENat.natCast_lt_top _),
     bracketingNumber_boundedVariationClass_lt_top P zero_le_one zero_le_two hε,
     bracketingNumberL2_boundedVariationClass_lt_top P zero_le_one zero_le_two hε⟩,
    isGlivenkoCantelli_monotoneBoundedClass P zero_le_one,
    isGlivenkoCantelli_boundedVariationClass P zero_le_one zero_le_two,
    not_isGlivenkoCantelli_finiteIndicatorClass _⟩

end MonotoneBVBracketing
end PaperLib.ProbabilityTheory
