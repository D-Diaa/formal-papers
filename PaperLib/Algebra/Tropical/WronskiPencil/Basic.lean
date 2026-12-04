/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Tropical.WronskiPencil.CrossRatio
public import Mathlib.RingTheory.Polynomial.Wronskian

import PaperLib.Dynamics.Polynomial.HomogeneousResultant
import PaperLib.Dynamics.Polynomial.RationalIterate

/-!
# Wronski Pencils, Open Wronski–Speyer Equivalence, and Marked Line Chains

This module specializes Speyer's Schubert family to two-plane Wronski pencils over any field $F$,
establishes the canonical open Wronski–Speyer equivalence via homogeneous Möbius chart pullbacks,
develops marked nodal chains of projective lines with component curve-polynomial factorizations,
and provides nontrivial positive and negative witnesses over `ℚ`, all proved under standard Lean
axioms.

## Main definitions

* `PaperLib.Algebra.Tropical.wronskiPencilLocus`: the locus of polynomial pairs `(f₀, f₁)` whose
  Wronskian is monic of degree `n`.
* `PaperLib.Algebra.Tropical.WronskiSchubertLabel`: the two Schubert labels `.dual` ($\lambda^\vee$)
  and `.box` ($\square$).
* `PaperLib.Algebra.Tropical.wronskiChartX0`, `PaperLib.Algebra.Tropical.wronskiChartX1`,
  `PaperLib.Algebra.Tropical.wronskiChartXInfty`: chart Schubert loci at `0`, `1`, and `∞`.
* `PaperLib.Algebra.Tropical.wronskiHomDeg`, `PaperLib.Algebra.Tropical.wronskiChartPullback`,
  `PaperLib.Algebra.Tropical.wronskiAmbientFamily`,
  `PaperLib.Algebra.Tropical.wronskiSpeyerOpenFamily`: formal homogenization degree, homogeneous
  Möbius chart pullback, ambient chart-compatible family, and open Wronski–Speyer family.
* `PaperLib.Algebra.Tropical.wronskiSpeyerOpenEquiv`: canonical equivalence identifying
  `wronskiSpeyerOpenFamily F n` with pairs `(a, P)` in `openModuliM0 F n × wronskiPencilLocus F n`
  whose curve polynomial equals the Wronskian of `P`.
* `PaperLib.Algebra.Tropical.MarkedLineChain`,
  `PaperLib.Algebra.Tropical.MarkedLineChain.compMultiplicity`,
  `PaperLib.Algebra.Tropical.MarkedLineChain.contractedMark`,
  `PaperLib.Algebra.Tropical.MarkedLineChain.compCurvePoly`: marked nodal chains of projective
  lines, component multiplicities, contracted markings, and component curve polynomials.

## Main results

* `PaperLib.Algebra.Tropical.wronskiChartPullback_std`: evaluating `wronskiChartPullback` at the
  standard triple `(0, 1, ∞)` recovers the pencil identically.
* `PaperLib.Algebra.Tropical.mem_wronskiSpeyerOpenFamily_proj`,
  `PaperLib.Algebra.Tropical.wronskiChartPullback_mem_wronskiSpeyerOpenFamily`: forward projection
  and reverse pullback constructor for `wronskiSpeyerOpenFamily`.
* `PaperLib.Algebra.Tropical.MarkedLineChain.sum_compMultiplicity`: component multiplicities
  partition `n`.
* `PaperLib.Algebra.Tropical.MarkedLineChain.compCurvePoly_eq`,
  `PaperLib.Algebra.Tropical.MarkedLineChain.natDegree_compCurvePoly`: explicit factorization and
  exact degree of component curve polynomials along a marked line chain.
* `PaperLib.Algebra.Tropical.exists_mem_wronskiPencilLocus_rat`,
  `PaperLib.Algebra.Tropical.exists_not_mem_wronskiPencilLocus_rat`,
  `PaperLib.Algebra.Tropical.exists_mem_wronskiSpeyerOpenFamily_rat`: concrete positive and
  negative witnesses over `ℚ`.

## References

* D. E. Speyer, *Schubert problems with respect to osculating flags of stable rational curves*
  (2014), Algebraic Geometry 1(1), 14--45, Sections 1--3, doi:10.14231/ag-2014-002.
* D. Maclagan and B. Sturmfels, *Introduction to Tropical Geometry* (2015), American Mathematical
  Society, Ch. 4, Section 4.3, ISBN 978-0-8218-5198-2.

## Tags

Wronski pencil, Speyer Schubert family, cross-ratio, Möbius pullback, marked line chain,
tropical Schubert calculus
-/

public section

open scoped Polynomial Finset

namespace PaperLib.Algebra.Tropical

/-! ### Wronski pencils and the canonical open Wronski–Speyer equivalence -/

/-- The Wronski pencil locus $\mathcal{X}^\lambda(F) \subseteq F[X] \times F[X]$ of polynomial pairs
$P = (f_0, f_1)$ whose Wronskian $\mathrm{Wr}(P) = f_0 f_1' - f_0' f_1$ is monic of degree $n$. -/
def wronskiPencilLocus (F : Type*) [CommRing F] (n : ℕ) : Set (F[X] × F[X]) :=
  {P | (Polynomial.wronskian P.1 P.2).Monic ∧ (Polynomial.wronskian P.1 P.2).natDegree = n}

/-- Explicit set-builder formula for `wronskiPencilLocus`. -/
theorem wronskiPencilLocus_def (F : Type*) [CommRing F] (n : ℕ) :
    wronskiPencilLocus F n =
      {P | (Polynomial.wronskian P.1 P.2).Monic ∧ (Polynomial.wronskian P.1 P.2).natDegree = n} :=
  by rfl

/-- Membership characterization for `wronskiPencilLocus F n`. -/
@[grind =] theorem mem_wronskiPencilLocus_iff {F : Type*} [CommRing F] {n : ℕ}
    {P : F[X] × F[X]} :
    P ∈ wronskiPencilLocus F n ↔
      (Polynomial.wronskian P.1 P.2).Monic ∧ (Polynomial.wronskian P.1 P.2).natDegree = n :=
  Iff.rfl

/-- Partition labels indexing the two Schubert conditions ($\lambda^\vee$ at $\infty$ and the single
box $\square$ at each $a_j$) in the Wronski–Speyer family. -/
inductive WronskiSchubertLabel : Type
  /-- The dual partition label $\lambda^\vee$ imposed at $\infty \in A_1$. -/
  | dual : WronskiSchubertLabel
  /-- The single-box divisor label $\square$ imposed at each $a_j \in A_1$. -/
  | box : WronskiSchubertLabel
  deriving DecidableEq

namespace WronskiSchubertLabel

/-- Default element `.box` of `WronskiSchubertLabel`. -/
instance instInhabited : Inhabited WronskiSchubertLabel := ⟨.box⟩

end WronskiSchubertLabel

/-- Chart Schubert locus $X_0$ on $F[X] \times F[X]$ imposing Wronskian vanishing at $X = 0$. -/
def wronskiChartX0 (F : Type*) [CommRing F] : WronskiSchubertLabel → Set (F[X] × F[X])
  | .dual => {Q | Polynomial.X ^ 2 ∣ Polynomial.wronskian Q.1 Q.2}
  | .box => {Q | Polynomial.X ∣ Polynomial.wronskian Q.1 Q.2}

/-- Membership characterization for `wronskiChartX0 F .dual`. -/
@[simp] theorem mem_wronskiChartX0_dual {F : Type*} [CommRing F] {Q : F[X] × F[X]} :
    Q ∈ wronskiChartX0 F .dual ↔ Polynomial.X ^ 2 ∣ Polynomial.wronskian Q.1 Q.2 := Iff.rfl

/-- Membership characterization for `wronskiChartX0 F .box`. -/
@[simp] theorem mem_wronskiChartX0_box {F : Type*} [CommRing F] {Q : F[X] × F[X]} :
    Q ∈ wronskiChartX0 F .box ↔ Polynomial.X ∣ Polynomial.wronskian Q.1 Q.2 := Iff.rfl

/-- Chart Schubert locus $X_1$ on $F[X] \times F[X]$ imposing Wronskian vanishing at $X = -1$. -/
def wronskiChartX1 (F : Type*) [CommRing F] : WronskiSchubertLabel → Set (F[X] × F[X])
  | .dual => {Q | (Polynomial.X + 1) ^ 2 ∣ Polynomial.wronskian Q.1 Q.2}
  | .box => {Q | (Polynomial.X + 1) ∣ Polynomial.wronskian Q.1 Q.2}

/-- Membership characterization for `wronskiChartX1 F .dual`. -/
@[simp] theorem mem_wronskiChartX1_dual {F : Type*} [CommRing F] {Q : F[X] × F[X]} :
    Q ∈ wronskiChartX1 F .dual ↔ (Polynomial.X + 1) ^ 2 ∣ Polynomial.wronskian Q.1 Q.2 := Iff.rfl

/-- Membership characterization for `wronskiChartX1 F .box`. -/
@[simp] theorem mem_wronskiChartX1_box {F : Type*} [CommRing F] {Q : F[X] × F[X]} :
    Q ∈ wronskiChartX1 F .box ↔ Polynomial.X + 1 ∣ Polynomial.wronskian Q.1 Q.2 := Iff.rfl

/-- Chart Schubert locus $X_\infty$ on $F[X] \times F[X]$ imposing monic degree-$n$ normalization
for `.dual` and strict Wronskian degree drop at $\infty$ for `.box`. -/
def wronskiChartXInfty (F : Type*) [CommRing F] (n : ℕ) :
    WronskiSchubertLabel → Set (F[X] × F[X])
  | .dual => wronskiPencilLocus F n
  | .box => {Q | (Polynomial.wronskian Q.1 Q.2).natDegree <
      2 * max Q.1.natDegree Q.2.natDegree - 2}

/-- The `.dual` chart locus at $\infty$ coincides with `wronskiPencilLocus F n`. -/
@[simp] theorem wronskiChartXInfty_dual (F : Type*) [CommRing F] (n : ℕ) :
    wronskiChartXInfty F n .dual = wronskiPencilLocus F n := by rfl

/-- Membership characterization for `wronskiChartXInfty F n .box`. -/
@[simp] theorem mem_wronskiChartXInfty_box {F : Type*} [CommRing F] {n : ℕ}
    {Q : F[X] × F[X]} :
    Q ∈ wronskiChartXInfty F n .box ↔
      (Polynomial.wronskian Q.1 Q.2).natDegree < 2 * max Q.1.natDegree Q.2.natDegree - 2 :=
  Iff.rfl

/-- Formal homogenization degree $\max(\max(\deg f_0, \deg f_1), n + 2)$ used for chart transitions
of a two-plane pencil $P = (f_0, f_1)$. -/
def wronskiHomDeg {F : Type*} [Semiring F] (n : ℕ) (P : F[X] × F[X]) : ℕ :=
  max (max P.1.natDegree P.2.natDegree) (n + 2)

/-- The first component degree is bounded above by `wronskiHomDeg n P`. -/
theorem natDegree_fst_le_wronskiHomDeg {F : Type*} [Semiring F] (n : ℕ) (P : F[X] × F[X]) :
    P.1.natDegree ≤ wronskiHomDeg n P :=
  (le_max_left _ _).trans (le_max_left _ _)

/-- The second component degree is bounded above by `wronskiHomDeg n P`. -/
theorem natDegree_snd_le_wronskiHomDeg {F : Type*} [Semiring F] (n : ℕ) (P : F[X] × F[X]) :
    P.2.natDegree ≤ wronskiHomDeg n P :=
  (le_max_right _ _).trans (le_max_left _ _)

/-- The formal homogenization degree `wronskiHomDeg n P` is at least `n + 2`. -/
theorem add_two_le_wronskiHomDeg {F : Type*} [Semiring F] (n : ℕ) (P : F[X] × F[X]) :
    n + 2 ≤ wronskiHomDeg n P :=
  le_max_right _ _

/-- Homogeneous Möbius pullback of a reference pencil $P \in F[X] \times F[X]$ to every ordered
marked triple $t \in A_3$ over a base configuration $a : \mathrm{Fin}\, n \to \mathbb{P}^1(F)$. -/
noncomputable def wronskiChartPullback {F : Type*} [Field F] {n : ℕ}
    (a : Fin n → P1 F) (P : F[X] × F[X]) (t : SpeyerTriple n) : F[X] × F[X] :=
  let c := P1.crossRatioCoeffs
    (SpeyerMark.evalP1 a t.fst) (SpeyerMark.evalP1 a t.snd) (SpeyerMark.evalP1 a t.trd)
  let A : F[X] := Polynomial.C c.2.2.2 * Polynomial.X + Polynomial.C c.2.1
  let B : F[X] := Polynomial.C c.2.2.1 * Polynomial.X + Polynomial.C c.1
  let σ : F := (c.1 * c.2.2.2 - c.2.1 * c.2.2.1)⁻¹ ^ (n + 1)
  let d : ℕ := wronskiHomDeg n P
  (Polynomial.homComp d P.1 A B, Polynomial.C σ * Polynomial.homComp d P.2 A B)

/-- At the standard chart `SpeyerTriple.std n` ($(0, 1, \infty)$), `wronskiChartPullback a P`
recovers $P$ identically for every $a$ and $P$. -/
@[simp] theorem wronskiChartPullback_std {F : Type*} [Field F] {n : ℕ}
    (a : Fin n → P1 F) (P : F[X] × F[X]) :
    wronskiChartPullback a P (SpeyerTriple.std n) = P := by
  have hd1 : P.1.natDegree ≤ wronskiHomDeg n P := natDegree_fst_le_wronskiHomDeg n P
  have hd2 : P.2.natDegree ≤ wronskiHomDeg n P := natDegree_snd_le_wronskiHomDeg n P
  dsimp only [wronskiChartPullback]
  rw [SpeyerTriple.std_fst, SpeyerTriple.std_snd, SpeyerTriple.std_trd, SpeyerMark.evalP1_zero,
    SpeyerMark.evalP1_one, SpeyerMark.evalP1_infty, P1.crossRatioCoeffs_zero_one_infty]
  simp [Polynomial.homComp_X_one hd1, Polynomial.homComp_X_one hd2]

/-- Ambient chart-compatible Wronski family inside $(A_3 \to F[X]^2) \times \mathbb{P}^1(F)^n$. -/
def wronskiAmbientFamily (F : Type*) [Field F] (n : ℕ) :
    Set ((SpeyerTriple n → F[X] × F[X]) × (Fin n → P1 F)) :=
  {y | y.1 = wronskiChartPullback y.2 (y.1 (SpeyerTriple.std n))}

/-- Membership characterization for `wronskiAmbientFamily F n`. -/
@[simp] theorem mem_wronskiAmbientFamily_iff {F : Type*} [Field F] {n : ℕ}
    {y : (SpeyerTriple n → F[X] × F[X]) × (Fin n → P1 F)} :
    y ∈ wronskiAmbientFamily F n ↔ y.1 = wronskiChartPullback y.2 (y.1 (SpeyerTriple.std n)) :=
  Iff.rfl

/-- Concrete Wronski instantiation of `speyerOpenFamily` over `openModuliM0 F n`. -/
def wronskiSpeyerOpenFamily (F : Type*) [Field F] (n : ℕ) :
    Set ((SpeyerTriple n → F[X] × F[X]) × (Fin n → P1 F)) :=
  speyerOpenFamily (wronskiChartX0 F) (wronskiChartX1 F) (wronskiChartXInfty F n)
    (wronskiAmbientFamily F n) (openModuliM0 F n) .dual .box

/-- Explicit definition of `wronskiSpeyerOpenFamily` in terms of `speyerOpenFamily`. -/
theorem wronskiSpeyerOpenFamily_def (F : Type*) [Field F] (n : ℕ) :
    wronskiSpeyerOpenFamily F n =
      speyerOpenFamily (wronskiChartX0 F) (wronskiChartX1 F) (wronskiChartXInfty F n)
        (wronskiAmbientFamily F n) (openModuliM0 F n) .dual .box := by rfl

section WronskiHelpers

variable {F : Type*} [Field F] {n : ℕ}

private noncomputable def chartC (a : Fin n → P1 F) (t : SpeyerTriple n) : F × F × F × F :=
  P1.crossRatioCoeffs
    (SpeyerMark.evalP1 a t.fst) (SpeyerMark.evalP1 a t.snd) (SpeyerMark.evalP1 a t.trd)

private noncomputable def chartA (a : Fin n → P1 F) (t : SpeyerTriple n) : F[X] :=
  Polynomial.C (chartC a t).2.2.2 * Polynomial.X + Polynomial.C (chartC a t).2.1

private noncomputable def chartB (a : Fin n → P1 F) (t : SpeyerTriple n) : F[X] :=
  Polynomial.C (chartC a t).2.2.1 * Polynomial.X + Polynomial.C (chartC a t).1

private noncomputable def chartDet (a : Fin n → P1 F) (t : SpeyerTriple n) : F :=
  (chartC a t).1 * (chartC a t).2.2.2 - (chartC a t).2.1 * (chartC a t).2.2.1

private theorem triple_evalP1_spec {a : Fin n → P1 F} (ha : a ∈ openModuliM0 F n)
    (t : SpeyerTriple n) :
    let p := SpeyerMark.evalP1 a t.fst
    let q := SpeyerMark.evalP1 a t.snd
    let r := SpeyerMark.evalP1 a t.trd
    (p ≠ q ∧ p ≠ r ∧ q ≠ r) ∧
      chartDet a t ≠ 0 ∧
      (chartC a t).1 * p.toVec 0 + (chartC a t).2.1 * p.toVec 1 = 0 ∧
      (chartC a t).1 * q.toVec 0 + (chartC a t).2.1 * q.toVec 1 =
        (chartC a t).2.2.1 * q.toVec 0 + (chartC a t).2.2.2 * q.toVec 1 ∧
      (chartC a t).2.2.1 * r.toVec 0 + (chartC a t).2.2.2 * r.toVec 1 = 0 := by
  have hinj := mem_openModuliM0_iff_injective_evalP1.mp ha
  have hpq : SpeyerMark.evalP1 a t.fst ≠ SpeyerMark.evalP1 a t.snd := mt hinj.eq_iff.mp t.fst_ne_snd
  have hpr : SpeyerMark.evalP1 a t.fst ≠ SpeyerMark.evalP1 a t.trd := mt hinj.eq_iff.mp t.fst_ne_trd
  have hqr : SpeyerMark.evalP1 a t.snd ≠ SpeyerMark.evalP1 a t.trd := mt hinj.eq_iff.mp t.snd_ne_trd
  exact ⟨⟨hpq, hpr, hqr⟩, P1.crossRatioCoeffs_spec hpq hpr hqr⟩

private theorem homComp_prod_X_add_C {α : Type*} (s : Finset α) (c : α → F) (A B : F[X]) :
    Polynomial.homComp s.card (∏ k ∈ s, (Polynomial.X + Polynomial.C (c k))) A B =
      ∏ k ∈ s, (A + Polynomial.C (c k) * B) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    have hdeg1 : (Polynomial.X + Polynomial.C (c j)).natDegree ≤ 1 := by
      rw [Polynomial.natDegree_X_add_C]
    have hdeg2 : (∏ k ∈ s, (Polynomial.X + Polynomial.C (c k))).natDegree ≤ s.card := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun k _ ↦ Polynomial.monic_X_add_C (c k)]; simp
    rw [Finset.card_insert_of_notMem hj, add_comm s.card 1, Finset.prod_insert hj,
      Finset.prod_insert hj, Polynomial.homComp_mul hdeg1 hdeg2, ih,
      Polynomial.homComp_add, Polynomial.homComp_one_X, Polynomial.homComp_C, pow_one]

private theorem homComp_add_pow_right {p : F[X]} {m : ℕ} (hp : p.natDegree ≤ m) (e : ℕ)
    (A B : F[X]) :
    Polynomial.homComp (m + e) p A B = Polynomial.homComp m p A B * B ^ e := by
  simpa using Polynomial.homComp_mul hp (by simp : (1 : F[X]).natDegree ≤ e) A B

private theorem wronskian_wronskiChartPullback {a : Fin n → P1 F} (ha : a ∈ openModuliM0 F n)
    (P : F[X] × F[X]) (t : SpeyerTriple n) :
    Polynomial.wronskian (wronskiChartPullback a P t).1 (wronskiChartPullback a P t).2 =
      Polynomial.C ((chartDet a t)⁻¹ ^ n) *
        Polynomial.homComp (2 * wronskiHomDeg n P - 2) (Polynomial.wronskian P.1 P.2)
          (chartA a t) (chartB a t) := by
  have hdet : chartDet a t ≠ 0 := (triple_evalP1_spec ha t).2.1
  have hd_pos : 1 ≤ wronskiHomDeg n P :=
    (Nat.le_add_left 1 (n + 1)).trans (add_two_le_wronskiHomDeg n P)
  have hd1 : P.1.natDegree ≤ wronskiHomDeg n P := natDegree_fst_le_wronskiHomDeg n P
  have hd2 : P.2.natDegree ≤ wronskiHomDeg n P := natDegree_snd_le_wronskiHomDeg n P
  have hwBA : Polynomial.wronskian (chartB a t) (chartA a t) = Polynomial.C (chartDet a t) := by
    simp only [Polynomial.wronskian, chartA, chartB, chartDet, Polynomial.derivative_add,
      Polynomial.derivative_mul, Polynomial.derivative_C, Polynomial.derivative_X,
      zero_mul, mul_one, zero_add, add_zero]
    ext k
    rcases k with _ | _ | k
    · simp only [Polynomial.coeff_sub, Polynomial.coeff_mul_C, Polynomial.coeff_add,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_zero, mul_zero, zero_add,
        Polynomial.coeff_C_zero]
      ring
    · simp only [Polynomial.coeff_sub, Polynomial.coeff_mul_C, Polynomial.coeff_add,
        Polynomial.coeff_C_mul, Nat.zero_add, Polynomial.coeff_X_one, mul_one,
        Polynomial.coeff_C_succ, add_zero]
      ring
    · simp only [Polynomial.coeff_sub, Polynomial.coeff_mul_C, Polynomial.coeff_add,
        Polynomial.coeff_C_mul, Polynomial.coeff_X, Nat.reduceEqDiff, ↓reduceIte, mul_zero,
        Polynomial.coeff_C_succ, add_zero, zero_mul, sub_self]
  change Polynomial.wronskian (Polynomial.homComp (wronskiHomDeg n P) P.1 (chartA a t) (chartB a t))
      (Polynomial.C ((chartDet a t)⁻¹ ^ (n + 1)) *
        Polynomial.homComp (wronskiHomDeg n P) P.2 (chartA a t) (chartB a t)) = _
  rw [Polynomial.wronskian_C_mul_right,
    Polynomial.wronskian_homComp hd_pos hd1 hd2 (chartA a t) (chartB a t), hwBA]
  have hdet_pow : (chartDet a t)⁻¹ ^ (n + 1) * chartDet a t = (chartDet a t)⁻¹ ^ n := by
    rw [pow_succ, mul_assoc, inv_mul_cancel₀ hdet, mul_one]
  rw [← mul_assoc, mul_right_comm _ _ (Polynomial.C (chartDet a t)), ← Polynomial.C_mul, hdet_pow]

/-- Forward projection property of `wronskiSpeyerOpenFamily`: any section in $\mathcal{Y}^\lambda$
projects to a point in `openModuliM0 F n` and a $(0, 1, \infty)$-chart pencil in
`wronskiPencilLocus F n` whose Wronskian equals `P1.curvePoly`. -/
theorem mem_wronskiSpeyerOpenFamily_proj
    {y : (SpeyerTriple n → F[X] × F[X]) × (Fin n → P1 F)}
    (hy : y ∈ wronskiSpeyerOpenFamily F n) :
    y.2 ∈ openModuliM0 F n ∧
      y.1 (SpeyerTriple.std n) ∈ wronskiPencilLocus F n ∧
      P1.curvePoly y.2 =
        Polynomial.wronskian (y.1 (SpeyerTriple.std n)).1 (y.1 (SpeyerTriple.std n)).2 := by
  -- Step 1: Extract the standard-chart pencil and express the base points in finite coordinates.
  rcases hy with ⟨hcomp, ha⟩
  rcases mem_speyerCompactFamily_iff.mp hcomp with ⟨hinf, hmarks⟩
  have hamb : y.1 = wronskiChartPullback y.2 (y.1 (SpeyerTriple.std n)) := hinf.1
  set P := y.1 (SpeyerTriple.std n)
  have hP : P ∈ wronskiPencilLocus F n := (hinf.2 (SpeyerTriple.std n)).2.2 rfl
  refine ⟨ha, hP, ?_⟩
  let c : Fin n → F := fun j ↦ (y.2 j).finiteCoord
  have hy2_eq : y.2 = fun j ↦ P1.finite (c j) := funext fun j ↦
    (P1.finite_finiteCoord (ha.2 j).2.2).symm
  have hc_inj : Function.Injective c := fun i j hij ↦ ha.1 (by
    rw [congrFun hy2_eq i, congrFun hy2_eq j, hij])
  -- Step 2: Deduce `(X + c_j) ∣ Wr(P)` from the `(0, a_j, ∞)` chart condition at `X = -1`.
  symm; rw [hy2_eq]
  refine P1.eq_curvePoly_of_monic_of_natDegree_le_of_dvd hc_inj hP.1 hP.2.le fun j ↦ ?_
  have hcj0 : (0 : F) ≠ c j := fun h0 ↦ (ha.2 j).1 (by
    have hj := congrFun hy2_eq j; simp [hj, ← h0])
  have hx1 : y.1 (SpeyerTriple.zeroMarkInfty j) ∈ wronskiChartX1 F .box :=
    ((hmarks j).2 (SpeyerTriple.zeroMarkInfty j)).2.1 rfl
  rw [mem_wronskiChartX1_box, hamb] at hx1
  have hwr := wronskian_wronskiChartPullback ha P (SpeyerTriple.zeroMarkInfty j)
  have hcoeffs : chartC y.2 (SpeyerTriple.zeroMarkInfty j) = (1, 0, 0, c j) := by
    simp only [chartC, SpeyerTriple.zeroMarkInfty_fst, SpeyerTriple.zeroMarkInfty_snd,
      SpeyerTriple.zeroMarkInfty_trd, SpeyerMark.evalP1_zero, SpeyerMark.evalP1_mark,
      SpeyerMark.evalP1_infty]
    rw [congrFun hy2_eq j, P1.crossRatioCoeffs_finite_finite_infty hcj0]; simp
  simp only [chartA, chartB, chartDet, hcoeffs, Polynomial.C_0, Polynomial.C_1, zero_mul,
    add_zero, zero_add, one_mul, mul_zero, sub_zero] at hwr
  have hW_deg : (Polynomial.wronskian P.1 P.2).natDegree ≤ 2 * wronskiHomDeg n P - 2 := by
    have hd_ge : n + 2 ≤ wronskiHomDeg n P := add_two_le_wronskiHomDeg n P
    have hWn := hP.2
    omega
  rw [Polynomial.homComp_one_right hW_deg] at hwr
  have hdvd_sub : Polynomial.X - Polynomial.C (-1 : F) ∣
      Polynomial.C ((c j)⁻¹ ^ n) *
        (Polynomial.wronskian P.1 P.2).comp (Polynomial.C (c j) * Polynomial.X) := by
    simpa [sub_eq_add_neg, hwr] using hx1
  have heval := Polynomial.dvd_iff_isRoot.mp hdvd_sub
  simp only [Polynomial.IsRoot.def, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
    Polynomial.eval_X, mul_neg, mul_one] at heval
  have hroot : (Polynomial.wronskian P.1 P.2).IsRoot (-c j) :=
    (mul_eq_zero.mp heval).resolve_left (pow_ne_zero n (inv_ne_zero hcj0.symm))
  simpa [sub_eq_add_neg] using Polynomial.dvd_iff_isRoot.mpr hroot

private theorem coeff_homComp_top {d : ℕ} (f : F[X]) (α β γ δ : F) :
    (Polynomial.homComp d f
      (Polynomial.C δ * Polynomial.X + Polynomial.C β)
      (Polynomial.C γ * Polynomial.X + Polynomial.C α)).coeff d =
      ∑ i ∈ Finset.range (d + 1), f.coeff i * δ ^ i * γ ^ (d - i) := by
  rw [Polynomial.homComp_def]
  change Polynomial.lcoeff F d _ = _; rw [map_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  change (Polynomial.C (f.coeff i) * (Polynomial.C δ * Polynomial.X + Polynomial.C β) ^ i *
      (Polynomial.C γ * Polynomial.X + Polynomial.C α) ^ (d - i)).coeff d = _
  have hi_le : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hlin_pow : ∀ (u v : F) (m : ℕ),
      ((Polynomial.C u * Polynomial.X + Polynomial.C v) ^ m).natDegree ≤ m ∧
        ((Polynomial.C u * Polynomial.X + Polynomial.C v) ^ m).coeff m = u ^ m := by
    intro u v m; induction m with
    | zero => simp
    | succ k ih =>
      have h1 : (Polynomial.C u * Polynomial.X + Polynomial.C v).natDegree ≤ 1 :=
        Polynomial.natDegree_linear_le
      refine ⟨(Polynomial.natDegree_mul_le).trans (add_le_add ih.1 h1), ?_⟩
      rw [pow_succ, Polynomial.coeff_mul_add_eq_of_natDegree_le ih.1 h1, ih.2]; simp [pow_succ]
  have hmul := Polynomial.coeff_mul_add_eq_of_natDegree_le
    (hlin_pow δ β i).1 (hlin_pow γ α (d - i)).1
  rw [show i + (d - i) = d by omega] at hmul
  rw [mul_assoc, Polynomial.coeff_C_mul, hmul, (hlin_pow δ β i).2, (hlin_pow γ α (d - i)).2,
    mul_assoc]

private theorem not_both_eval_neg_eq_zero {c : Fin n → F} (hc : Function.Injective c)
    {P : F[X] × F[X]}
    (hW : P1.curvePoly (fun k ↦ P1.finite (c k)) = Polynomial.wronskian P.1 P.2)
    (j : Fin n) : P.1.eval (-c j) ≠ 0 ∨ P.2.eval (-c j) ≠ 0 := by
  classical
  by_contra! hboth
  rcases (show Polynomial.X + Polynomial.C (c j) ∣ P.1 by
    simpa [sub_eq_add_neg] using (Polynomial.dvd_iff_isRoot (a := -c j)).mpr hboth.1) with ⟨h₀, hh₀⟩
  rcases (show Polynomial.X + Polynomial.C (c j) ∣ P.2 by
    simpa [sub_eq_add_neg] using (Polynomial.dvd_iff_isRoot (a := -c j)).mpr hboth.2) with ⟨h₁, hh₁⟩
  have hsq_dvd : (Polynomial.X + Polynomial.C (c j)) ^ 2 ∣ Polynomial.wronskian P.1 P.2 := by
    refine ⟨Polynomial.wronskian h₀ h₁, ?_⟩
    rw [hh₀, hh₁]
    simp only [Polynomial.wronskian, Polynomial.derivative_mul, Polynomial.derivative_add,
      Polynomial.derivative_X, Polynomial.derivative_C, add_zero, one_mul]; ring
  rw [← hW, P1.curvePoly_finite, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    sq] at hsq_dvd
  have hdvd_erase : Polynomial.X - Polynomial.C (-c j) ∣
      ∏ k ∈ Finset.univ.erase j, (Polynomial.X + Polynomial.C (c k)) := by
    simpa [sub_eq_add_neg] using
      (mul_dvd_mul_iff_left (Polynomial.monic_X_add_C (c j)).ne_zero).mp hsq_dvd
  have heval0 := Polynomial.dvd_iff_isRoot.mp hdvd_erase
  rw [Polynomial.IsRoot.def, Polynomial.eval_prod] at heval0
  obtain ⟨k, hk_mem, hk0⟩ := Finset.prod_eq_zero_iff.mp heval0
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C] at hk0
  exact (Finset.mem_erase.mp hk_mem).1 (hc (by linear_combination hk0))

private theorem wronskian_wronskiChartPullback_factor {a : Fin n → P1 F}
    (ha : a ∈ openModuliM0 F n) {P : F[X] × F[X]}
    (hW : P1.curvePoly a = Polynomial.wronskian P.1 P.2) (t : SpeyerTriple n) :
    Polynomial.wronskian (wronskiChartPullback a P t).1 (wronskiChartPullback a P t).2 =
      Polynomial.C ((chartDet a t)⁻¹ ^ n) *
        (∏ k : Fin n, (chartA a t + Polynomial.C (a k).finiteCoord * chartB a t)) *
          chartB a t ^ (2 * wronskiHomDeg n P - 2 - n) := by
  have ha_eq : a = fun k ↦ P1.finite (a k).finiteCoord := funext fun k ↦
    (P1.finite_finiteCoord (ha.2 k).2.2).symm
  have hd_ge : n + 2 ≤ wronskiHomDeg n P := add_two_le_wronskiHomDeg n P
  have hcp : P1.curvePoly a = ∏ k : Fin n, (Polynomial.X + Polynomial.C (a k).finiteCoord) := by
    conv_lhs => rw [ha_eq]; exact P1.curvePoly_finite _
  have hdeg_prod :
      (∏ k : Fin n, (Polynomial.X + Polynomial.C (a k).finiteCoord)).natDegree ≤ n := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun k _ ↦ Polynomial.monic_X_add_C _]; simp
  have hprod_hc := homComp_prod_X_add_C (Finset.univ : Finset (Fin n))
    (fun k ↦ (a k).finiteCoord) (chartA a t) (chartB a t)
  rw [Finset.card_fin] at hprod_hc
  rw [wronskian_wronskiChartPullback ha P t, ← hW, hcp]
  conv_lhs =>
    rw [show 2 * wronskiHomDeg n P - 2 = n + (2 * wronskiHomDeg n P - 2 - n) by omega,
      homComp_add_pow_right hdeg_prod _ (chartA a t) (chartB a t), hprod_hc]
  rw [← mul_assoc]

private theorem chartPullback_schubert_infty {a : Fin n → P1 F} (ha : a ∈ openModuliM0 F n)
    {P : F[X] × F[X]} (hW : P1.curvePoly a = Polynomial.wronskian P.1 P.2) (t : SpeyerTriple n) :
    (t.fst = .infty → wronskiChartPullback a P t ∈ wronskiChartX0 F .dual) ∧
      (t.snd = .infty → wronskiChartPullback a P t ∈ wronskiChartX1 F .dual) ∧
      (t.trd = .infty → wronskiChartPullback a P t ∈ wronskiChartXInfty F n .dual) := by
  obtain ⟨htr, _, hp0, hq_eq, _⟩ := triple_evalP1_spec ha t
  have hd_ge : n + 2 ≤ wronskiHomDeg n P := add_two_le_wronskiHomDeg n P
  have he_ge : 2 ≤ 2 * wronskiHomDeg n P - 2 - n := by omega
  refine ⟨fun hfst ↦ ?_, fun hsnd ↦ ?_, fun htrd ↦ ?_⟩
  · have hα0 : (chartC a t).1 = 0 := by rw [hfst] at hp0; simpa using hp0
    rw [mem_wronskiChartX0_dual, wronskian_wronskiChartPullback_factor ha hW]
    have hX_dvd : Polynomial.X ∣ chartB a t := by simp [chartB, hα0]
    exact (dvd_trans (pow_dvd_pow _ he_ge) (pow_dvd_pow_of_dvd hX_dvd _)).trans (dvd_mul_left _ _)
  · have hαγ : (chartC a t).1 = (chartC a t).2.2.1 := by rw [hsnd] at hq_eq; simpa using hq_eq
    rw [mem_wronskiChartX1_dual, wronskian_wronskiChartPullback_factor ha hW]
    have hX1_dvd : Polynomial.X + 1 ∣ chartB a t :=
      ⟨Polynomial.C (chartC a t).2.2.1, by simp only [chartB, hαγ]; ring⟩
    exact (dvd_trans (pow_dvd_pow _ he_ge) (pow_dvd_pow_of_dvd hX1_dvd _)).trans (dvd_mul_left _ _)
  · have hp_fin : SpeyerMark.evalP1 a t.fst ≠ P1.infty := by
      rw [← SpeyerMark.evalP1_infty a, ← htrd]; exact htr.2.1
    have hq_fin : SpeyerMark.evalP1 a t.snd ≠ P1.infty := by
      rw [← SpeyerMark.evalP1_infty a, ← htrd]; exact htr.2.2
    let u := (SpeyerMark.evalP1 a t.fst).finiteCoord
    let v := (SpeyerMark.evalP1 a t.snd).finiteCoord
    have huv : u ≠ v := fun h_eq ↦ htr.1 (by
      rw [← P1.finite_finiteCoord hp_fin, ← P1.finite_finiteCoord hq_fin]
      exact congrArg P1.finite h_eq)
    have hvu : v - u ≠ 0 := sub_ne_zero.mpr huv.symm
    have hcoeffs : chartC a t = (1, -u, 0, v - u) := by
      dsimp only [chartC]
      rw [htrd, SpeyerMark.evalP1_infty, ← P1.finite_finiteCoord hp_fin,
        ← P1.finite_finiteCoord hq_fin]
      exact P1.crossRatioCoeffs_finite_finite_infty huv
    have hWr_eq :
        Polynomial.wronskian (wronskiChartPullback a P t).1 (wronskiChartPullback a P t).2 =
          ∏ k : Fin n, (Polynomial.X + Polynomial.C (((a k).finiteCoord - u) / (v - u))) := by
      rw [wronskian_wronskiChartPullback_factor ha hW t]
      simp only [chartA, chartB, chartDet, hcoeffs, Polynomial.C_0, Polynomial.C_1, zero_mul,
        zero_add, one_pow, mul_one, mul_zero, sub_zero, one_mul]
      have hfac : ∀ k : Fin n,
          Polynomial.C (v - u) * Polynomial.X + Polynomial.C (-u) +
              Polynomial.C (a k).finiteCoord =
            Polynomial.C (v - u) *
              (Polynomial.X + Polynomial.C (((a k).finiteCoord - u) / (v - u))) := by
        intro k
        rw [mul_add, ← Polynomial.C_mul, mul_div_cancel₀ _ hvu, add_assoc, ← Polynomial.C_add]
        congr 2; ring
      simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin,
        ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul, ← mul_pow, inv_mul_cancel₀ hvu,
        one_pow, Polynomial.C_1, one_mul]
    rw [wronskiChartXInfty_dual, mem_wronskiPencilLocus_iff, hWr_eq]
    exact ⟨Polynomial.monic_prod_of_monic _ _ fun k _ ↦ Polynomial.monic_X_add_C _,
      by rw [Polynomial.natDegree_prod_of_monic _ _ fun k _ ↦ Polynomial.monic_X_add_C _]; simp⟩

private theorem chartPullback_schubert_mark {a : Fin n → P1 F} (ha : a ∈ openModuliM0 F n)
    {P : F[X] × F[X]} (hW : P1.curvePoly a = Polynomial.wronskian P.1 P.2) (j : Fin n)
    (t : SpeyerTriple n) :
    (t.fst = .mark j → wronskiChartPullback a P t ∈ wronskiChartX0 F .box) ∧
      (t.snd = .mark j → wronskiChartPullback a P t ∈ wronskiChartX1 F .box) ∧
      (t.trd = .mark j → wronskiChartPullback a P t ∈ wronskiChartXInfty F n .box) := by
  let coords : Fin n → F := fun k ↦ (a k).finiteCoord
  have ha_eq : a = fun k ↦ P1.finite (coords k) := funext fun k ↦
    (P1.finite_finiteCoord (ha.2 k).2.2).symm
  have hcoords_inj : Function.Injective coords := fun i₁ i₂ hij ↦ ha.1 (by
    rw [congrFun ha_eq i₁, congrFun ha_eq i₂, hij])
  obtain ⟨_, hdet, hp0, hq_eq, hr0⟩ := triple_evalP1_spec ha t
  set d := wronskiHomDeg n P
  have hd_ge : n + 2 ≤ d := add_two_le_wronskiHomDeg n P
  refine ⟨fun hfst ↦ ?_, fun hsnd ↦ ?_, fun htrd ↦ ?_⟩
  · -- First slot is `a_j`: `X` divides the `j`-th linear factor `A_t + c_j B_t`.
    have htop0 : (chartC a t).1 * (a j).finiteCoord + (chartC a t).2.1 = 0 := by
      rw [hfst, SpeyerMark.evalP1_mark, congrFun ha_eq j] at hp0; simpa [coords] using hp0
    have hc21 : Polynomial.C (chartC a t).2.1 =
        -(Polynomial.C (chartC a t).1 * Polynomial.C (a j).finiteCoord) := by
      rw [← Polynomial.C_mul, ← Polynomial.C_neg]; congr 1; linear_combination htop0
    rw [mem_wronskiChartX0_box, wronskian_wronskiChartPullback_factor ha hW]
    refine dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ?_ _) _
    refine (?_ : Polynomial.X ∣ _).trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ j))
    exact ⟨Polynomial.C (chartC a t).2.2.2 +
      Polynomial.C (a j).finiteCoord * Polynomial.C (chartC a t).2.2.1,
      by simp only [chartA, chartB, hc21]; ring⟩
  · -- Second slot is `a_j`: `X + 1` divides the `j`-th linear factor `A_t + c_j B_t`.
    have htop_eq : (chartC a t).1 * (a j).finiteCoord + (chartC a t).2.1 =
        (chartC a t).2.2.1 * (a j).finiteCoord + (chartC a t).2.2.2 := by
      rw [hsnd, SpeyerMark.evalP1_mark, congrFun ha_eq j] at hq_eq; simpa [coords] using hq_eq
    have hc21 : Polynomial.C (chartC a t).2.1 =
        Polynomial.C (chartC a t).2.2.1 * Polynomial.C (a j).finiteCoord +
          Polynomial.C (chartC a t).2.2.2 -
          Polynomial.C (chartC a t).1 * Polynomial.C (a j).finiteCoord := by
      simp only [← Polynomial.C_mul, ← Polynomial.C_add, ← Polynomial.C_sub]
      congr 1; linear_combination htop_eq
    rw [mem_wronskiChartX1_box, wronskian_wronskiChartPullback_factor ha hW]
    refine dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ?_ _) _
    refine (?_ : Polynomial.X + 1 ∣ _).trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ j))
    exact ⟨Polynomial.C (chartC a t).2.2.2 +
      Polynomial.C (a j).finiteCoord * Polynomial.C (chartC a t).2.2.1,
      by simp only [chartA, chartB, hc21]; ring⟩
  · -- Third slot is `a_j`: show strict Wronskian degree drop `deg Wr < 2 d - 2`.
    -- Step 1: Bound the pulled-back Wronskian degree by `2 d - 3` since `A_t + c_j B_t` is
    -- constant.
    have hn_pos : 1 ≤ n := Nat.succ_le_of_lt (Nat.zero_lt_of_lt j.2)
    have hbot0 : (chartC a t).2.2.1 * coords j + (chartC a t).2.2.2 = 0 := by
      rw [htrd, SpeyerMark.evalP1_mark, congrFun ha_eq j] at hr0; simpa using hr0
    have hγ_ne : (chartC a t).2.2.1 ≠ 0 := fun hγ0 ↦ hdet (by
      rw [hγ0, zero_mul, zero_add] at hbot0
      simp only [chartDet, hγ0, hbot0]; ring)
    have hδ_eq : (chartC a t).2.2.2 = -(chartC a t).2.2.1 * coords j := by linear_combination hbot0
    have hprod_deg :
        (∏ k : Fin n, (chartA a t + Polynomial.C (a k).finiteCoord * chartB a t)).natDegree ≤
          n - 1 := by
      classical
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      have hj_const : chartA a t + Polynomial.C (a j).finiteCoord * chartB a t =
          Polynomial.C ((chartC a t).2.1 + coords j * (chartC a t).1) := by
        ext m; rcases m with _ | _ | m
        · simp [chartA, chartB, coords]
        · simp only [chartA, chartB, coords, Polynomial.coeff_add, Polynomial.coeff_C_mul,
            Nat.zero_add, Polynomial.coeff_X_one, mul_one, Polynomial.coeff_C_succ, add_zero]
          linear_combination hbot0
        · simp [chartA, chartB]
      rw [hj_const]
      refine (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_prod_le _ _).trans ?_)
      have hlin : ∀ k ∈ Finset.univ.erase j,
          (chartA a t + Polynomial.C (a k).finiteCoord * chartB a t).natDegree ≤ 1 := fun k _ ↦
        (Polynomial.natDegree_add_le _ _).trans (max_le Polynomial.natDegree_linear_le
          ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_linear_le))
      exact (Finset.sum_le_sum hlin).trans (by simp [Finset.card_erase_of_mem (Finset.mem_univ j)])
    have hBe_deg : (chartB a t ^ (2 * d - 2 - n)).natDegree ≤ 2 * d - 2 - n := by
      rw [chartB]
      refine Polynomial.natDegree_pow_le.trans ?_
      have hlin := Polynomial.natDegree_linear_le (a := (chartC a t).2.2.1) (b := (chartC a t).1)
      exact (Nat.mul_le_mul_left _ hlin).trans (Nat.mul_one _).le
    have hWr_le : (Polynomial.wronskian (wronskiChartPullback a P t).1
        (wronskiChartPullback a P t).2).natDegree ≤ 2 * d - 3 := by
      rw [wronskian_wronskiChartPullback_factor ha hW t]
      exact (Polynomial.natDegree_mul_le.trans
        (add_le_add ((Polynomial.natDegree_C_mul_le _ _).trans hprod_deg) hBe_deg)).trans
        (by omega)
    -- Step 2: Evaluate degree-`d` top coefficients via `q.eval (-coords j)`.
    have hd1 : P.1.natDegree ≤ d := natDegree_fst_le_wronskiHomDeg n P
    have hd2 : P.2.natDegree ≤ d := natDegree_snd_le_wronskiHomDeg n P
    have hg1_le : (wronskiChartPullback a P t).1.natDegree ≤ d :=
      (Polynomial.natDegree_homComp_le d P.1
        Polynomial.natDegree_linear_le Polynomial.natDegree_linear_le).trans (Nat.mul_one d).le
    have hg2_le : (wronskiChartPullback a P t).2.natDegree ≤ d :=
      (Polynomial.natDegree_C_mul_le _ _).trans
        ((Polynomial.natDegree_homComp_le d P.2
          Polynomial.natDegree_linear_le Polynomial.natDegree_linear_le).trans (Nat.mul_one d).le)
    have heval_coeff : ∀ q : F[X], q.natDegree ≤ d →
        (Polynomial.homComp d q (chartA a t) (chartB a t)).coeff d =
          (chartC a t).2.2.1 ^ d * q.eval (-coords j) := by
      intro q hq
      rw [chartA, chartB, coeff_homComp_top q, hδ_eq,
        q.eval_eq_sum_range' (Nat.lt_succ_of_le hq), Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_le : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [show (-(chartC a t).2.2.1 * coords j) ^ i =
            (chartC a t).2.2.1 ^ i * (-coords j) ^ i by ring,
        show (chartC a t).2.2.1 ^ d = (chartC a t).2.2.1 ^ i * (chartC a t).2.2.1 ^ (d - i) by
          rw [← pow_add, Nat.add_sub_of_le hi_le]]
      ring
    -- Step 3: Conclude `max (deg g₀) (deg g₁) = d` from non-simultaneous vanishing at `-coords j`.
    have hmax_eq :
        max (wronskiChartPullback a P t).1.natDegree (wronskiChartPullback a P t).2.natDegree =
          d := by
      refine le_antisymm (max_le hg1_le hg2_le) ?_
      rcases not_both_eval_neg_eq_zero hcoords_inj (ha_eq ▸ hW) j with h1_ne | h2_ne
      · refine (Polynomial.le_natDegree_of_ne_zero ?_).trans (le_max_left _ _)
        change (Polynomial.homComp d P.1 (chartA a t) (chartB a t)).coeff d ≠ 0
        rw [heval_coeff P.1 hd1]; exact mul_ne_zero (pow_ne_zero d hγ_ne) h1_ne
      · refine (Polynomial.le_natDegree_of_ne_zero ?_).trans (le_max_right _ _)
        change (Polynomial.C ((chartDet a t)⁻¹ ^ (n + 1)) *
          Polynomial.homComp d P.2 (chartA a t) (chartB a t)).coeff d ≠ 0
        rw [Polynomial.coeff_C_mul, heval_coeff P.2 hd2]
        exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hdet))
          (mul_ne_zero (pow_ne_zero d hγ_ne) h2_ne)
    rw [mem_wronskiChartXInfty_box, hmax_eq]; omega

/-- Reverse section constructor for `wronskiSpeyerOpenFamily`: homogeneous Möbius pullback
`wronskiChartPullback a P` satisfies all Speyer Schubert conditions across $A_3$ whenever
`a ∈ openModuliM0 F n` and `P1.curvePoly a = wronskian P.1 P.2`. -/
theorem wronskiChartPullback_mem_wronskiSpeyerOpenFamily {a : Fin n → P1 F}
    (ha : a ∈ openModuliM0 F n) {P : F[X] × F[X]}
    (hW : P1.curvePoly a = Polynomial.wronskian P.1 P.2) :
    (wronskiChartPullback a P, a) ∈ wronskiSpeyerOpenFamily F n := by
  have hamb : (wronskiChartPullback a P, a) ∈ wronskiAmbientFamily F n := by
    simp
  rw [wronskiSpeyerOpenFamily_def, mem_speyerOpenFamily_iff, mem_speyerCompactFamily_iff]
  exact ⟨⟨⟨hamb, fun t ↦ chartPullback_schubert_infty ha hW t⟩,
    fun j ↦ ⟨hamb, fun t ↦ chartPullback_schubert_mark ha hW j t⟩⟩, ha⟩

end WronskiHelpers

/-- **Canonical Open Wronski–Speyer Equivalence**: over any field $F$, base projection together with
evaluation on the standard chart $(0, 1, \infty)$ identifies `wronskiSpeyerOpenFamily F n` with
pairs `(a, P)` in `openModuliM0 F n × wronskiPencilLocus F n` satisfying
`P1.curvePoly a = wronskian P.1 P.2`. -/
noncomputable def wronskiSpeyerOpenEquiv (F : Type*) [Field F] (n : ℕ) :
    wronskiSpeyerOpenFamily F n ≃
      {aP : openModuliM0 F n × wronskiPencilLocus F n //
        P1.curvePoly aP.1.1 = Polynomial.wronskian aP.2.1.1 aP.2.1.2} where
  toFun y :=
    let hf := mem_wronskiSpeyerOpenFamily_proj y.2
    ⟨(⟨y.1.2, hf.1⟩, ⟨y.1.1 (SpeyerTriple.std n), hf.2.1⟩), hf.2.2⟩
  invFun aP :=
    ⟨(wronskiChartPullback aP.1.1.1 aP.1.2.1, aP.1.1.1),
      wronskiChartPullback_mem_wronskiSpeyerOpenFamily aP.1.1.2 aP.2⟩
  left_inv y := Subtype.ext (Prod.ext y.2.1.1.1.symm rfl)
  right_inv aP :=
    Subtype.ext (Prod.ext rfl (Subtype.ext (wronskiChartPullback_std aP.1.1.1 aP.1.2.1)))

/-- The base component of `wronskiSpeyerOpenEquiv F n y` is `y.1.2`. -/
@[simp] theorem wronskiSpeyerOpenEquiv_apply_base {F : Type*} [Field F] {n : ℕ}
    (y : wronskiSpeyerOpenFamily F n) :
    ((wronskiSpeyerOpenEquiv F n y).1.1 : Fin n → P1 F) = y.1.2 := by rfl

/-- The pencil component of `wronskiSpeyerOpenEquiv F n y` is the standard-chart evaluation
`y.1.1 (SpeyerTriple.std n)`. -/
@[simp] theorem wronskiSpeyerOpenEquiv_apply_pencil {F : Type*} [Field F] {n : ℕ}
    (y : wronskiSpeyerOpenFamily F n) :
    ((wronskiSpeyerOpenEquiv F n y).1.2 : F[X] × F[X]) = y.1.1 (SpeyerTriple.std n) := by rfl

/-- The base component of `(wronskiSpeyerOpenEquiv F n).symm aP` recovers `aP.1.1.1`. -/
@[simp] theorem wronskiSpeyerOpenEquiv_symm_apply_base {F : Type*} [Field F] {n : ℕ}
    (aP : {aP : openModuliM0 F n × wronskiPencilLocus F n //
      P1.curvePoly aP.1.1 = Polynomial.wronskian aP.2.1.1 aP.2.1.2}) :
    ((wronskiSpeyerOpenEquiv F n).symm aP).1.2 = aP.1.1.1 := by rfl

/-- On chart `t`, `(wronskiSpeyerOpenEquiv F n).symm aP` evaluates `wronskiChartPullback`. -/
@[simp] theorem wronskiSpeyerOpenEquiv_symm_apply_chart {F : Type*} [Field F] {n : ℕ}
    (aP : {aP : openModuliM0 F n × wronskiPencilLocus F n //
      P1.curvePoly aP.1.1 = Polynomial.wronskian aP.2.1.1 aP.2.1.2})
    (t : SpeyerTriple n) :
    ((wronskiSpeyerOpenEquiv F n).symm aP).1.1 t =
      wronskiChartPullback aP.1.1.1 aP.1.2.1 t := by rfl

/-! ### Marked nodal chains of projective lines and component polynomial factorization -/

/-- A *marked chain of projective lines* $C = C_0 \cup \dots \cup C_k$ with $n$ finite variable
markings over $F$, recording the component index `b₀ : Fin (k + 1)` of $1$, the component
assignment `compIdx : Fin n → Fin (k + 1)` ($b_j$), and the affine coordinate `coord : Fin n → F`
($c_j$). -/
@[ext]
structure MarkedLineChain (F : Type*) (n k : ℕ) : Type _ where
  /-- Component index $b_0 \in \{0, \dots, k\}$ carrying the marked point $1$. -/
  b₀ : Fin (k + 1)
  /-- Component index $b_j \in \{0, \dots, k\}$ carrying the $j$-th variable marking. -/
  compIdx : Fin n → Fin (k + 1)
  /-- Affine coordinate $c_j \in F$ of the $j$-th variable marking on $C_{b_j}$. -/
  coord : Fin n → F

namespace MarkedLineChain

section Multiplicity

variable {F : Type*} {n k : ℕ}

/-- Default marked line chain over an inhabited carrier `F`. -/
instance instInhabited [Inhabited F] : Inhabited (MarkedLineChain F n k) :=
  ⟨⟨0, fun _ ↦ 0, fun _ ↦ default⟩⟩

/-- Multiplicity $\mu_i = |\{j \mid b_j = i\}|$ of markings supported on component $C_i$. -/
def compMultiplicity (C : MarkedLineChain F n k) (i : Fin (k + 1)) : ℕ :=
  #{j : Fin n | C.compIdx j = i}

/-- Explicit cardinality formula for `MarkedLineChain.compMultiplicity`. -/
theorem compMultiplicity_def (C : MarkedLineChain F n k) (i : Fin (k + 1)) :
    C.compMultiplicity i = #{j : Fin n | C.compIdx j = i} := by rfl

/-- Fiber partition identity $\sum_{i=0}^k \mu_i = n$ for `MarkedLineChain.compMultiplicity`. -/
theorem sum_compMultiplicity (C : MarkedLineChain F n k) :
    ∑ i : Fin (k + 1), C.compMultiplicity i = n := by
  simpa [compMultiplicity] using
    (Finset.card_eq_sum_card_fiberwise (f := C.compIdx) (s := Finset.univ) (t := Finset.univ)
      (fun j _ ↦ Finset.mem_univ (C.compIdx j))).symm.trans (Finset.card_fin n)

end Multiplicity

section ContractedMark

variable {F : Type*} [Zero F] {n k : ℕ}

/-- Contracted marking $a_j^{(i)} \in \mathbb{P}^1(F)$ on component $C_i$: equals `P1.finite 0`
if $b_j < i$, `P1.finite (c_j)` if $b_j = i$, and `P1.infty` if $b_j > i$. -/
def contractedMark (C : MarkedLineChain F n k) (i : Fin (k + 1)) (j : Fin n) : P1 F :=
  if C.compIdx j < i then P1.finite 0
  else if C.compIdx j = i then P1.finite (C.coord j)
  else P1.infty

/-- Explicit piecewise formula for `MarkedLineChain.contractedMark`. -/
theorem contractedMark_def (C : MarkedLineChain F n k) (i : Fin (k + 1)) (j : Fin n) :
    C.contractedMark i j =
      if C.compIdx j < i then P1.finite 0
      else if C.compIdx j = i then P1.finite (C.coord j)
      else P1.infty := by rfl

/-- When $b_j < i$, `C.contractedMark i j` contracts to `P1.finite 0`. -/
@[simp, grind =] theorem contractedMark_of_lt (C : MarkedLineChain F n k)
    {i : Fin (k + 1)} {j : Fin n} (h : C.compIdx j < i) :
    C.contractedMark i j = P1.finite 0 := by simp [contractedMark, h]

/-- When $b_j = i$, `C.contractedMark i j` equals `P1.finite (C.coord j)`. -/
@[simp, grind =] theorem contractedMark_of_eq (C : MarkedLineChain F n k)
    {i : Fin (k + 1)} {j : Fin n} (h : C.compIdx j = i) :
    C.contractedMark i j = P1.finite (C.coord j) := by simp [contractedMark, h]

/-- When $i < b_j$, `C.contractedMark i j` contracts to `P1.infty`. -/
@[simp, grind =] theorem contractedMark_of_gt (C : MarkedLineChain F n k)
    {i : Fin (k + 1)} {j : Fin n} (h : i < C.compIdx j) :
    C.contractedMark i j = P1.infty := by simp [contractedMark, not_lt.mpr h.le, h.ne']

end ContractedMark

section CompCurvePoly

variable {F : Type*} [CommSemiring F] {n k : ℕ}

/-- Component curve polynomial $\mathrm{pol}^{(i)}(C, X) = \mathrm{pol}(a^{(i)}, X) \in F[X]$ on
the $i$-th component $C_i$. -/
noncomputable def compCurvePoly (C : MarkedLineChain F n k) (i : Fin (k + 1)) : F[X] :=
  P1.curvePoly (C.contractedMark i)

/-- Explicit defining formula for `MarkedLineChain.compCurvePoly`. -/
theorem compCurvePoly_def (C : MarkedLineChain F n k) (i : Fin (k + 1)) :
    C.compCurvePoly i = P1.curvePoly (C.contractedMark i) := by rfl

/-- Every component curve polynomial `C.compCurvePoly i` is monic. -/
theorem monic_compCurvePoly (C : MarkedLineChain F n k) (i : Fin (k + 1)) :
    (C.compCurvePoly i).Monic := P1.monic_curvePoly (C.contractedMark i)

/-- **Chain factorization of component curve polynomials**: over any commutative semiring $F$,
$\mathrm{pol}^{(i)}(C, X) = X^{|\{j \mid b_j < i\}|} \prod_{b_j = i} (X + c_j)$. -/
theorem compCurvePoly_eq (C : MarkedLineChain F n k) (i : Fin (k + 1)) :
    C.compCurvePoly i =
      Polynomial.X ^ #{j : Fin n | C.compIdx j < i} *
        ∏ j ∈ Finset.univ.filter (fun j ↦ C.compIdx j = i),
          (Polynomial.X + Polynomial.C (C.coord j)) := by
  rw [compCurvePoly, P1.curvePoly_def]
  let sLt : Finset (Fin n) := Finset.univ.filter (fun j ↦ C.compIdx j < i)
  let sEq : Finset (Fin n) := Finset.univ.filter (fun j ↦ C.compIdx j = i)
  let sGt : Finset (Fin n) := Finset.univ.filter (fun j ↦ i < C.compIdx j)
  have hdisj₁ : Disjoint sLt sEq := Finset.disjoint_filter.mpr fun j _ hlt heq ↦ (heq ▸ hlt).false
  have hdisj₂ : Disjoint (sLt ∪ sEq) sGt := by
    rw [Finset.disjoint_union_left]
    exact ⟨Finset.disjoint_filter.mpr fun j _ hlt hgt ↦ (hlt.trans hgt).false,
      Finset.disjoint_filter.mpr fun j _ heq hgt ↦ (heq ▸ hgt).false⟩
  have hunion : sLt ∪ sEq ∪ sGt = Finset.univ := by
    ext j; simp only [sLt, sEq, sGt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun _ ↦ trivial, fun _ ↦ by
      rcases lt_trichotomy (C.compIdx j) i with hlt | heq | hgt
      · exact Or.inl (Or.inl hlt)
      · exact Or.inl (Or.inr heq)
      · exact Or.inr hgt⟩
  conv_lhs => rw [← hunion]
  rw [Finset.prod_union hdisj₂, Finset.prod_union hdisj₁]
  have hLt : ∏ j ∈ sLt, P1.linearFactor (C.contractedMark i j) = Polynomial.X ^ sLt.card := by
    have hcongr : ∀ j ∈ sLt, P1.linearFactor (C.contractedMark i j) = Polynomial.X := fun j hj ↦ by
      rw [contractedMark_of_lt C (Finset.mem_filter.mp hj).2]; simp
    rw [Finset.prod_congr rfl hcongr, Finset.prod_const]
  have hEq : ∏ j ∈ sEq, P1.linearFactor (C.contractedMark i j) =
      ∏ j ∈ sEq, (Polynomial.X + Polynomial.C (C.coord j)) :=
    Finset.prod_congr rfl fun j hj ↦ by
      rw [contractedMark_of_eq C (Finset.mem_filter.mp hj).2, P1.linearFactor_finite]
  have hGt : ∏ j ∈ sGt, P1.linearFactor (C.contractedMark i j) = 1 :=
    Finset.prod_eq_one fun j hj ↦ by
      rw [contractedMark_of_gt C (Finset.mem_filter.mp hj).2, P1.linearFactor_infty]
  rw [hLt, hEq, hGt, mul_one]

/-- Over a nontrivial commutative semiring, `C.compCurvePoly i` has exact degree
$|\{j \mid b_j \le i\}|$. -/
theorem natDegree_compCurvePoly [Nontrivial F] (C : MarkedLineChain F n k) (i : Fin (k + 1)) :
    (C.compCurvePoly i).natDegree = #{j : Fin n | C.compIdx j ≤ i} := by
  rw [compCurvePoly_eq]
  have hm1 : (Polynomial.X ^ #{j : Fin n | C.compIdx j < i} : F[X]).Monic :=
    Polynomial.monic_X_pow _
  have hm2 : (∏ j ∈ Finset.univ.filter (fun j ↦ C.compIdx j = i),
      (Polynomial.X + Polynomial.C (C.coord j))).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_add_C _
  rw [hm1.natDegree_mul hm2, Polynomial.natDegree_X_pow,
    Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_add_C _]
  simp only [Polynomial.natDegree_X_add_C, Finset.sum_const, smul_eq_mul, mul_one]
  have hdisj : Disjoint
      (Finset.univ.filter (fun j : Fin n ↦ C.compIdx j < i))
      (Finset.univ.filter (fun j : Fin n ↦ C.compIdx j = i)) :=
    Finset.disjoint_filter.mpr fun _ _ hlt heq ↦ (heq ▸ hlt).false
  rw [← Finset.card_union_of_disjoint hdisj]; congr 1; ext j; simp [le_iff_lt_or_eq]

end CompCurvePoly

end MarkedLineChain

/-! ### Non-vacuity and non-tautology witnesses over `ℚ` -/

section Witnesses

private theorem wronskian_rat_witness_cubic :
    Polynomial.wronskian (1 : ℚ[X])
      (Polynomial.C (1 / 3 : ℚ) * Polynomial.X ^ 3 +
        Polynomial.C (5 / 2 : ℚ) * Polynomial.X ^ 2 + Polynomial.C 6 * Polynomial.X) =
      (Polynomial.X + Polynomial.C 2) * (Polynomial.X + Polynomial.C 3) := by
  rw [Polynomial.wronskian, Polynomial.derivative_one, zero_mul, sub_zero, one_mul,
    Polynomial.derivative_add, Polynomial.derivative_add, Polynomial.derivative_C_mul,
    Polynomial.derivative_C_mul, Polynomial.derivative_C_mul, Polynomial.derivative_X_pow,
    Polynomial.derivative_X_pow, Polynomial.derivative_X]
  have hc1 : Polynomial.C (1 / 3 : ℚ) * Polynomial.C (3 : ℚ) = 1 := by
    rw [← Polynomial.C_mul]; norm_num
  have hc2 : Polynomial.C (5 / 2 : ℚ) * Polynomial.C (2 : ℚ) =
      Polynomial.C 2 + Polynomial.C 3 := by rw [← Polynomial.C_mul, ← Polynomial.C_add]; norm_num
  have hc6 : Polynomial.C (6 : ℚ) = Polynomial.C 2 * Polynomial.C 3 := by
    rw [← Polynomial.C_mul]; norm_num
  norm_num; rw [← mul_assoc, hc1, ← mul_assoc, hc2, hc6]; ring

/-- Concrete positive witness in `wronskiPencilLocus ℚ 2`: `(1, (1/3) X^3 + (5/2) X^2 + 6 X)`. -/
theorem exists_mem_wronskiPencilLocus_rat : ∃ P : ℚ[X] × ℚ[X], P ∈ wronskiPencilLocus ℚ 2 := by
  refine ⟨(1, Polynomial.C (1 / 3 : ℚ) * Polynomial.X ^ 3 +
      Polynomial.C (5 / 2 : ℚ) * Polynomial.X ^ 2 + Polynomial.C 6 * Polynomial.X), ?_⟩
  rw [mem_wronskiPencilLocus_iff, wronskian_rat_witness_cubic]
  exact ⟨(Polynomial.monic_X_add_C 2).mul (Polynomial.monic_X_add_C 3), by
    rw [(Polynomial.monic_X_add_C (2 : ℚ)).natDegree_mul (Polynomial.monic_X_add_C 3),
      Polynomial.natDegree_X_add_C, Polynomial.natDegree_X_add_C]⟩

/-- Concrete negative witness for `wronskiPencilLocus ℚ 2`: `(1, 1)` has zero Wronskian. -/
theorem exists_not_mem_wronskiPencilLocus_rat :
    ∃ P : ℚ[X] × ℚ[X], P ∉ wronskiPencilLocus ℚ 2 := by
  refine ⟨(1, 1), ?_⟩
  rw [mem_wronskiPencilLocus_iff, Polynomial.wronskian_self_eq_zero]
  exact fun h ↦ one_ne_zero h.1.leadingCoeff.symm

/-- Concrete positive witness in `wronskiSpeyerOpenFamily ℚ 2` constructed via
`(wronskiSpeyerOpenEquiv ℚ 2).symm` over `![P1.finite 2, P1.finite 3]`. -/
theorem exists_mem_wronskiSpeyerOpenFamily_rat : (wronskiSpeyerOpenFamily ℚ 2).Nonempty := by
  let a : Fin 2 → P1 ℚ := ![P1.finite 2, P1.finite 3]
  have ha : a ∈ openModuliM0 ℚ 2 := by
    refine ⟨?_, ?_⟩
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp [a] at hij ⊢
    · intro j; fin_cases j <;> simp [a]
  let f₁ : ℚ[X] :=
    Polynomial.C (1 / 3 : ℚ) * Polynomial.X ^ 3 +
      Polynomial.C (5 / 2 : ℚ) * Polynomial.X ^ 2 + Polynomial.C 6 * Polynomial.X
  have hcp :
      P1.curvePoly a = (Polynomial.X + Polynomial.C 2) * (Polynomial.X + Polynomial.C 3) := by
    rw [P1.curvePoly_def, Fin.prod_univ_two]; rfl
  have hwr : Polynomial.wronskian (1 : ℚ[X]) f₁ = P1.curvePoly a :=
    wronskian_rat_witness_cubic.trans hcp.symm
  have hP : ((1 : ℚ[X]), f₁) ∈ wronskiPencilLocus ℚ 2 := by
    rw [mem_wronskiPencilLocus_iff, hwr]
    have ha_eq : a = fun j : Fin 2 ↦ P1.finite (![(2 : ℚ), 3] j) := by ext j; fin_cases j <;> rfl
    rw [ha_eq]; exact ⟨P1.monic_curvePoly _, P1.natDegree_curvePoly_finite _⟩
  let w := (wronskiSpeyerOpenEquiv ℚ 2).symm ⟨(⟨a, ha⟩, ⟨(1, f₁), hP⟩), hwr.symm⟩
  exact ⟨w.1, w.2⟩

end Witnesses

end PaperLib.Algebra.Tropical
