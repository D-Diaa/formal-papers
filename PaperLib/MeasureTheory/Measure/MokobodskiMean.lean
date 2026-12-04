module

public import PaperLib.MeasureTheory.MeasurableSpace.UniversallyMeasurable
public import PaperLib.SetTheory.BanachBiorthogonalConsistency.MartinsAxiom
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Logic.Equiv.List
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.SetTheory.Ordinal.Basic

/-!
# Mokobodski Medial Means and Existence Under Martin's Axiom

This module defines `MeasureTheory.MokobodskiMean`—a positive, normalized, shift-invariant
linear functional on bounded real sequences $\ell^\infty(\mathbb{N})$ that is universally
measurable on $[-1, 1]^{\mathbb{N}}$ and commutes with integration against every Borel
probability measure—develops its algebraic, order, asymptotic, and universe-polymorphic Fubini
integration API, and proves Mokobodski's theorem
(`MeasureTheory.exists_mokobodskiMean_of_martinsAxiomFull`) that full Martin's Axiom
(`Cardinal.MartinsAxiomFull.{0}`) implies the existence of a Mokobodski mean in Lean with standard
axioms.

## Main declarations

- `MeasureTheory.MokobodskiMean`: structure bundling a sequence functional `(ℕ → ℝ) → ℝ` that is
  linear, positive, normalized (`m (fun _ ↦ 1) = 1`), and shift-invariant on bounded sequences,
  universally measurable on `ℕ → Set.Icc (-1 : ℝ) 1`, and Fubini-commuting against every Borel
  probability measure on `ℕ → Set.Icc (-1 : ℝ) 1`.
- `MeasureTheory.IsBoundedSeq`, `MeasureTheory.isBoundedSeq_def`,
  `MeasureTheory.isBoundedSeq_iff`, `MeasureTheory.isBoundedSeq_iff_exists`: boundedness predicate
  for real sequences `ℕ → ℝ`.
- `MeasureTheory.MokobodskiMean.ext`, `MeasureTheory.MokobodskiMean.ext_iff`,
  `MeasureTheory.MokobodskiMean.map_add`, `MeasureTheory.MokobodskiMean.map_smul`,
  `MeasureTheory.MokobodskiMean.map_neg`, `MeasureTheory.MokobodskiMean.map_sub`,
  `MeasureTheory.MokobodskiMean.map_nonneg`, `MeasureTheory.MokobodskiMean.map_mono`,
  `MeasureTheory.MokobodskiMean.map_const`, `MeasureTheory.MokobodskiMean.map_one`,
  `MeasureTheory.MokobodskiMean.map_zero`, `MeasureTheory.MokobodskiMean.map_shift`,
  `MeasureTheory.MokobodskiMean.map_iterate_shift`, `MeasureTheory.MokobodskiMean.abs_map_le`,
  `MeasureTheory.MokobodskiMean.map_tendsto`,
  `MeasureTheory.MokobodskiMean.universallyMeasurable`, `MeasureTheory.MokobodskiMean.fubini`,
  `MeasureTheory.MokobodskiMean.universallyMeasurable_eval`,
  `MeasureTheory.MokobodskiMean.integral_eval`: algebraic, order, shift, limit, universal
  measurability, and universe-polymorphic Fubini integration theorems.
- `MeasureTheory.exists_mokobodskiMean_of_martinsAxiomFull`,
  `MeasureTheory.exists_mokobodskiMean_of_continuumHypothesis`: existence of a Mokobodski mean
  under `Cardinal.MartinsAxiomFull.{0}` and under `Cardinal.ContinuumHypothesis`.
-/

@[expose] public section

open Filter MeasurableSpace Set
open scoped Cardinal ENNReal MeasureTheory NNReal Ordinal Topology

namespace MeasureTheory

/-! ### 1. Mokobodski Mean Structure and Bounded-Sequence API -/

section MokobodskiMeanAPI

/-- A real sequence `a : ℕ → ℝ` is bounded if `Set.range (fun n ↦ |a n|)` is bounded above. -/
def IsBoundedSeq (a : ℕ → ℝ) : Prop :=
  BddAbove (Set.range (fun n ↦ |a n|))

/-- Definitional equality unfolding `MeasureTheory.IsBoundedSeq`. -/
theorem isBoundedSeq_def (a : ℕ → ℝ) :
    IsBoundedSeq a = BddAbove (Set.range (fun n ↦ |a n|)) :=
  rfl

/-- Characterization of `MeasureTheory.IsBoundedSeq`. -/
@[simp, grind =]
theorem isBoundedSeq_iff {a : ℕ → ℝ} :
    IsBoundedSeq a ↔ BddAbove (Set.range (fun n ↦ |a n|)) :=
  Iff.rfl

/-- Explicit uniform bound characterization of `MeasureTheory.IsBoundedSeq`. -/
theorem isBoundedSeq_iff_exists {a : ℕ → ℝ} :
    IsBoundedSeq a ↔ ∃ C : ℝ, ∀ n : ℕ, |a n| ≤ C := by
  rw [isBoundedSeq_iff, bddAbove_def]
  exact ⟨fun ⟨C, hC⟩ ↦ ⟨C, fun n ↦ hC |a n| ⟨n, rfl⟩⟩,
    fun ⟨C, hC⟩ ↦ ⟨C, by rintro _ ⟨n, rfl⟩; exact hC n⟩⟩

private lemma isBoundedSeq_of_bound {a : ℕ → ℝ} (C : ℝ) (hC : ∀ n, |a n| ≤ C) :
    BddAbove (Set.range (fun n ↦ |a n|)) := isBoundedSeq_iff_exists.mpr ⟨C, hC⟩

private lemma isBoundedSeq_const (c : ℝ) : BddAbove (Set.range (fun _ : ℕ ↦ |c|)) :=
  ⟨|c|, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩

private lemma isBoundedSeq_neg {a : ℕ → ℝ} (ha : BddAbove (Set.range (fun n ↦ |a n|))) :
    BddAbove (Set.range (fun n ↦ |(-a) n|)) := by simpa [abs_neg] using ha

private lemma isBoundedSeq_sub {a b : ℕ → ℝ} (ha : BddAbove (Set.range (fun n ↦ |a n|)))
    (hb : BddAbove (Set.range (fun n ↦ |b n|))) : BddAbove (Set.range (fun n ↦ |(a - b) n|)) := by
  obtain ⟨Ca, hCa⟩ := isBoundedSeq_iff_exists.mp ha
  obtain ⟨Cb, hCb⟩ := isBoundedSeq_iff_exists.mp hb
  exact isBoundedSeq_of_bound (Ca + Cb) fun n ↦
    (abs_sub (a n) (b n)).trans (add_le_add (hCa n) (hCb n))

private lemma isBoundedSeq_shift {a : ℕ → ℝ} (ha : BddAbove (Set.range (fun n ↦ |a n|))) :
    BddAbove (Set.range (fun n ↦ |a (n + 1)|)) :=
  let ⟨C, hC⟩ := isBoundedSeq_iff_exists.mp ha; isBoundedSeq_of_bound C fun n ↦ hC (n + 1)

/-- A **Mokobodski mean** is a positive, normalized, shift-invariant linear functional on bounded
real sequences `ℕ → ℝ` whose restriction to the Hilbert cube `ℕ → Set.Icc (-1 : ℝ) 1` is
universally measurable and commutes with integration against every Borel probability measure. -/
structure MokobodskiMean : Type where
  /-- Underlying real-valued functional on sequences `ℕ → ℝ`. -/
  toFun : (ℕ → ℝ) → ℝ
  /-- Additivity on bounded sequences. -/
  map_add' : ∀ {a b : ℕ → ℝ}, BddAbove (Set.range (fun n ↦ |a n|)) →
    BddAbove (Set.range (fun n ↦ |b n|)) → toFun (a + b) = toFun a + toFun b
  /-- Scalar homogeneity on bounded sequences. -/
  map_smul' : ∀ (c : ℝ) {a : ℕ → ℝ}, BddAbove (Set.range (fun n ↦ |a n|)) →
    toFun (c • a) = c * toFun a
  /-- Nonnegativity on bounded nonnegative sequences. -/
  map_nonneg' : ∀ {a : ℕ → ℝ}, BddAbove (Set.range (fun n ↦ |a n|)) →
    0 ≤ a → 0 ≤ toFun a
  /-- Normalization on the constant `1` sequence. -/
  map_one' : toFun (fun _ ↦ 1) = 1
  /-- Shift invariance on bounded sequences. -/
  map_shift' : ∀ {a : ℕ → ℝ}, BddAbove (Set.range (fun n ↦ |a n|)) →
    toFun (fun n ↦ a (n + 1)) = toFun a
  /-- Universal measurability on `ℕ → Set.Icc (-1 : ℝ) 1`. -/
  universallyMeasurable' :
    Measurable[MeasurableSpace.universallyMeasurable (ℕ → Set.Icc (-1 : ℝ) 1)]
      (fun y : ℕ → Set.Icc (-1 : ℝ) 1 ↦ toFun (fun n ↦ (y n : ℝ)))
  /-- Fubini integral interchange against every Borel probability measure on
  `ℕ → Set.Icc (-1 : ℝ) 1`. -/
  fubini' : ∀ (ν : Measure (ℕ → Set.Icc (-1 : ℝ) 1)) [IsProbabilityMeasure ν],
    ∫ y, toFun (fun n ↦ (y n : ℝ)) ∂ν = toFun (fun n ↦ ∫ y, (y n : ℝ) ∂ν)

namespace MokobodskiMean

instance instFunLike : FunLike MokobodskiMean (ℕ → ℝ) ℝ where
  coe m := m.toFun
  coe_injective m₁ m₂ h := by cases m₁; cases m₂; congr

/-- Unfolding `m.toFun` to its `FunLike` coercion `m`. -/
theorem toFun_eq_coe (m : MokobodskiMean) : m.toFun = m := rfl

@[simp, grind =]
theorem coe_mk (toFun : (ℕ → ℝ) → ℝ) (hadd hsmul hnonneg hone hshift hum hfub) :
    ((⟨toFun, hadd, hsmul, hnonneg, hone, hshift, hum, hfub⟩ : MokobodskiMean) :
      (ℕ → ℝ) → ℝ) = toFun := rfl

/-- Evaluation of a constructed `MokobodskiMean` on a sequence `a : ℕ → ℝ`. -/
theorem mk_apply (toFun : (ℕ → ℝ) → ℝ) (hadd hsmul hnonneg hone hshift hum hfub) (a : ℕ → ℝ) :
    (⟨toFun, hadd, hsmul, hnonneg, hone, hshift, hum, hfub⟩ : MokobodskiMean) a = toFun a := rfl

/-- Extensionality for `MeasureTheory.MokobodskiMean`. -/
@[ext]
theorem ext {m₁ m₂ : MokobodskiMean} (h : ∀ a : ℕ → ℝ, m₁ a = m₂ a) : m₁ = m₂ :=
  DFunLike.ext m₁ m₂ h

/-- Additivity of a Mokobodski mean on bounded sequences. -/
theorem map_add (m : MokobodskiMean) {a b : ℕ → ℝ}
    (ha : BddAbove (Set.range (fun n ↦ |a n|)))
    (hb : BddAbove (Set.range (fun n ↦ |b n|))) : m (a + b) = m a + m b :=
  m.map_add' ha hb

/-- Scalar homogeneity of a Mokobodski mean on bounded sequences. -/
theorem map_smul (m : MokobodskiMean) (c : ℝ) {a : ℕ → ℝ}
    (ha : BddAbove (Set.range (fun n ↦ |a n|))) : m (c • a) = c * m a :=
  m.map_smul' c ha

/-- Negation preservation of a Mokobodski mean on bounded sequences. -/
theorem map_neg (m : MokobodskiMean) {a : ℕ → ℝ}
    (ha : BddAbove (Set.range (fun n ↦ |a n|))) : m (-a) = -m a := by
  rw [← neg_one_smul ℝ a, m.map_smul (-1) ha, neg_one_mul]

/-- Subtraction preservation of a Mokobodski mean on bounded sequences. -/
theorem map_sub (m : MokobodskiMean) {a b : ℕ → ℝ}
    (ha : BddAbove (Set.range (fun n ↦ |a n|)))
    (hb : BddAbove (Set.range (fun n ↦ |b n|))) : m (a - b) = m a - m b := by
  rw [sub_eq_add_neg, m.map_add ha (isBoundedSeq_neg hb), m.map_neg hb, sub_eq_add_neg]

/-- Nonnegativity of a Mokobodski mean on bounded nonnegative sequences. -/
theorem map_nonneg (m : MokobodskiMean) {a : ℕ → ℝ}
    (ha : BddAbove (Set.range (fun n ↦ |a n|))) (h0 : 0 ≤ a) : 0 ≤ m a := m.map_nonneg' ha h0

/-- Monotonicity of a Mokobodski mean on bounded sequences. -/
theorem map_mono (m : MokobodskiMean) {a b : ℕ → ℝ}
    (ha : BddAbove (Set.range (fun n ↦ |a n|)))
    (hb : BddAbove (Set.range (fun n ↦ |b n|))) (hab : a ≤ b) : m a ≤ m b := by
  have hsub : 0 ≤ m (b - a) := m.map_nonneg (isBoundedSeq_sub hb ha) (sub_nonneg.mpr hab)
  rw [m.map_sub hb ha] at hsub; linarith

/-- Evaluation of a Mokobodski mean on the constant `1` sequence. -/
theorem map_one (m : MokobodskiMean) : m (fun _ : ℕ ↦ (1 : ℝ)) = 1 := m.map_one'

/-- Evaluation of a Mokobodski mean on any constant sequence `fun _ ↦ c`. -/
@[simp]
theorem map_const (m : MokobodskiMean) (c : ℝ) : m (fun _ : ℕ ↦ c) = c := by
  have hsmul : (fun _ : ℕ ↦ c) = c • (fun _ : ℕ ↦ (1 : ℝ)) := by ext; simp
  rw [hsmul, m.map_smul c (isBoundedSeq_const 1), m.map_one, mul_one]

/-- Evaluation of a Mokobodski mean on the zero sequence. -/
theorem map_zero (m : MokobodskiMean) : m 0 = 0 := m.map_const 0

/-- Shift invariance of a Mokobodski mean on bounded sequences. -/
theorem map_shift (m : MokobodskiMean) {a : ℕ → ℝ}
    (ha : BddAbove (Set.range (fun n ↦ |a n|))) : m (fun n ↦ a (n + 1)) = m a := m.map_shift' ha

/-- Iterated shift invariance of a Mokobodski mean on bounded sequences. -/
theorem map_iterate_shift (m : MokobodskiMean) (k : ℕ) {a : ℕ → ℝ}
    (ha : BddAbove (Set.range (fun n ↦ |a n|))) : m (fun n ↦ a (n + k)) = m a := by
  obtain ⟨C, hC⟩ := isBoundedSeq_iff_exists.mp ha
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : (fun n ↦ a (n + (k + 1))) = fun n ↦ a (n + 1 + k) := by ext n; ring_nf
    rw [h1, m.map_shift (a := fun j ↦ a (j + k)) (isBoundedSeq_of_bound C fun n ↦ hC (n + k)), ih]

/-- Uniform bound on `|m a|` for any sequence `a` with `∀ n, |a n| ≤ C`. -/
theorem abs_map_le (m : MokobodskiMean) {a : ℕ → ℝ} {C : ℝ} (hC : ∀ n : ℕ, |a n| ≤ C) :
    |m a| ≤ C := by
  have ha := isBoundedSeq_of_bound C hC
  exact abs_le.mpr
    ⟨by simpa [m.map_const (-C)] using
        m.map_mono (isBoundedSeq_const (-C)) ha fun n ↦ (abs_le.mp (hC n)).1,
     by simpa [m.map_const C] using
        m.map_mono ha (isBoundedSeq_const C) fun n ↦ (abs_le.mp (hC n)).2⟩

/-- Every Mokobodski mean extends the classical limit on convergent sequences. -/
theorem map_tendsto (m : MokobodskiMean) {a : ℕ → ℝ} {L : ℝ}
    (ha : Tendsto a atTop (𝓝 L)) : m a = L := by
  have ha_bdd : BddAbove (Set.range (fun n ↦ |a n|)) := by
    obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp ha 1 zero_lt_one
    let M : ℝ := max (|L| + 1)
      ((Finset.range (k + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ k)⟩ fun n ↦ |a n|)
    refine isBoundedSeq_of_bound M fun n ↦ ?_
    rcases le_or_gt k n with hkn | hnk
    · have hdist : |a n - L| < 1 := by simpa [Real.dist_eq] using hk n hkn
      calc |a n| = |(a n - L) + L| := by ring_nf
        _ ≤ |a n - L| + |L| := abs_add_le _ _
        _ ≤ 1 + |L| := add_le_add hdist.le le_rfl
        _ ≤ M := by rw [add_comm]; exact le_max_left _ _
    · exact (Finset.le_sup' (fun j ↦ |a j|)
        (Finset.mem_range.mpr (Nat.lt_succ_of_lt hnk))).trans (le_max_right _ _)
  rw [← sub_eq_zero, ← abs_eq_zero]
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (abs_nonneg _)
  rw [zero_add]
  obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp ha ε hε
  obtain ⟨C, hC⟩ := isBoundedSeq_iff_exists.mp ha_bdd
  have heq : m a - L = m (fun n ↦ a (n + k) - L) := by
    rw [show (fun n ↦ a (n + k) - L) = (fun n ↦ a (n + k)) - fun _ ↦ L from rfl,
      m.map_sub (isBoundedSeq_of_bound C fun n ↦ hC (n + k)) (isBoundedSeq_const L),
      m.map_iterate_shift k ha_bdd, m.map_const L]
  rw [heq]
  exact m.abs_map_le fun n ↦ by simpa [Real.dist_eq] using (hk (n + k) (Nat.le_add_left k n)).le

/-- Universal measurability of `y ↦ m (fun n ↦ (y n : ℝ))` on `ℕ → Set.Icc (-1 : ℝ) 1`. -/
theorem universallyMeasurable (m : MokobodskiMean) :
    Measurable[MeasurableSpace.universallyMeasurable (ℕ → Set.Icc (-1 : ℝ) 1)]
      (fun y : ℕ → Set.Icc (-1 : ℝ) 1 ↦ m (fun n ↦ (y n : ℝ))) := m.universallyMeasurable'

/-- Fubini integral interchange on `ℕ → Set.Icc (-1 : ℝ) 1` for every Borel probability
measure. -/
theorem fubini (m : MokobodskiMean) (ν : Measure (ℕ → Set.Icc (-1 : ℝ) 1))
    [IsProbabilityMeasure ν] :
    ∫ y, m (fun n ↦ (y n : ℝ)) ∂ν = m (fun n ↦ ∫ y, (y n : ℝ) ∂ν) := m.fubini' ν

private noncomputable def normalizeToCube {X : Type*} (f : ℕ → X → ℝ) {C : ℝ}
    (hC : ∀ n x, |f n x| ≤ C) (x : X) : ℕ → Set.Icc (-1 : ℝ) 1 :=
  fun n ↦ ⟨f n x / max C 1, abs_le.mp (by
    have hM_pos : 0 < max C 1 := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
    rw [abs_div, abs_of_pos hM_pos, div_le_one hM_pos]; exact (hC n x).trans (le_max_left C 1))⟩

private lemma measurable_normalizeToCube {X : Type*} [MeasurableSpace X]
    (f : ℕ → X → ℝ) (hf : ∀ n, Measurable (f n)) {C : ℝ} (hC : ∀ n x, |f n x| ≤ C) :
    Measurable (normalizeToCube f hC) :=
  measurable_pi_iff.mpr fun n ↦ Measurable.subtype_mk ((hf n).div_const (max C 1))

/-- **Universe-polymorphic universal measurability**: for any measurable space `X : Type u` and
any uniformly bounded sequence of measurable functions `f : ℕ → X → ℝ`, the Mokobodski mean
`x ↦ m (fun n ↦ f n x)` is universally measurable on `X`. -/
theorem universallyMeasurable_eval.{u} (m : MokobodskiMean) {X : Type u} [MeasurableSpace X]
    (f : ℕ → X → ℝ) (hf : ∀ n, Measurable (f n)) {C : ℝ} (hC : ∀ n x, |f n x| ≤ C) :
    Measurable[MeasurableSpace.universallyMeasurable X] (fun x ↦ m (fun n ↦ f n x)) := by
  let M : ℝ := max C 1
  have hM_ne : M ≠ 0 := (lt_of_lt_of_le zero_lt_one (le_max_right C 1)).ne'
  have hcomp : (fun x ↦ m (fun n ↦ f n x)) =
      fun x ↦ M * m (fun n ↦ (normalizeToCube f hC x n : ℝ)) := by
    ext x
    rw [show (fun n ↦ f n x) = M • fun n ↦ (normalizeToCube f hC x n : ℝ) from by
        ext n; simp [normalizeToCube, M, mul_div_cancel₀ _ hM_ne],
      m.map_smul M (isBoundedSeq_of_bound 1 fun n ↦ abs_le.mpr (normalizeToCube f hC x n).2)]
  rw [hcomp]
  exact (m.universallyMeasurable.comp
    (measurable_normalizeToCube f hf hC).universallyMeasurable).const_mul M

/-- **Universe-polymorphic Fubini integral interchange**: for any probability space
`(X : Type u, μ)` and any uniformly bounded sequence of measurable functions `f : ℕ → X → ℝ`,
integration against `μ` commutes with `m`. -/
theorem integral_eval.{u} (m : MokobodskiMean) {X : Type u} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (f : ℕ → X → ℝ) (hf : ∀ n, Measurable (f n))
    {C : ℝ} (hC : ∀ n x, |f n x| ≤ C) :
    ∫ x, m (fun n ↦ f n x) ∂μ = m (fun n ↦ ∫ x, f n x ∂μ) := by
  let M : ℝ := max C 1
  have hM_ne : M ≠ 0 := (lt_of_lt_of_le zero_lt_one (le_max_right C 1)).ne'
  let Φ : X → (ℕ → Set.Icc (-1 : ℝ) 1) := normalizeToCube f hC
  have hΦ : Measurable Φ := measurable_normalizeToCube f hf hC
  let ν : Measure (ℕ → Set.Icc (-1 : ℝ) 1) := Measure.map Φ μ
  have hfx_eq : ∀ x, m (fun n ↦ f n x) = M * m (fun n ↦ (Φ x n : ℝ)) := fun x ↦ by
    rw [show (fun n ↦ f n x) = M • fun n ↦ (Φ x n : ℝ) from by
        ext n; simp [Φ, normalizeToCube, M, mul_div_cancel₀ _ hM_ne],
      m.map_smul M (isBoundedSeq_of_bound 1 fun n ↦ abs_le.mpr (Φ x n).2)]
  have hint_eq : ∀ n, ∫ x, f n x ∂μ = M * ∫ x, (Φ x n : ℝ) ∂μ := fun n ↦ by
    rw [show (fun x ↦ f n x) = fun x ↦ M * (Φ x n : ℝ) from by
        ext x; simp [Φ, normalizeToCube, M, mul_div_cancel₀ _ hM_ne],
      integral_const_mul]
  have h_null : NullMeasurable (fun y : ℕ → Set.Icc (-1 : ℝ) 1 ↦ m (fun n ↦ (y n : ℝ))) ν :=
    fun s hs ↦ (MeasurableSpace.measurableSet_universallyMeasurable_iff.mp
      (m.universallyMeasurable hs)).nullMeasurableSet ν
  have h_aesm_m : AEStronglyMeasurable
      (fun y : ℕ → Set.Icc (-1 : ℝ) 1 ↦ m (fun n ↦ (y n : ℝ))) ν :=
    h_null.aemeasurable.aestronglyMeasurable
  have h_coord_meas : ∀ n, Measurable (fun y : ℕ → Set.Icc (-1 : ℝ) 1 ↦ (y n : ℝ)) :=
    fun n ↦ (continuous_subtype_val.comp (continuous_apply n)).measurable
  have hint_bdd : BddAbove (Set.range (fun n ↦ |∫ x, (Φ x n : ℝ) ∂μ|)) :=
    isBoundedSeq_of_bound 1 fun n ↦ by
      calc |∫ x, (Φ x n : ℝ) ∂μ| ≤ ∫ x, |(Φ x n : ℝ)| ∂μ := by
            rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
        _ ≤ ∫ _ : X, (1 : ℝ) ∂μ := integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
            (integrable_const 1) (ae_of_all _ fun x ↦ abs_le.mpr (Φ x n).2)
        _ = 1 := by simp
  calc ∫ x, m (fun n ↦ f n x) ∂μ
      = M * ∫ x, m (fun n ↦ (Φ x n : ℝ)) ∂μ := by simp_rw [hfx_eq, integral_const_mul]
    _ = M * ∫ y, m (fun n ↦ (y n : ℝ)) ∂ν := by rw [integral_map hΦ.aemeasurable h_aesm_m]
    _ = M * m (fun n ↦ ∫ y, (y n : ℝ) ∂ν) := by rw [m.fubini ν]
    _ = M * m (fun n ↦ ∫ x, (Φ x n : ℝ) ∂μ) := by
        dsimp only [ν]; simp_rw [integral_map hΦ.aemeasurable (h_coord_meas _).aestronglyMeasurable]
    _ = m (fun n ↦ ∫ x, f n x ∂μ) := by
        rw [← m.map_smul M hint_bdd]; congr 1; ext n; rw [Pi.smul_apply, smul_eq_mul, hint_eq n]

end MokobodskiMean

end MokobodskiMeanAPI

/-! ### 2. Rational Simplex, Sequence Evaluation, and Ultrafilter Limits -/

section SimplexAndUltralimit

private def RationalSimplex : Set (ℕ →₀ ℚ) :=
  {μ : ℕ →₀ ℚ | (∀ n : ℕ, 0 ≤ μ n) ∧ ∑ n ∈ μ.support, μ n = 1}

private lemma convex_rationalSimplex : Convex ℚ RationalSimplex := by
  rintro μ₁ hμ₁ μ₂ hμ₂ a b ha hb hab
  refine ⟨fun n ↦ add_nonneg (mul_nonneg ha (hμ₁.1 n)) (mul_nonneg hb (hμ₂.1 n)), ?_⟩
  have h1 : ∑ n ∈ μ₁.support ∪ μ₂.support, μ₁ n = 1 :=
    (Finset.sum_subset Finset.subset_union_left
      fun n _ hn ↦ Finsupp.notMem_support_iff.mp hn).symm.trans hμ₁.2
  have h2 : ∑ n ∈ μ₁.support ∪ μ₂.support, μ₂ n = 1 :=
    (Finset.sum_subset Finset.subset_union_right
      fun n _ hn ↦ Finsupp.notMem_support_iff.mp hn).symm.trans hμ₂.2
  rw [Finset.sum_subset (Finsupp.support_add.trans
      (Finset.union_subset_union Finsupp.support_smul Finsupp.support_smul))
    fun n _ hn ↦ Finsupp.notMem_support_iff.mp hn]
  simp_rw [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h1, h2, mul_one, mul_one, hab]

private def tailSimplex (k : ℕ) : Set (ℕ →₀ ℚ) :=
  {μ ∈ RationalSimplex | ∀ n < k, μ n = 0}

private lemma convex_tailSimplex (k : ℕ) : Convex ℚ (tailSimplex k) := fun _ h₁ _ h₂ _ _ ha hb hab ↦
  ⟨convex_rationalSimplex h₁.1 h₂.1 ha hb hab, fun n hn ↦ by simp [h₁.2 n hn, h₂.2 n hn]⟩

private lemma single_mem_tailSimplex (k : ℕ) : Finsupp.single k (1 : ℚ) ∈ tailSimplex k := by
  refine ⟨⟨fun n ↦ ?_, ?_⟩, fun n hn ↦ Finsupp.single_eq_of_ne (Nat.ne_of_lt hn)⟩
  · rw [Finsupp.single_apply]; split_ifs <;> norm_num
  · rw [Finsupp.support_single (hb := one_ne_zero), Finset.sum_singleton, Finsupp.single_eq_same]

private def evalSeq (μ : ℕ →₀ ℚ) (a : ℕ → ℝ) : ℝ := ∑ n ∈ μ.support, (μ n : ℝ) * a n

private lemma evalSeq_add (μ₁ μ₂ : ℕ →₀ ℚ) (a : ℕ → ℝ) :
    evalSeq (μ₁ + μ₂) a = evalSeq μ₁ a + evalSeq μ₂ a := by
  let s : Finset ℕ := μ₁.support ∪ μ₂.support
  have h1 : evalSeq μ₁ a = ∑ n ∈ s, (μ₁ n : ℝ) * a n :=
    Finset.sum_subset Finset.subset_union_left fun n _ hn ↦ by
      simp [Finsupp.notMem_support_iff.mp hn]
  have h2 : evalSeq μ₂ a = ∑ n ∈ s, (μ₂ n : ℝ) * a n :=
    Finset.sum_subset Finset.subset_union_right fun n _ hn ↦ by
      simp [Finsupp.notMem_support_iff.mp hn]
  rw [evalSeq, Finset.sum_subset Finsupp.support_add
    (fun n _ hn ↦ by simp [Finsupp.notMem_support_iff.mp hn]), h1, h2, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun n _ ↦ by simp [add_mul]

private lemma evalSeq_smul (q : ℚ) (μ : ℕ →₀ ℚ) (a : ℕ → ℝ) :
    evalSeq (q • μ) a = (q : ℝ) * evalSeq μ a := by
  rw [evalSeq, evalSeq, Finset.sum_subset Finsupp.support_smul
    (fun n _ hn ↦ by simp [Finsupp.notMem_support_iff.mp hn]), Finset.mul_sum]
  exact Finset.sum_congr rfl fun n _ ↦ by simp [mul_assoc]

private lemma evalSeq_finset_sum {ι : Type*} (s : Finset ι) (w : ι → ℚ)
    (μ : ι → ℕ →₀ ℚ) (a : ℕ → ℝ) :
    evalSeq (∑ i ∈ s, w i • μ i) a = ∑ i ∈ s, (w i : ℝ) * evalSeq (μ i) a := by
  classical
  induction s using Finset.induction with
  | empty => simp [evalSeq]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, evalSeq_add, evalSeq_smul, ih]

private lemma abs_evalSeq_le {μ : ℕ →₀ ℚ} (hμ : μ ∈ RationalSimplex)
    {a : ℕ → ℝ} {C : ℝ} (hC : ∀ n : ℕ, |a n| ≤ C) : |evalSeq μ a| ≤ C := by
  calc |evalSeq μ a| ≤ ∑ n ∈ μ.support, |(μ n : ℝ) * a n| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ n ∈ μ.support, (μ n : ℝ) * |a n| := Finset.sum_congr rfl fun n _ ↦ by
        rw [abs_mul, abs_of_nonneg (Rat.cast_nonneg.mpr (hμ.1 n))]
    _ ≤ ∑ n ∈ μ.support, (μ n : ℝ) * C :=
        Finset.sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_left (hC n) (Rat.cast_nonneg.mpr (hμ.1 n))
    _ = (∑ n ∈ μ.support, (μ n : ℝ)) * C := (Finset.sum_mul _ _ _).symm
    _ = C := by rw [show (∑ n ∈ μ.support, (μ n : ℝ)) = 1 from by exact_mod_cast hμ.2, one_mul]

private lemma abs_evalSeq_sub_le_of_mem_convexHull (seq : ℕ → (ℕ →₀ ℚ)) (M : ℕ)
    (a : ℕ → ℝ) {L ε : ℝ} (hbound : ∀ k ≥ M, |evalSeq (seq k) a - L| ≤ ε)
    {x : ℕ →₀ ℚ} (hx : x ∈ convexHull ℚ {z : ℕ →₀ ℚ | ∃ k ≥ M, z = seq k}) :
    |evalSeq x a - L| ≤ ε := by
  obtain ⟨ι, _, w, z, hw₀, hw₁, hz, rfl⟩ := mem_convexHull_iff_exists_fintype.mp hx
  have hwR : ∑ i : ι, (w i : ℝ) = 1 := by exact_mod_cast hw₁
  have hdiff : evalSeq (∑ i : ι, w i • z i) a - L =
      ∑ i : ι, (w i : ℝ) * (evalSeq (z i) a - L) := by
    rw [evalSeq_finset_sum]
    calc (∑ i : ι, (w i : ℝ) * evalSeq (z i) a) - L
        = (∑ i : ι, (w i : ℝ) * evalSeq (z i) a) - (∑ i : ι, (w i : ℝ)) * L := by rw [hwR, one_mul]
      _ = ∑ i : ι, (w i : ℝ) * (evalSeq (z i) a - L) := by
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hdiff]
  calc |∑ i : ι, (w i : ℝ) * (evalSeq (z i) a - L)|
      ≤ ∑ i : ι, |(w i : ℝ) * (evalSeq (z i) a - L)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : ι, (w i : ℝ) * |evalSeq (z i) a - L| := Finset.sum_congr rfl fun i _ ↦ by
        rw [abs_mul, abs_of_nonneg (Rat.cast_nonneg.mpr (hw₀ i))]
    _ ≤ ∑ i : ι, (w i : ℝ) * ε := Finset.sum_le_sum fun i _ ↦ by
        obtain ⟨k, hk, hzk⟩ := hz i
        rw [hzk]
        exact mul_le_mul_of_nonneg_left (hbound k hk) (Rat.cast_nonneg.mpr (hw₀ i))
    _ = ε := by rw [← Finset.sum_mul, hwR, one_mul]

private abbrev SimplexPt : Type := {μ : ℕ →₀ ℚ // μ ∈ RationalSimplex}

private noncomputable def ulim (𝒰 : Ultrafilter SimplexPt) (f : SimplexPt → ℝ) : ℝ := by
  classical
  exact if h : ∃ x : ℝ, Tendsto f ↑𝒰 (𝓝 x) then Classical.choose h else 0

private lemma tendsto_ulim_of_bounded (𝒰 : Ultrafilter SimplexPt) {f : SimplexPt → ℝ}
    {C : ℝ} (hC : ∀ μ : SimplexPt, |f μ| ≤ C) : Tendsto f ↑𝒰 (𝓝 (ulim 𝒰 f)) := by
  classical
  obtain ⟨x, -, hx⟩ := isCompact_Icc.ultrafilter_le_nhds' (𝒰.map f)
    (Ultrafilter.mem_map.mpr (Filter.univ_mem' fun μ ↦ abs_le.mp (hC μ)))
  simp only [ulim]; split_ifs with h
  · exact Classical.choose_spec h
  · exact False.elim (h ⟨x, hx⟩)

private lemma ulim_eq_of_tendsto (𝒰 : Ultrafilter SimplexPt) {f : SimplexPt → ℝ} {x : ℝ}
    (hx : Tendsto f ↑𝒰 (𝓝 x)) : ulim 𝒰 f = x := by
  classical
  simp only [ulim]; split_ifs with h
  · exact tendsto_nhds_unique (Classical.choose_spec h) hx
  · exact False.elim (h ⟨x, hx⟩)

private lemma ulim_add (𝒰 : Ultrafilter SimplexPt) {f g : SimplexPt → ℝ}
    {Cf Cg : ℝ} (hf : ∀ μ, |f μ| ≤ Cf) (hg : ∀ μ, |g μ| ≤ Cg) :
    ulim 𝒰 (f + g) = ulim 𝒰 f + ulim 𝒰 g :=
  ulim_eq_of_tendsto 𝒰 ((tendsto_ulim_of_bounded 𝒰 hf).add (tendsto_ulim_of_bounded 𝒰 hg))

private lemma ulim_smul (𝒰 : Ultrafilter SimplexPt) (c : ℝ) {f : SimplexPt → ℝ}
    {Cf : ℝ} (hf : ∀ μ, |f μ| ≤ Cf) : ulim 𝒰 (c • f) = c * ulim 𝒰 f :=
  ulim_eq_of_tendsto 𝒰 ((tendsto_ulim_of_bounded 𝒰 hf).const_mul c)

private lemma ulim_nonneg (𝒰 : Ultrafilter SimplexPt) {f : SimplexPt → ℝ}
    {Cf : ℝ} (hf : ∀ μ, |f μ| ≤ Cf) (h0 : ∀ μ, 0 ≤ f μ) : 0 ≤ ulim 𝒰 f :=
  le_of_tendsto_of_tendsto' tendsto_const_nhds (tendsto_ulim_of_bounded 𝒰 hf) h0

private lemma ulim_const (𝒰 : Ultrafilter SimplexPt) (c : ℝ) : ulim 𝒰 (fun _ ↦ c) = c :=
  ulim_eq_of_tendsto 𝒰 tendsto_const_nhds

end SimplexAndUltralimit

/-! ### 3. Continuum Cardinality Bound on Borel Probability Measures on $[-1, 1]^{\mathbb{N}}$ -/

section CubeCardinality

private abbrev Cube : Type := ℕ → Set.Icc (-1 : ℝ) 1

private def finCyl (S : Finset (ℕ × ℚ)) : Set Cube :=
  ⋂ p ∈ S, {y : Cube | (y p.1 : ℝ) ≤ (p.2 : ℝ)}

private lemma measurableSpace_cube_eq_generateFrom :
    (inferInstance : MeasurableSpace Cube) = MeasurableSpace.generateFrom (Set.range finCyl) := by
  refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
  · change MeasurableSpace.pi ≤ MeasurableSpace.generateFrom (Set.range finCyl)
    rw [MeasurableSpace.pi]
    refine iSup_le fun n ↦ ?_
    change MeasurableSpace.comap (fun y : Cube ↦ y n)
      (MeasurableSpace.comap Subtype.val inferInstance) ≤ _
    rw [MeasurableSpace.comap_comp, BorelSpace.measurable_eq (α := ℝ),
      Real.borel_eq_generateFrom_Iic_rat, MeasurableSpace.comap_generateFrom]
    refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨_, ⟨_, ⟨q, rfl⟩, hq⟩, rfl⟩
    rw [Set.mem_singleton_iff.mp hq]
    exact MeasurableSpace.GenerateMeasurable.basic _ ⟨{(n, q)}, by ext y; simp [finCyl]⟩
  · rintro _ ⟨S, rfl⟩
    exact MeasurableSet.biInter S.countable_toSet fun p _ ↦
      measurableSet_le (continuous_subtype_val.comp (continuous_apply p.1)).measurable
        measurable_const

private lemma isPiSystem_range_finCyl : IsPiSystem (Set.range finCyl) := by
  rintro _ ⟨S₁, rfl⟩ _ ⟨S₂, rfl⟩ _
  refine ⟨S₁ ∪ S₂, by ext y; simp only [finCyl, Set.mem_inter_iff, Set.mem_iInter,
    Finset.mem_union]; exact ⟨fun h ↦ ⟨fun p hp ↦ h p (Or.inl hp), fun p hp ↦ h p (Or.inr hp)⟩,
      fun h p hp ↦ hp.elim (h.1 p) (h.2 p)⟩⟩

private lemma card_probMeasure_cube_le_continuum :
    Cardinal.mk {ν : Measure Cube // IsProbabilityMeasure ν} ≤ Cardinal.continuum.{0} := by
  let Φ : {ν : Measure Cube // IsProbabilityMeasure ν} → (Finset (ℕ × ℚ) → ℝ) :=
    fun ν S ↦ (ν.1 (finCyl S)).toReal
  have hΦ_inj : Function.Injective Φ := fun ν₁ ν₂ h ↦ by
    have hν₁ : IsProbabilityMeasure ν₁.1 := ν₁.2
    have hν₂ : IsProbabilityMeasure ν₂.1 := ν₂.2
    ext1
    refine Measure.ext_of_generateFrom_of_iUnion (Set.range finCyl) (fun _ : ℕ ↦ Set.univ)
      measurableSpace_cube_eq_generateFrom isPiSystem_range_finCyl (Set.iUnion_const Set.univ)
      (fun _ ↦ ⟨∅, by simp [finCyl]⟩) (fun _ ↦ measure_ne_top _ _) ?_
    rintro _ ⟨S, rfl⟩
    exact (ENNReal.toReal_eq_toReal_iff'
      (measure_ne_top _ _) (measure_ne_top _ _)).mp (congrFun h S)
  calc Cardinal.mk {ν : Measure Cube // IsProbabilityMeasure ν}
      ≤ Cardinal.mk (Finset (ℕ × ℚ) → ℝ) := Cardinal.mk_le_of_injective hΦ_inj
    _ = Cardinal.continuum.{0} ^ Cardinal.mk (Finset (ℕ × ℚ)) := by
        rw [Cardinal.mk_arrow, Cardinal.mk_real, Cardinal.lift_id, Cardinal.lift_id]
    _ ≤ Cardinal.continuum.{0} ^ Cardinal.aleph0 :=
        Cardinal.power_le_power_left Cardinal.continuum_pos.ne' Cardinal.mk_le_aleph0
    _ = Cardinal.continuum.{0} := Cardinal.continuum_power_aleph0

end CubeCardinality

/-! ### 4. $L^2(\nu)$ Minimal-Norm and Rational-Convex Approximation -/

section HilbertApproximation

private def evalCube (μ : ℕ →₀ ℚ) (y : Cube) : ℝ := evalSeq μ (fun n ↦ (y n : ℝ))

private lemma continuous_evalCube (μ : ℕ →₀ ℚ) : Continuous (evalCube μ) :=
  continuous_finsetSum _ fun n _ ↦
    continuous_const.mul (continuous_subtype_val.comp (continuous_apply n))

private lemma memLp_evalCube (μ : ℕ →₀ ℚ) (ν : Measure Cube) [IsFiniteMeasure ν] :
    MemLp (evalCube μ) 2 ν := by
  refine MemLp.of_bound (continuous_evalCube μ).aestronglyMeasurable
    (∑ n ∈ μ.support, |(μ n : ℝ)|) (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_eq_abs]
  calc |evalCube μ y| ≤ ∑ n ∈ μ.support, |(μ n : ℝ) * (y n : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ n ∈ μ.support, |(μ n : ℝ)| * |(y n : ℝ)| := Finset.sum_congr rfl fun n _ ↦ abs_mul _ _
    _ ≤ ∑ n ∈ μ.support, |(μ n : ℝ)| * 1 := Finset.sum_le_sum fun n _ ↦
        mul_le_mul_of_nonneg_left (abs_le.mpr (y n).2) (abs_nonneg _)
    _ = ∑ n ∈ μ.support, |(μ n : ℝ)| := by simp

private noncomputable def lpEval (ν : Measure Cube) [IsFiniteMeasure ν]
    (μ : ℕ →₀ ℚ) : Lp ℝ 2 ν := (memLp_evalCube μ ν).toLp (evalCube μ)

private lemma lpEval_add (ν : Measure Cube) [IsFiniteMeasure ν] (μ₁ μ₂ : ℕ →₀ ℚ) :
    lpEval ν (μ₁ + μ₂) = lpEval ν μ₁ + lpEval ν μ₂ := by
  rw [lpEval, lpEval, lpEval, ← MemLp.toLp_add]
  exact (MemLp.toLp_eq_toLp_iff (memLp_evalCube (μ₁ + μ₂) ν)
    ((memLp_evalCube μ₁ ν).add (memLp_evalCube μ₂ ν))).mpr (ae_of_all _ fun y ↦ evalSeq_add μ₁ μ₂ _)

private lemma lpEval_smul (ν : Measure Cube) [IsFiniteMeasure ν] (q : ℚ) (μ : ℕ →₀ ℚ) :
    lpEval ν (q • μ) = (q : ℝ) • lpEval ν μ := by
  rw [lpEval, lpEval, ← MemLp.toLp_const_smul]
  exact (MemLp.toLp_eq_toLp_iff (memLp_evalCube (q • μ) ν)
    ((memLp_evalCube μ ν).const_smul (q : ℝ))).mpr (ae_of_all _ fun y ↦ evalSeq_smul q μ _)

private lemma lpEval_finset_sum (ν : Measure Cube) [IsFiniteMeasure ν]
    {ι : Type*} (s : Finset ι) (w : ι → ℚ) (μ : ι → ℕ →₀ ℚ) :
    lpEval ν (∑ i ∈ s, w i • μ i) = ∑ i ∈ s, (w i : ℝ) • lpEval ν (μ i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, lpEval]
    exact (MemLp.toLp_eq_toLp_iff (memLp_evalCube 0 ν) MemLp.zero).mpr
      (ae_of_all _ fun y ↦ by simp [evalCube, evalSeq])
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, lpEval_add, lpEval_smul, ih]

private lemma norm_lpEval_le_one (ν : Measure Cube) [IsProbabilityMeasure ν]
    {μ : ℕ →₀ ℚ} (hμ : μ ∈ RationalSimplex) : ‖lpEval ν μ‖ ≤ 1 := by
  dsimp only [lpEval]
  rw [Lp.norm_def, eLpNorm_congr_ae (MemLp.coeFn_toLp (memLp_evalCube μ ν))]
  have hbound : ∀ᵐ y ∂ν, ‖evalCube μ y‖ ≤ (1 : ℝ) := ae_of_all _ fun y ↦ by
    rw [Real.norm_eq_abs]; exact abs_evalSeq_le hμ fun n ↦ abs_le.mpr (y n).2
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one
    (by simpa [measure_univ] using
      eLpNorm_le_of_ae_bound (continuous_evalCube μ).aestronglyMeasurable hbound)

private lemma norm_sub_sq_le_of_convex {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {S : Set H} (hS : Convex ℝ S)
    {u v : H} (hu : u ∈ S) (hv : v ∈ S) (hmin : ‖u‖ = sInf ((fun w : H ↦ ‖w‖) '' S))
    {d ε : ℝ} (hud : ‖u‖ ≤ d) (hvd : ‖v‖ ≤ d) (hd1 : d ≤ 1) (hdu : d - ε < ‖u‖) :
    ‖u - v‖ ^ 2 ≤ 8 * ε := by
  have hle_mid : ‖u‖ ≤ ‖(1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v‖ :=
    hmin ▸ csInf_le ⟨0, by rintro _ ⟨w, _, rfl⟩; exact norm_nonneg _⟩
      ⟨_, hS hu hv (by norm_num) (by norm_num) (by norm_num), rfl⟩
  have hmid_eq : ‖(1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v‖ = (1 / 2 : ℝ) * ‖u + v‖ := by
    rw [← smul_add, norm_smul, Real.norm_of_nonneg (by norm_num)]
  have h2u : 2 * ‖u‖ ≤ ‖u + v‖ := by linarith
  have hpara : ‖u + v‖ ^ 2 + ‖u - v‖ ^ 2 = 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) :=
    parallelogram_law_with_norm ℝ u v
  have h1 : 4 * ‖u‖ ^ 2 ≤ ‖u + v‖ ^ 2 := by nlinarith [norm_nonneg u]
  have h2 : ‖u‖ ^ 2 ≤ d ^ 2 := sq_le_sq' (by linarith [norm_nonneg u]) hud
  have h3 : ‖v‖ ^ 2 ≤ d ^ 2 := sq_le_sq' (by linarith [norm_nonneg v]) hvd
  have h5 : d ^ 2 - ‖u‖ ^ 2 = (d - ‖u‖) * (d + ‖u‖) := by ring
  have h6 : (d - ‖u‖) * (d + ‖u‖) ≤ ε * 2 :=
    mul_le_mul (by linarith) (by linarith) (by linarith [norm_nonneg u]) (by linarith)
  linarith

private structure ConvexFilterFamily : Type where
  sets : Set (Set (ℕ →₀ ℚ))
  subset_simplex : ∀ F ∈ sets, F ⊆ RationalSimplex
  convex : ∀ F ∈ sets, Convex ℚ F
  fip : ∀ E : Finset sets, (RationalSimplex ∩ ⋂ F ∈ E, (F : Set (ℕ →₀ ℚ))).Nonempty

private def interSet (ℱ : ConvexFilterFamily) (E : Finset ℱ.sets) : Set (ℕ →₀ ℚ) :=
  RationalSimplex ∩ ⋂ F ∈ E, (F : Set (ℕ →₀ ℚ))

private lemma convex_interSet (ℱ : ConvexFilterFamily) (E : Finset ℱ.sets) :
    Convex ℚ (interSet ℱ E) :=
  convex_rationalSimplex.inter (convex_iInter₂ fun F _ ↦ ℱ.convex F.1 F.2)

private lemma exists_rat_approx_of_mem_closure_convexHull
    (ν : Measure Cube) [IsProbabilityMeasure ν]
    {S : Set (ℕ →₀ ℚ)} (hS_sub : S ⊆ RationalSimplex) (hS_conv : Convex ℚ S)
    {g : Lp ℝ 2 ν} (hg : g ∈ closure (convexHull ℝ ((lpEval ν) '' S)))
    {ε : ℝ} (hε : 0 < ε) : ∃ μ ∈ S, ‖lpEval ν μ - g‖ < ε := by
  classical
  obtain ⟨w, hw_mem, hwg⟩ := Metric.mem_closure_iff.mp hg (ε / 2) (half_pos hε)
  rw [dist_comm, dist_eq_norm] at hwg
  obtain ⟨ι, _, c, z, hc₀, hc₁, hz, rfl⟩ := mem_convexHull_iff_exists_fintype.mp hw_mem
  choose μ hμ_mem hμ_eq using fun i : ι ↦ (Set.mem_image _ _ _).mp (hz i)
  have hne : Nonempty ι := not_isEmpty_iff.mp fun h ↦ by
    rw [Finset.univ_eq_empty_iff (α := ι).mpr h, Finset.sum_empty] at hc₁; norm_num at hc₁
  obtain ⟨i₀⟩ := hne
  let s : Finset ι := Finset.univ.erase i₀
  let δ : ℝ := ε / (4 * (Fintype.card ι : ℝ))
  have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨i₀⟩)
  have hδ_pos : 0 < δ := div_pos hε (by positivity)
  have hq_ex : ∀ i : ι, ∃ q : ℚ, (0 : ℝ) ≤ q ∧ (q : ℝ) ≤ c i ∧ |c i - (q : ℝ)| ≤ δ := fun i ↦ by
    rcases eq_or_lt_of_le (hc₀ i) with hci0 | hci_pos
    · refine ⟨0, Rat.cast_nonneg.mpr le_rfl, ?_, ?_⟩ <;> simp [← hci0, hδ_pos.le]
    · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (max_lt hci_pos (sub_lt_self _ hδ_pos))
      refine ⟨q, (le_max_left 0 _).trans hq1.le, hq2.le, ?_⟩
      rw [abs_of_pos (sub_pos.mpr hq2)]; linarith [le_max_right (0 : ℝ) (c i - δ)]
  choose q₀ hq₀_nonneg hq₀_le hq₀_dist using hq_ex
  let q : ι → ℚ := fun i ↦ if i = i₀ then 1 - ∑ j ∈ s, q₀ j else q₀ i
  have hsum_c : c i₀ + ∑ j ∈ s, c j = 1 :=
    (Finset.add_sum_erase Finset.univ c (Finset.mem_univ i₀)).trans hc₁
  have hq_nonneg : ∀ i : ι, 0 ≤ q i := fun i ↦ by
    dsimp only [q]; split_ifs
    · rw [sub_nonneg, ← Rat.cast_le (K := ℝ), Rat.cast_sum, Rat.cast_one]
      calc ∑ j ∈ s, (q₀ j : ℝ) ≤ ∑ j ∈ s, c j := Finset.sum_le_sum fun j _ ↦ hq₀_le j
        _ = 1 - c i₀ := by linarith
        _ ≤ 1 := sub_le_self 1 (hc₀ i₀)
    · exact Rat.cast_nonneg.mp (hq₀_nonneg i)
  have hq_sum : ∑ i : ι, q i = 1 := by
    rw [← Finset.add_sum_erase Finset.univ q (Finset.mem_univ i₀)]
    have hqi₀ : q i₀ = 1 - ∑ j ∈ s, q₀ j := by simp [q]
    have hs_eq : ∑ j ∈ Finset.univ.erase i₀, q j = ∑ j ∈ s, q₀ j :=
      Finset.sum_congr rfl fun j hj ↦ by simp [q, Finset.ne_of_mem_erase hj]
    rw [hqi₀, hs_eq, sub_add_cancel]
  have hq_dist_sum : ∑ i : ι, |c i - (q i : ℝ)| < ε / 2 := by
    rw [← Finset.add_sum_erase Finset.univ (fun i ↦ |c i - (q i : ℝ)|) (Finset.mem_univ i₀)]
    have hdiff_i₀ : c i₀ - (q i₀ : ℝ) = -∑ j ∈ s, (c j - (q₀ j : ℝ)) := by
      simp only [q, ↓reduceIte, Rat.cast_sub, Rat.cast_one, Rat.cast_sum, Finset.sum_sub_distrib]
      linarith
    have habs_i₀ : |c i₀ - (q i₀ : ℝ)| ≤ (s.card : ℝ) * δ := by
      rw [hdiff_i₀, abs_neg]
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun j _ ↦ hq₀_dist j).trans (by simp))
    have habs_s : ∑ j ∈ s, |c j - (q j : ℝ)| ≤ (s.card : ℝ) * δ :=
      (Finset.sum_congr rfl fun j hj ↦ by simp [q, Finset.ne_of_mem_erase hj]).trans_le
        ((Finset.sum_le_sum fun j _ ↦ hq₀_dist j).trans (by simp))
    have hcard_lt : (2 * (s.card : ℝ)) < 2 * (Fintype.card ι : ℝ) := by
      have hsc : (s.card : ℝ) + 1 = (Fintype.card ι : ℝ) := by
        exact_mod_cast Finset.card_erase_add_one (Finset.mem_univ i₀)
      linarith
    have hcard_ne : (Fintype.card ι : ℝ) ≠ 0 := hcard_pos.ne'
    calc |c i₀ - (q i₀ : ℝ)| + ∑ j ∈ s, |c j - (q j : ℝ)|
        ≤ (s.card : ℝ) * δ + (s.card : ℝ) * δ := add_le_add habs_i₀ habs_s
      _ = (2 * (s.card : ℝ)) * δ := by ring
      _ < (2 * (Fintype.card ι : ℝ)) * δ := mul_lt_mul_of_pos_right hcard_lt hδ_pos
      _ = ε / 2 := by dsimp only [δ]; field_simp; norm_num
  let μStar : ℕ →₀ ℚ := ∑ i : ι, q i • μ i
  have hnorm_diff : ‖lpEval ν μStar - ∑ i : ι, c i • z i‖ < ε / 2 := by
    rw [show lpEval ν μStar - ∑ i : ι, c i • z i = ∑ i : ι, ((q i : ℝ) - c i) • z i from by
      rw [lpEval_finset_sum]; simp_rw [← hμ_eq, ← Finset.sum_sub_distrib, ← sub_smul]]
    calc ‖∑ i : ι, ((q i : ℝ) - c i) • z i‖ ≤ ∑ i : ι, ‖((q i : ℝ) - c i) • z i‖ :=
          norm_sum_le _ _
      _ = ∑ i : ι, |(q i : ℝ) - c i| * ‖z i‖ :=
          Finset.sum_congr rfl fun i _ ↦ by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ i : ι, |c i - (q i : ℝ)| * 1 := Finset.sum_le_sum fun i _ ↦ by
          rw [abs_sub_comm]
          exact mul_le_mul_of_nonneg_left
            (hμ_eq i ▸ norm_lpEval_le_one ν (hS_sub (hμ_mem i))) (abs_nonneg _)
      _ = ∑ i : ι, |c i - (q i : ℝ)| := by simp
      _ < ε / 2 := hq_dist_sum
  refine ⟨μStar, hS_conv.sum_mem (fun i _ ↦ hq_nonneg i) hq_sum (fun i _ ↦ hμ_mem i), ?_⟩
  exact (norm_sub_le_norm_sub_add_norm_sub _ (∑ i : ι, c i • z i) g).trans_lt
    ((add_lt_add hnorm_diff hwg).trans_eq (add_halves ε))

private lemma exists_lp_approx_of_convexFilterFamily
    (ℱ : ConvexFilterFamily) (ν : Measure Cube) [IsProbabilityMeasure ν] :
    ∃ g : Lp ℝ 2 ν, ∀ (E : Finset ℱ.sets) {ε : ℝ}, 0 < ε →
      ∃ μ ∈ interSet ℱ E, ‖lpEval ν μ - g‖ < ε := by
  let C : Finset ℱ.sets → Set (Lp ℝ 2 ν) :=
    fun E ↦ closure (convexHull ℝ ((lpEval ν) '' interSet ℱ E))
  have hC_ne : ∀ E : Finset ℱ.sets, (C E).Nonempty := fun E ↦
    let ⟨μ, hμ⟩ := ℱ.fip E; ⟨lpEval ν μ, subset_closure (subset_convexHull ℝ _ ⟨μ, hμ, rfl⟩)⟩
  have hC_conv : ∀ E : Finset ℱ.sets, Convex ℝ (C E) := fun E ↦ (convex_convexHull ℝ _).closure
  have hC_comp : ∀ E : Finset ℱ.sets, IsComplete (C E) := fun E ↦ isClosed_closure.isComplete
  have hC_mono : ∀ {E₁ E₂ : Finset ℱ.sets}, E₁ ⊆ E₂ → C E₂ ⊆ C E₁ := fun h12 ↦
    closure_mono (convexHull_mono (Set.image_mono fun μ hμ ↦
      ⟨hμ.1, Set.mem_iInter₂.mpr fun F hF ↦ Set.mem_iInter₂.mp hμ.2 F (h12 hF)⟩))
  have hC_ball : ∀ (E : Finset ℱ.sets) (w : Lp ℝ 2 ν), w ∈ C E → ‖w‖ ≤ 1 := fun E w hw ↦
    mem_closedBall_zero_iff.mp (closure_minimal
      (convexHull_min (by rintro _ ⟨μ, hμ, rfl⟩; rw [mem_closedBall_zero_iff]
                          exact norm_lpEval_le_one ν hμ.1)
        (convex_closedBall (0 : Lp ℝ 2 ν) 1)) Metric.isClosed_closedBall hw)
  let infNorm : Finset ℱ.sets → ℝ := fun E ↦ sInf ((fun w : Lp ℝ 2 ν ↦ ‖w‖) '' C E)
  have hBdd_below : ∀ E : Finset ℱ.sets, BddBelow ((fun w : Lp ℝ 2 ν ↦ ‖w‖) '' C E) :=
    fun _ ↦ ⟨0, by rintro _ ⟨w, _, rfl⟩; exact norm_nonneg _⟩
  have hinf_le_one : ∀ E : Finset ℱ.sets, infNorm E ≤ 1 := fun E ↦
    let ⟨w, hw⟩ := hC_ne E; (csInf_le (hBdd_below E) ⟨w, hw, rfl⟩).trans (hC_ball E w hw)
  have hinf_mono : ∀ {E₁ E₂ : Finset ℱ.sets}, E₁ ⊆ E₂ → infNorm E₁ ≤ infNorm E₂ :=
    fun {E₁ E₂} h12 ↦ csInf_le_csInf (hBdd_below E₁) (Set.image_nonempty.mpr (hC_ne E₂))
      (Set.image_mono (hC_mono h12))
  let d : ℝ := ⨆ E : Finset ℱ.sets, infNorm E
  have hBdd : BddAbove (Set.range infNorm) := ⟨1, by rintro _ ⟨E, rfl⟩; exact hinf_le_one E⟩
  have hd_le_one : d ≤ 1 := ciSup_le hinf_le_one
  choose A hA using fun k : ℕ ↦ exists_lt_of_lt_ciSup (sub_lt_self d Nat.one_div_pos_of_nat)
  let B : ℕ → Finset ℱ.sets := Nat.rec (A 0) fun k Bk ↦ Bk ∪ A (k + 1)
  have hB_mono : ∀ {k m : ℕ}, k ≤ m → B k ⊆ B m := fun hkm ↦ by
    induction hkm with
    | refl => exact Finset.Subset.rfl
    | step _ ih => exact ih.trans Finset.subset_union_left
  have hAB : ∀ k : ℕ, A k ⊆ B k := fun k ↦ by
    cases k with
    | zero => exact Finset.Subset.rfl
    | succ k => exact Finset.subset_union_right
  have hmin_ex : ∀ E : Finset ℱ.sets, ∃ v ∈ C E, ‖v‖ = infNorm E := fun E ↦ by
    simpa [infNorm, sInf_image'] using
      exists_norm_eq_iInf_of_complete_convex (hC_ne E) (hC_comp E) (hC_conv E) 0
  choose minElt hminElt_mem hminElt_norm using hmin_ex
  let h : ℕ → Lp ℝ 2 ν := fun k ↦ minElt (B k)
  have hstep_sq : ∀ (k : ℕ) {v : Lp ℝ 2 ν}, v ∈ C (B k) → ‖v‖ ≤ d →
      ‖h k - v‖ ^ 2 ≤ 8 * (1 / ((k : ℝ) + 1)) := fun k {_} hv hvd ↦
    norm_sub_sq_le_of_convex (hC_conv (B k)) (hminElt_mem (B k)) hv (hminElt_norm (B k))
      ((hminElt_norm (B k)).symm ▸ le_ciSup hBdd (B k)) hvd hd_le_one
      (by rw [hminElt_norm (B k)]; exact (hA k).trans_le (hinf_mono (hAB k)))
  have hh_cauchy : CauchySeq h := by
    rw [Metric.cauchySeq_iff]
    intro δ hδ
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt (by positivity : 0 < δ ^ 2 / 8)
    refine ⟨K, fun k hk m hm ↦ ?_⟩
    wlog hkm : k ≤ m generalizing k m
    · rw [dist_comm]; exact this m hm k hk (le_of_not_ge hkm)
    have hsq := hstep_sq k (hC_mono (hB_mono hkm) (hminElt_mem (B m)))
      ((hminElt_norm (B m)).symm ▸ le_ciSup hBdd (B m))
    have hk_le : 1 / ((k : ℝ) + 1) ≤ 1 / ((K : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
    have hsq_lt : ‖h k - h m‖ ^ 2 < δ ^ 2 := by linarith
    have hlt_norm : ‖h k - h m‖ < δ := by nlinarith [norm_nonneg (h k - h m)]
    rwa [dist_eq_norm]
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hh_cauchy
  refine ⟨g, fun E ε hε ↦ ?_⟩
  have hg_mem : g ∈ C E := by
    let u : ℕ → Lp ℝ 2 ν := fun k ↦ minElt (B k ∪ E)
    have hu_tendsto : Tendsto u atTop (𝓝 g) := by
      rw [Metric.tendsto_atTop]
      intro δ hδ
      obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp hg (δ / 2) (half_pos hδ)
      obtain ⟨K₂, hK₂⟩ := exists_nat_one_div_lt (by positivity : 0 < (δ / 2) ^ 2 / 8)
      refine ⟨max K₁ K₂, fun k hk ↦ ?_⟩
      have hsq := hstep_sq k (hC_mono Finset.subset_union_left (hminElt_mem (B k ∪ E)))
        ((hminElt_norm (B k ∪ E)).symm ▸ le_ciSup hBdd (B k ∪ E))
      have hk_le : 1 / ((k : ℝ) + 1) ≤ 1 / ((K₂ : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.add_le_add_right ((le_max_right K₁ K₂).trans hk) 1)
      have hsq_lt : ‖h k - u k‖ ^ 2 < (δ / 2) ^ 2 := by linarith
      have hdist_hu : ‖u k - h k‖ < δ / 2 := by
        rw [norm_sub_rev]; nlinarith [norm_nonneg (h k - u k)]
      have hdist_hg : ‖h k - g‖ < δ / 2 :=
        (dist_eq_norm (h k) g).symm ▸ hK₁ k ((le_max_left K₁ K₂).trans hk)
      rw [dist_eq_norm]
      exact (norm_sub_le_norm_sub_add_norm_sub (u k) (h k) g).trans_lt
        ((add_lt_add hdist_hu hdist_hg).trans_eq (add_halves δ))
    exact isClosed_closure.mem_of_tendsto hu_tendsto
      (Eventually.of_forall fun k ↦ hC_mono Finset.subset_union_right (hminElt_mem (B k ∪ E)))
  exact exists_rat_approx_of_mem_closure_convexHull ν
    (fun μ (hμ : μ ∈ interSet ℱ E) ↦ hμ.1) (convex_interSet ℱ E) hg_mem hε

end HilbertApproximation

/-! ### 5. $\sigma$-Centered Forcing Extraction and $L^2(\nu)$-to-a.e. Convergence -/

section ForcingExtraction

private structure ForcingCond (sets : Set (Set (ℕ →₀ ℚ))) (ν : Measure Cube)
    [IsFiniteMeasure ν] (g : Lp ℝ 2 ν) : Type where
  stem : List (ℕ →₀ ℚ)
  side : Finset sets
  stem_mem : ∀ k : Fin stem.length, stem[k] ∈ RationalSimplex
  stem_bound : ∀ k : Fin stem.length, ‖lpEval ν stem[k] - g‖ < (2 : ℝ)⁻¹ ^ (k.1 + 1)

@[instance_reducible]
private def forcingPreorder (sets : Set (Set (ℕ →₀ ℚ))) (ν : Measure Cube)
    [IsFiniteMeasure ν] (g : Lp ℝ 2 ν) : Preorder (ForcingCond sets ν g) where
  le q p :=
    p.stem <+: q.stem ∧ p.side ⊆ q.side ∧
    ∀ k : ℕ, p.stem.length ≤ k → (hk : k < q.stem.length) →
      ∀ F ∈ p.side, q.stem[k] ∈ (F : Set (ℕ →₀ ℚ))
  le_refl _ := ⟨List.prefix_refl _, Finset.Subset.rfl, fun _ hk₁ hk₂ _ _ ↦ by omega⟩
  le_trans r q p hrq hqp := by
    refine ⟨hqp.1.trans hrq.1, hqp.2.1.trans hrq.2.1, fun k hp_le hr_lt F hF ↦ ?_⟩
    rcases lt_or_ge k q.stem.length with hkq | hq_le
    · rw [← hrq.1.getElem hkq]; exact hqp.2.2 k hp_le hkq F hF
    · exact hrq.2.2 k hq_le hr_lt F (hqp.2.1 hF)

private lemma forcing_hasKnasterCondition (sets : Set (Set (ℕ →₀ ℚ))) (ν : Measure Cube)
    [IsFiniteMeasure ν] (g : Lp ℝ 2 ν) :
    @Order.HasKnasterCondition (ForcingCond sets ν g) (forcingPreorder sets ν g).toLE := by
  let _inst : Preorder (ForcingCond sets ν g) := forcingPreorder sets ν g
  refine ⟨fun U hU ↦ ?_⟩
  obtain ⟨s, hs_unc⟩ := Set.exists_uncountable_fiber_of_countable hU (fun p ↦ p.stem)
  refine ⟨{p ∈ U | p.stem = s}, Set.sep_subset _ _, hs_unc, fun p hp q hq _ ↦ ?_⟩
  let r : ForcingCond sets ν g := ⟨p.stem, p.side ∪ q.side, p.stem_mem, p.stem_bound⟩
  have hrp : r ≤ p := ⟨List.prefix_refl _, Finset.subset_union_left, fun k hk₁ hk₂ _ _ ↦ by
    dsimp [r] at hk₂; omega⟩
  have hlen : q.stem.length = p.stem.length := by rw [hq.2, hp.2]
  have hrq : r ≤ q := ⟨by rw [hq.2, ← hp.2],
    Finset.subset_union_right, fun k hk₁ hk₂ _ _ ↦ by dsimp [r] at hk₂; omega⟩
  rw [@Order.compatible_iff _ (forcingPreorder sets ν g).toLE]
  exact ⟨r, hrp, hrq⟩

private lemma exists_extend_one (ℱ : ConvexFilterFamily) (ν : Measure Cube)
    [IsProbabilityMeasure ν] (g : Lp ℝ 2 ν)
    (hg : ∀ (E : Finset ℱ.sets) {ε : ℝ}, 0 < ε → ∃ μ ∈ interSet ℱ E, ‖lpEval ν μ - g‖ < ε)
    (p : ForcingCond ℱ.sets ν g) :
    let _inst : Preorder (ForcingCond ℱ.sets ν g) := forcingPreorder ℱ.sets ν g
    ∃ q : ForcingCond ℱ.sets ν g, q ≤ p ∧ p.stem.length + 1 ≤ q.stem.length := by
  let _inst : Preorder (ForcingCond ℱ.sets ν g) := forcingPreorder ℱ.sets ν g
  obtain ⟨μ, hμ_mem, hμ_bound⟩ :=
    hg p.side (pow_pos (by norm_num : (0 : ℝ) < 2⁻¹) (p.stem.length + 1))
  let s' : List (ℕ →₀ ℚ) := p.stem ++ [μ]
  have hs'_len : s'.length = p.stem.length + 1 := by simp [s']
  refine ⟨⟨s', p.side, fun k ↦ ?_, fun k ↦ ?_⟩,
    ⟨List.prefix_append _ _, Finset.Subset.rfl, fun k hk₁ hk₂ F hF ↦ ?_⟩, hs'_len.ge⟩
  · by_cases hk : k.1 < p.stem.length
    · simpa [s', List.getElem_append_left hk] using p.stem_mem ⟨k.1, hk⟩
    · have hkeq : k.1 = p.stem.length := by omega
      simpa [s', hkeq] using hμ_mem.1
  · by_cases hk : k.1 < p.stem.length
    · simpa [s', List.getElem_append_left hk] using p.stem_bound ⟨k.1, hk⟩
    · have hkeq : k.1 = p.stem.length := by omega
      simpa [s', hkeq] using hμ_bound
  · have hk_lt' : k < p.stem.length + 1 := hs'_len ▸ hk₂
    have hkeq : k = p.stem.length := by omega
    simpa [s', hkeq] using Set.mem_iInter₂.mp hμ_mem.2 F hF

private lemma exists_forcing_seq_of_martinsAxiomFull
    (hma : Cardinal.MartinsAxiomFull.{0})
    (ℱ : ConvexFilterFamily) (hcard : Cardinal.mk ℱ.sets < Cardinal.continuum.{0})
    (ν : Measure Cube) [IsProbabilityMeasure ν] :
    ∃ (gRep : Cube → ℝ) (μ : ℕ → (ℕ →₀ ℚ)),
      Measurable gRep ∧ (∀ k : ℕ, μ k ∈ RationalSimplex) ∧
      (∀ F ∈ ℱ.sets, ∀ᶠ k in atTop, μ k ∈ F) ∧
      (∀ᵐ y ∂ν, Tendsto (fun k ↦ evalCube (μ k) y) atTop (𝓝 (gRep y))) ∧
      Tendsto (fun k ↦ evalSeq (μ k) (fun n ↦ ∫ y, (y n : ℝ) ∂ν))
        atTop (𝓝 (∫ y, gRep y ∂ν)) := by
  obtain ⟨g, hg⟩ := exists_lp_approx_of_convexFilterFamily ℱ ν
  let _instPre : Preorder (ForcingCond ℱ.sets ν g) := forcingPreorder ℱ.sets ν g
  let _instNe : Nonempty (ForcingCond ℱ.sets ν g) :=
    ⟨⟨[], ∅, fun k ↦ Fin.elim0 k, fun k ↦ Fin.elim0 k⟩⟩
  have hccc : Order.HasCountableChainCondition (ForcingCond ℱ.sets ν g) :=
    (forcing_hasKnasterCondition ℱ.sets ν g).hasCountableChainCondition
  let D_len : ℕ → Set (ForcingCond ℱ.sets ν g) := fun n ↦ {p | n ≤ p.stem.length}
  let D_side : ℱ.sets → Set (ForcingCond ℱ.sets ν g) := fun F ↦ {p | F ∈ p.side}
  let 𝒟 : Set (Set (ForcingCond ℱ.sets ν g)) := Set.range D_len ∪ Set.range D_side
  have hdense : ∀ D ∈ 𝒟, Order.IsDenseSet D := by
    rintro D (⟨n, rfl⟩ | ⟨F, rfl⟩)
    · rw [Order.isDenseSet_iff]
      intro p
      have hm : ∀ m : ℕ, ∃ q : ForcingCond ℱ.sets ν g,
          q ≤ p ∧ p.stem.length + m ≤ q.stem.length := by
        intro m; induction m with
        | zero => exact ⟨p, le_rfl, by simp⟩
        | succ m ih =>
          obtain ⟨q₁, hq₁p, _⟩ := ih; obtain ⟨q₂, hq₂q₁, _⟩ := exists_extend_one ℱ ν g hg q₁
          exact ⟨q₂, hq₂q₁.trans hq₁p, by omega⟩
      obtain ⟨q, hqp, _⟩ := hm n
      exact ⟨q, by change n ≤ q.stem.length; omega, hqp⟩
    · rw [Order.isDenseSet_iff]
      intro p
      refine ⟨⟨p.stem, insert F p.side, p.stem_mem, p.stem_bound⟩,
        Finset.mem_insert_self F p.side,
        ⟨List.prefix_refl _, Finset.subset_insert F p.side, fun k hk₁ hk₂ _ _ ↦ ?_⟩⟩
      change k < p.stem.length at hk₂; omega
  let κ : Cardinal.{0} := max Cardinal.aleph0 (Cardinal.mk ℱ.sets)
  have hκ_lt : κ < Cardinal.continuum.{0} := max_lt Cardinal.aleph0_lt_continuum hcard
  have hmk : Cardinal.mk 𝒟 ≤ κ := calc
    Cardinal.mk 𝒟 ≤ Cardinal.mk (Set.range D_len) + Cardinal.mk (Set.range D_side) :=
        Cardinal.mk_union_le _ _
    _ ≤ Cardinal.mk ℕ + Cardinal.mk ℱ.sets := add_le_add Cardinal.mk_range_le Cardinal.mk_range_le
    _ = Cardinal.aleph0 + Cardinal.mk ℱ.sets := by simp
    _ ≤ κ + κ := add_le_add (le_max_left _ _) (le_max_right _ _)
    _ = κ := Cardinal.add_eq_self (le_max_left _ _)
  rw [Cardinal.martinsAxiomFull_iff] at hma
  obtain ⟨G, hG⟩ :=
    Cardinal.martinsAxiom_iff.mp (hma κ hκ_lt) (ForcingCond ℱ.sets ν g) hccc 𝒟 hdense hmk
  have hp_ex : ∀ k : ℕ, ∃ p : ForcingCond ℱ.sets ν g, p ∈ G ∧ k < p.stem.length := fun k ↦
    let ⟨p, hlen, hpG⟩ := Order.PFilter.isGeneric_iff.mp hG (D_len (k + 1)) (Or.inl ⟨k + 1, rfl⟩)
    ⟨p, hpG, hlen⟩
  let p_at : ℕ → ForcingCond ℱ.sets ν g := fun k ↦ (hp_ex k).choose
  let μ : ℕ → (ℕ →₀ ℚ) := fun k ↦ (p_at k).stem[k]'(hp_ex k).choose_spec.2
  have hμ_mem : ∀ k : ℕ, μ k ∈ RationalSimplex :=
    fun k ↦ (p_at k).stem_mem ⟨k, (hp_ex k).choose_spec.2⟩
  have hμ_bound : ∀ k : ℕ, ‖lpEval ν (μ k) - g‖ < (2 : ℝ)⁻¹ ^ (k + 1) :=
    fun k ↦ (p_at k).stem_bound ⟨k, (hp_ex k).choose_spec.2⟩
  have hμ_ev : ∀ F ∈ ℱ.sets, ∀ᶠ k in atTop, μ k ∈ F := by
    intro F hF
    obtain ⟨q, hq_side, hqG⟩ :=
      Order.PFilter.isGeneric_iff.mp hG (D_side ⟨F, hF⟩) (Or.inr ⟨⟨F, hF⟩, rfl⟩)
    refine eventually_atTop.mpr ⟨q.stem.length, fun k hk ↦ ?_⟩
    obtain ⟨r, -, hrq, hrp⟩ := G.directed q hqG (p_at k) (hp_ex k).choose_spec.1
    have hr_lt : k < r.stem.length := Nat.lt_of_lt_of_le (hp_ex k).choose_spec.2 hrp.1.length_le
    have hmem_r : r.stem[k] ∈ F := hrq.2.2 k hk hr_lt ⟨F, hF⟩ hq_side
    have heq_r : (p_at k).stem[k]'(hp_ex k).choose_spec.2 = r.stem[k]'hr_lt :=
      hrp.1.getElem (hp_ex k).choose_spec.2
    dsimp only [μ]; rw [heq_r]; exact hmem_r
  let gRep : Cube → ℝ := (Lp.aestronglyMeasurable g).mk (g : Cube → ℝ)
  have hgRep_meas : Measurable gRep := (Lp.aestronglyMeasurable g).stronglyMeasurable_mk.measurable
  have hgRep_ae : (g : Cube → ℝ) =ᵐ[ν] gRep := (Lp.aestronglyMeasurable g).ae_eq_mk
  have hdiff_meas : ∀ k : ℕ, Measurable (fun y ↦ |evalCube (μ k) y - gRep y|) := fun k ↦
    continuous_abs.measurable.comp ((continuous_evalCube (μ k)).measurable.sub hgRep_meas)
  have heLp_le : ∀ k : ℕ, ∫⁻ y, ENNReal.ofReal |evalCube (μ k) y - gRep y| ∂ν ≤
      ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (k + 1)) := by
    intro k
    have hae_diff :
        (fun y ↦ evalCube (μ k) y - gRep y) =ᵐ[ν] (⇑(lpEval ν (μ k) - g) : Cube → ℝ) :=
      ((MemLp.coeFn_toLp (memLp_evalCube (μ k) ν)).sub hgRep_ae).symm.trans (Lp.coeFn_sub _ _).symm
    have h1 : ∫⁻ y, ENNReal.ofReal |evalCube (μ k) y - gRep y| ∂ν =
        eLpNorm (⇑(lpEval ν (μ k) - g) : Cube → ℝ) 1 ν := by
      rw [eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _)]
      refine lintegral_congr_ae (hae_diff.mono fun y hy ↦ ?_)
      dsimp only
      rw [← hy, Real.eNorm_eq_ofReal_abs]
    rw [h1]
    calc eLpNorm (⇑(lpEval ν (μ k) - g) : Cube → ℝ) 1 ν
        ≤ eLpNorm (⇑(lpEval ν (μ k) - g) : Cube → ℝ) 2 ν :=
          eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)
      _ = ENNReal.ofReal ‖lpEval ν (μ k) - g‖ := by
          rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
      _ ≤ ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (k + 1)) := ENNReal.ofReal_le_ofReal (hμ_bound k).le
  have htsum_lt : ∫⁻ y, (∑' k : ℕ, ENNReal.ofReal |evalCube (μ k) y - gRep y|) ∂ν < ⊤ := by
    rw [lintegral_tsum fun k ↦ (hdiff_meas k).ennreal_ofReal.aemeasurable]
    have hsum_geom : Summable (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ (k + 1)) :=
      (summable_geometric_two.comp_injective Nat.succ_injective).congr fun k ↦ by
        simp [one_div]
    calc ∑' k : ℕ, ∫⁻ y, ENNReal.ofReal |evalCube (μ k) y - gRep y| ∂ν
        ≤ ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (k + 1)) := tsum_le_tsum heLp_le
      _ = ENNReal.ofReal (∑' k : ℕ, (2 : ℝ)⁻¹ ^ (k + 1)) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hsum_geom).symm
      _ < ⊤ := ENNReal.ofReal_lt_top
  have hae_fin : ∀ᵐ y ∂ν, (∑' k : ℕ, ENNReal.ofReal |evalCube (μ k) y - gRep y|) < ⊤ :=
    ae_lt_top (Measurable.tsum fun k ↦ (hdiff_meas k).ennreal_ofReal) htsum_lt.ne
  have hae_conv : ∀ᵐ y ∂ν, Tendsto (fun k ↦ evalCube (μ k) y) atTop (𝓝 (gRep y)) := by
    filter_upwards [hae_fin] with y hy
    have h0 : Tendsto (fun k ↦ ENNReal.ofReal |evalCube (μ k) y - gRep y|) atTop (𝓝 0) :=
      ENNReal.tendsto_atTop_zero_of_tsum_ne_top hy.ne
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK⟩ := (ENNReal.tendsto_atTop_zero.mp h0) (ENNReal.ofReal (ε / 2))
      (ENNReal.ofReal_pos.mpr (half_pos hε))
    refine ⟨K, fun k hk ↦ ?_⟩
    have hle := (ENNReal.ofReal_le_ofReal_iff (half_pos hε).le).mp (hK k hk)
    rw [Real.dist_eq]
    linarith
  have hgRep_int : Integrable gRep ν :=
    (memLp_one_iff_integrable.mp ((Lp.memLp g).mono_exponent (by norm_num))).congr hgRep_ae
  have hint_conv : Tendsto (fun k ↦ evalSeq (μ k) (fun n ↦ ∫ y, (y n : ℝ) ∂ν))
      atTop (𝓝 (∫ y, gRep y ∂ν)) := by
    have heval_eq : ∀ k : ℕ,
        evalSeq (μ k) (fun n ↦ ∫ y, (y n : ℝ) ∂ν) = ∫ y, evalCube (μ k) y ∂ν := fun k ↦ by
      simp only [evalCube, evalSeq]
      have hint_coord : ∀ n : ℕ, Integrable (fun y : Cube ↦ (y n : ℝ)) ν := fun n ↦
        Integrable.of_bound (continuous_subtype_val.comp (continuous_apply n)).aestronglyMeasurable
          1 (ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs] using abs_le.mpr (y n).2)
      rw [integral_finsetSum _ fun n _ ↦ (hint_coord n).const_mul _]
      exact Finset.sum_congr rfl fun n _ ↦ (integral_const_mul _ _).symm
    simp_rw [heval_eq]
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)) ε hε
    refine ⟨K, fun k hk ↦ ?_⟩
    have hμk_int : Integrable (evalCube (μ k)) ν :=
      memLp_one_iff_integrable.mp ((memLp_evalCube (μ k) ν).mono_exponent (by norm_num))
    rw [Real.dist_eq, ← integral_sub hμk_int hgRep_int]
    calc |∫ y, (evalCube (μ k) y - gRep y) ∂ν|
        ≤ ∫ y, |evalCube (μ k) y - gRep y| ∂ν := by
          rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
      _ = (∫⁻ y, ENNReal.ofReal |evalCube (μ k) y - gRep y| ∂ν).toReal :=
          integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ abs_nonneg _)
            (hdiff_meas k).aestronglyMeasurable
      _ ≤ (ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (k + 1))).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne (heLp_le k)
      _ = (2 : ℝ)⁻¹ ^ (k + 1) := ENNReal.toReal_ofReal (by positivity)
      _ ≤ (2 : ℝ)⁻¹ ^ K :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ_of_le hk)
      _ < ε := by simpa [Real.dist_eq] using hK K le_rfl
  exact ⟨gRep, μ, hgRep_meas, hμ_mem, hμ_ev, hae_conv, hint_conv⟩

end ForcingExtraction

/-! ### 6. Transfinite Construction of Medial and Mokobodski Means -/

section TransfiniteConstruction

private noncomputable def stepFamily (hma : Cardinal.MartinsAxiomFull.{0})
    (ℱ : ConvexFilterFamily) (hcard : Cardinal.mk ℱ.sets < Cardinal.continuum.{0})
    (ν : {ν : Measure Cube // IsProbabilityMeasure ν}) : ConvexFilterFamily :=
  let _instProb : IsProbabilityMeasure ν.1 := ν.2
  let hseq := exists_forcing_seq_of_martinsAxiomFull hma ℱ hcard ν.1
  let μ : ℕ → (ℕ →₀ ℚ) := hseq.choose_spec.choose
  let tailHull : ℕ → Set (ℕ →₀ ℚ) := fun M ↦ convexHull ℚ {x : ℕ →₀ ℚ | ∃ k ≥ M, x = μ k}
  { sets := ℱ.sets ∪ Set.range tailHull
    subset_simplex := by
      rintro F (hF | ⟨M, rfl⟩)
      · exact ℱ.subset_simplex F hF
      · exact convexHull_min (by rintro _ ⟨k, _, rfl⟩; exact hseq.choose_spec.choose_spec.2.1 k)
          convex_rationalSimplex
    convex := by rintro F (hF | ⟨M, rfl⟩); exacts [ℱ.convex F hF, convex_convexHull ℚ _]
    fip := by
      classical
      intro E
      have hN : ∀ F : E, ∃ N : ℕ, ∀ k ≥ N, μ k ∈ (F.1.1 : Set (ℕ →₀ ℚ)) := fun F ↦
        F.1.2.elim (fun hF ↦ eventually_atTop.mp (hseq.choose_spec.choose_spec.2.2.1 F.1.1 hF))
          (fun ⟨M, hMeq⟩ ↦ ⟨M, fun k hk ↦ hMeq ▸ subset_convexHull ℚ _ ⟨k, hk, rfl⟩⟩)
      choose N hN using hN
      let K : ℕ := Finset.univ.sup N
      refine ⟨μ K, hseq.choose_spec.choose_spec.2.1 K, Set.mem_iInter₂.mpr fun F hF ↦ ?_⟩
      exact hN (⟨F, hF⟩ : E) K (Finset.le_sup (Finset.mem_univ (⟨F, hF⟩ : E))) }

private noncomputable def stepFamilyTotal (hma : Cardinal.MartinsAxiomFull.{0})
    (ℱ : ConvexFilterFamily) (ν : {ν : Measure Cube // IsProbabilityMeasure ν}) :
    ConvexFilterFamily :=
  if h : Cardinal.mk ℱ.sets < Cardinal.continuum.{0} then stepFamily hma ℱ h ν else ℱ

private lemma subset_stepFamilyTotal (hma : Cardinal.MartinsAxiomFull.{0})
    (ℱ : ConvexFilterFamily) (ν : {ν : Measure Cube // IsProbabilityMeasure ν}) :
    ℱ.sets ⊆ (stepFamilyTotal hma ℱ ν).sets := by
  dsimp only [stepFamilyTotal]; split_ifs; exacts [Set.subset_union_left, Set.Subset.rfl]

private lemma card_stepFamilyTotal_le (hma : Cardinal.MartinsAxiomFull.{0})
    (ℱ : ConvexFilterFamily) (ν : {ν : Measure Cube // IsProbabilityMeasure ν}) :
    Cardinal.mk (stepFamilyTotal hma ℱ ν).sets ≤ max Cardinal.aleph0 (Cardinal.mk ℱ.sets) := by
  dsimp only [stepFamilyTotal]; split_ifs with h
  · calc Cardinal.mk (stepFamily hma ℱ h ν).sets
        ≤ Cardinal.mk ℱ.sets + Cardinal.mk (Set.range fun M : ℕ ↦
            convexHull ℚ {x : ℕ →₀ ℚ | ∃ k ≥ M, x = _}) := Cardinal.mk_union_le _ _
      _ ≤ Cardinal.mk ℱ.sets + Cardinal.aleph0 :=
          add_le_add le_rfl (Cardinal.mk_range_le.trans (by simp))
      _ ≤ max Cardinal.aleph0 (Cardinal.mk ℱ.sets) + max Cardinal.aleph0 (Cardinal.mk ℱ.sets) :=
          add_le_add (le_max_right _ _) (le_max_left _ _)
      _ = max Cardinal.aleph0 (Cardinal.mk ℱ.sets) := Cardinal.add_eq_self (le_max_left _ _)
  · exact le_max_right _ _

private noncomputable def baseFamily : ConvexFilterFamily where
  sets := Set.range tailSimplex
  subset_simplex := by rintro _ ⟨k, rfl⟩ x hx; exact hx.1
  convex := by rintro _ ⟨k, rfl⟩; exact convex_tailSimplex k
  fip := by
    classical
    intro E
    let idx : E → ℕ := fun F ↦ F.1.2.choose
    let K : ℕ := Finset.univ.sup idx
    refine ⟨Finsupp.single K (1 : ℚ), (single_mem_tailSimplex K).1,
      Set.mem_iInter₂.mpr fun F hF ↦ ?_⟩
    rw [← F.2.choose_spec]
    exact And.intro (single_mem_tailSimplex K).1 fun n hn ↦ Finsupp.single_eq_of_ne
      (Nat.ne_of_lt (lt_of_lt_of_le hn (Finset.le_sup (f := idx) (Finset.mem_univ (⟨F, hF⟩ : E)))))

private lemma exists_ultrafilter_mokobodski (hma : Cardinal.MartinsAxiomFull.{0}) :
    ∃ 𝒰 : Ultrafilter SimplexPt,
      (∀ k : ℕ, {μ : SimplexPt | ∀ n < k, μ.1 n = 0} ∈ 𝒰) ∧
      (∀ (ν : Measure Cube) [IsProbabilityMeasure ν],
        ∃ gRep : Cube → ℝ, Measurable gRep ∧
          (∀ᵐ y ∂ν, ulim 𝒰 (fun μ ↦ evalSeq μ.1 (fun n ↦ (y n : ℝ))) = gRep y) ∧
          ∫ y, gRep y ∂ν = ulim 𝒰 (fun μ ↦ evalSeq μ.1 (fun n ↦ ∫ y, (y n : ℝ) ∂ν))) := by
  classical
  let ProbCube : Type := {ν : Measure Cube // IsProbabilityMeasure ν}
  let y₀ : Cube := fun _ ↦ ⟨0, by norm_num, by norm_num⟩
  have hProbNe : Nonempty ProbCube := ⟨⟨Measure.dirac y₀, inferInstance⟩⟩
  have hcard_prob : Cardinal.mk ProbCube ≤ Cardinal.mk Cardinal.continuum.{0}.ord.ToType := by
    simpa [Cardinal.mk_ord_toType] using card_probMeasure_cube_le_continuum
  rw [Cardinal.le_def] at hcard_prob
  obtain ⟨fEmb⟩ := hcard_prob
  let enumProb : Set.Iio Cardinal.continuum.{0}.ord → ProbCube :=
    fun i ↦ Function.invFun fEmb (Ordinal.ToType.mk i)
  have henumProb_surj : Function.Surjective enumProb :=
    (Function.invFun_surjective fEmb.injective).comp Ordinal.ToType.mk.surjective
  let chain : Ordinal.{0} → ConvexFilterFamily := fun o ↦
    Ordinal.limitRecOn o baseFamily
      (fun β ih ↦
        if hβ : β < Cardinal.continuum.{0}.ord then
          stepFamilyTotal hma ih (enumProb ⟨β, hβ⟩)
        else ih)
      (fun o ho ih ↦
        if hmono : ∀ (α β : Ordinal.{0}) (hα : α < o) (hβ : β < o),
            α ≤ β → (ih α hα).sets ⊆ (ih β hβ).sets then
          { sets := ⋃ β : Set.Iio o, (ih β.1 β.2).sets
            subset_simplex := fun F hF ↦
              let ⟨β, hFβ⟩ := Set.mem_iUnion.mp hF
              (ih β.1 β.2).subset_simplex F hFβ
            convex := fun F hF ↦
              let ⟨β, hFβ⟩ := Set.mem_iUnion.mp hF
              (ih β.1 β.2).convex F hFβ
            fip := by
              intro E
              let stage : E → Ordinal.{0} := fun F ↦ (Set.mem_iUnion.mp F.1.2).choose.1
              have hstage_lt : ∀ F : E, stage F < o := fun F ↦ (Set.mem_iUnion.mp F.1.2).choose.2
              have hβStar_lt : Finset.univ.sup stage < o := by
                rcases Finset.eq_empty_or_nonempty (Finset.univ : Finset E) with hempty | hne
                · simp [hempty, ho.pos]
                · obtain ⟨F₀, _, hF₀⟩ := Finset.exists_mem_eq_sup Finset.univ hne stage
                  rw [hF₀]; exact hstage_lt F₀
              let E' : Finset (ih (Finset.univ.sup stage) hβStar_lt).sets :=
                Finset.univ.image fun F : E ↦
                  ⟨F.1, hmono (stage F) (Finset.univ.sup stage) (hstage_lt F) hβStar_lt
                    (Finset.le_sup (Finset.mem_univ F)) (Set.mem_iUnion.mp F.1.2).choose_spec⟩
              obtain ⟨x, hx0, hxE'⟩ := (ih (Finset.univ.sup stage) hβStar_lt).fip E'
              exact ⟨x, hx0, Set.mem_iInter₂.mpr fun F hF ↦ Set.mem_iInter₂.mp hxE' _
                (Finset.mem_image.mpr ⟨(⟨F, hF⟩ : E), Finset.mem_univ _, rfl⟩)⟩ }
        else baseFamily)
  have hchain_zero : chain 0 = baseFamily := Ordinal.limitRecOn_zero _ _ _
  have hchain_succ : ∀ β : Ordinal.{0},
      chain (β + 1) = if hβ : β < Cardinal.continuum.{0}.ord then
        stepFamilyTotal hma (chain β) (enumProb ⟨β, hβ⟩) else chain β :=
    fun β ↦ Ordinal.limitRecOn_add_one β _ _ _
  have hchain_lim_of_mono : ∀ {o : Ordinal.{0}}, Order.IsSuccLimit o →
      (∀ (α β : Ordinal.{0}), α < o → β < o → α ≤ β → (chain α).sets ⊆ (chain β).sets) →
      (chain o).sets = ⋃ β : Set.Iio o, (chain β.1).sets := by
    intro o ho hmono
    dsimp only [chain]; rw [Ordinal.limitRecOn_limit _ _ _ _ ho]; dsimp only
    split_ifs with h
    · rfl
    · exact False.elim (h fun α β hα hβ hle ↦ hmono α β hα hβ hle)
  have hchain_mono : ∀ {α β : Ordinal.{0}}, α ≤ β → (chain α).sets ⊆ (chain β).sets := by
    intro α β hαβ
    induction β using Ordinal.limitRecOn generalizing α with
    | zero => rw [le_antisymm hαβ bot_le]
    | add_one γ ih =>
      rcases hαβ.eq_or_lt with rfl | hlt
      · exact Set.Subset.rfl
      · refine (ih (Order.lt_succ_iff.mp (Order.succ_eq_add_one γ ▸ hlt))).trans ?_
        rw [hchain_succ γ]; split_ifs with hγ
        · exact subset_stepFamilyTotal hma (chain γ) (enumProb ⟨γ, hγ⟩)
        · exact Set.Subset.rfl
    | limit o ho ih =>
      rcases hαβ.eq_or_lt with rfl | hlt
      · exact Set.Subset.rfl
      · rw [hchain_lim_of_mono ho fun α' β' _ hβ' hle ↦ ih β' hβ' hle]
        exact Set.subset_iUnion (fun β' : Set.Iio o ↦ (chain β'.1).sets) ⟨α, hlt⟩
  have hcard_chain : ∀ o : Ordinal.{0},
      Cardinal.mk (chain o).sets ≤ max Cardinal.aleph0 o.card := by
    intro o
    induction o using Ordinal.limitRecOn with
    | zero => rw [hchain_zero]; exact (Cardinal.mk_range_le.trans (by simp)).trans (le_max_left _ _)
    | add_one β ih =>
      have hcard_le : Cardinal.mk (chain (β + 1)).sets ≤
          max Cardinal.aleph0 (Cardinal.mk (chain β).sets) := by
        rw [hchain_succ β]; split_ifs with hβ
        · exact card_stepFamilyTotal_le hma (chain β) (enumProb ⟨β, hβ⟩)
        · exact le_max_right _ _
      exact hcard_le.trans (max_le (le_max_left _ _) (ih.trans (max_le (le_max_left _ _)
        ((le_max_right _ _).trans' (Ordinal.card_le_card (Order.le_succ β))))))
    | limit o ho ih =>
      rw [hchain_lim_of_mono ho fun _ _ _ _ hle ↦ hchain_mono hle]
      have hne : Nonempty (Set.Iio o) := ⟨⟨0, ho.pos⟩⟩
      have hsup : (⨆ β : Set.Iio o, Cardinal.lift.{1, 0} (Cardinal.mk (chain β.1).sets)) ≤
          Cardinal.lift.{1, 0} (max Cardinal.aleph0 o.card) := ciSup_le fun β ↦
        Cardinal.lift_le.mpr ((ih β.1 β.2).trans (max_le (le_max_left _ _)
          ((le_max_right _ _).trans' (Ordinal.card_le_card β.2.le))))
      have hlift : Cardinal.lift.{1, 0} (Cardinal.mk (⋃ β : Set.Iio o, (chain β.1).sets)) ≤
          Cardinal.lift.{1, 0} (max Cardinal.aleph0 o.card) := calc
        Cardinal.lift.{1, 0} (Cardinal.mk (⋃ β : Set.Iio o, (chain β.1).sets))
          ≤ Cardinal.lift.{0, 1} (Cardinal.mk (Set.Iio o)) *
              ⨆ β : Set.Iio o, Cardinal.lift.{1, 0} (Cardinal.mk (chain β.1).sets) :=
            Cardinal.mk_iUnion_le_lift _
        _ ≤ Cardinal.lift.{1, 0} o.card * Cardinal.lift.{1, 0} (max Cardinal.aleph0 o.card) := by
            rw [Ordinal.cardinalMk_Iio, Cardinal.lift_id']; exact mul_le_mul' le_rfl hsup
        _ ≤ Cardinal.lift.{1, 0} (max Cardinal.aleph0 o.card) *
              Cardinal.lift.{1, 0} (max Cardinal.aleph0 o.card) :=
            mul_le_mul' (Cardinal.lift_le.mpr (le_max_right _ _)) le_rfl
        _ = Cardinal.lift.{1, 0} (max Cardinal.aleph0 o.card) := by
            rw [← Cardinal.lift_mul, Cardinal.mul_eq_self (le_max_left _ _)]
      exact Cardinal.lift_le.mp hlift
  let ℱ_final : ConvexFilterFamily := chain Cardinal.continuum.{0}.ord
  let S : Set (Set SimplexPt) :=
    Set.range fun F : ℱ_final.sets ↦ {μ : SimplexPt | (μ : ℕ →₀ ℚ) ∈ (F : Set (ℕ →₀ ℚ))}
  have hS_fip : ∀ T : Finset (Set SimplexPt),
      (↑T : Set (Set SimplexPt)) ⊆ S → (⋂₀ (↑T : Set (Set SimplexPt))).Nonempty := by
    intro T hTS
    choose F_of hF_of using fun A : T ↦ hTS A.2
    obtain ⟨x, hx0, hxE⟩ := ℱ_final.fip (Finset.univ.image F_of)
    refine ⟨⟨x, hx0⟩, Set.mem_sInter.mpr fun A hA ↦ ?_⟩
    have hmem := hF_of (⟨A, hA⟩ : T)
    dsimp only at hmem
    change (⟨x, hx0⟩ : SimplexPt) ∈ A
    rw [← hmem]
    exact Set.mem_iInter₂.mp hxE (F_of (⟨A, hA⟩ : T))
      (Finset.mem_image.mpr ⟨(⟨A, hA⟩ : T), Finset.mem_univ _, rfl⟩)
  obtain ⟨𝒰, h𝒰⟩ := Ultrafilter.exists_ultrafilter_of_finite_inter_nonempty S hS_fip
  have hmem_𝒰 : ∀ F ∈ ℱ_final.sets, {μ : SimplexPt | (μ : ℕ →₀ ℚ) ∈ F} ∈ 𝒰 :=
    fun F hF ↦ h𝒰 ⟨⟨F, hF⟩, rfl⟩
  refine ⟨𝒰, fun k ↦ ?_, fun ν _ ↦ ?_⟩
  · have h0 : tailSimplex k ∈ (chain 0).sets := hchain_zero ▸ ⟨k, rfl⟩
    have htail : tailSimplex k ∈ ℱ_final.sets := hchain_mono bot_le h0
    exact Filter.mem_of_superset (hmem_𝒰 (tailSimplex k) htail) fun μ hμ ↦ hμ.2
  · obtain ⟨⟨β, hβ⟩, hβ_eq⟩ := henumProb_surj ⟨ν, inferInstance⟩
    have hβ_lt : β < Cardinal.continuum.{0}.ord := hβ
    have hcard_β : Cardinal.mk (chain β).sets < Cardinal.continuum.{0} :=
      (hcard_chain β).trans_lt (max_lt Cardinal.aleph0_lt_continuum (Cardinal.lt_ord.mp hβ_lt))
    have hstep_eq : chain (β + 1) = stepFamily hma (chain β) hcard_β ⟨ν, inferInstance⟩ := by
      rw [hchain_succ β]; split_ifs
      rw [hβ_eq]; dsimp only [stepFamilyTotal]; split_ifs; rfl
    let hseq := exists_forcing_seq_of_martinsAxiomFull hma (chain β) hcard_β ν
    let gRep : Cube → ℝ := hseq.choose
    let μ_seq : ℕ → (ℕ →₀ ℚ) := hseq.choose_spec.choose
    have hHull_mem : ∀ M : ℕ,
        {μ : SimplexPt | (μ : ℕ →₀ ℚ) ∈ convexHull ℚ {x : ℕ →₀ ℚ | ∃ k ≥ M, x = μ_seq k}} ∈ 𝒰 :=
      fun M ↦ hmem_𝒰 _ (hchain_mono (Order.succ_le_of_lt hβ_lt) (hstep_eq ▸ Or.inr ⟨M, rfl⟩))
    refine ⟨gRep, hseq.choose_spec.choose_spec.1, ?_, ?_⟩
    · filter_upwards [hseq.choose_spec.choose_spec.2.2.2.1] with y hy
      refine ulim_eq_of_tendsto 𝒰 (Metric.tendsto_nhds.mpr fun ε hε ↦ ?_)
      obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hy (ε / 2) (half_pos hε)
      filter_upwards [hHull_mem M] with μ hμ
      rw [Real.dist_eq]
      refine lt_of_le_of_lt (abs_evalSeq_sub_le_of_mem_convexHull μ_seq M (fun n ↦ (y n : ℝ))
        (fun k hk ↦ ?_) hμ) (half_lt_self hε)
      change |evalCube (μ_seq k) y - gRep y| ≤ ε / 2
      rw [← Real.dist_eq]
      exact (hM k hk).le
    · let z_exp : ℕ → ℝ := fun n ↦ ∫ y, (y n : ℝ) ∂ν
      have hz_bdd : ∀ n : ℕ, |z_exp n| ≤ 1 := fun n ↦ by
        calc |∫ y, (y n : ℝ) ∂ν| ≤ ∫ y, |(y n : ℝ)| ∂ν := by
              rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
          _ ≤ ∫ _ : Cube, (1 : ℝ) ∂ν := integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
              (integrable_const 1) (ae_of_all _ fun y ↦ abs_le.mpr (y n).2)
          _ = 1 := by simp
      have hulim_tendsto := tendsto_ulim_of_bounded 𝒰 fun μ ↦ abs_evalSeq_le μ.2 hz_bdd
      rw [← sub_eq_zero, ← abs_eq_zero]
      refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (abs_nonneg _)
      rw [zero_add]
      obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hseq.choose_spec.choose_spec.2.2.2.2
        (ε / 2) (half_pos hε)
      have hU1 : {μ : SimplexPt | |evalSeq μ.1 z_exp - ∫ y, gRep y ∂ν| ≤ ε / 2} ∈ 𝒰 :=
        Filter.mem_of_superset (hHull_mem M) fun μ hμ ↦
          abs_evalSeq_sub_le_of_mem_convexHull μ_seq M z_exp
            (fun k hk ↦ by simpa [Real.dist_eq] using (hM k hk).le) hμ
      have hU2 : {μ : SimplexPt |
          |evalSeq μ.1 z_exp - ulim 𝒰 (fun μ' : SimplexPt ↦ evalSeq μ'.1 z_exp)| ≤ ε / 2} ∈ 𝒰 := by
        filter_upwards [Metric.tendsto_nhds.mp hulim_tendsto (ε / 2) (half_pos hε)] with μ hμ
        simpa [Real.dist_eq] using hμ.le
      obtain ⟨μ, hμ1, hμ2⟩ := Filter.nonempty_of_mem (Filter.inter_mem hU1 hU2)
      calc |∫ y, gRep y ∂ν - ulim 𝒰 (fun μ' : SimplexPt ↦ evalSeq μ'.1 z_exp)|
          ≤ |∫ y, gRep y ∂ν - evalSeq μ.1 z_exp| +
              |evalSeq μ.1 z_exp - ulim 𝒰 (fun μ' : SimplexPt ↦ evalSeq μ'.1 z_exp)| :=
            abs_sub_le _ _ _
        _ ≤ ε / 2 + ε / 2 := by
            rw [abs_sub_comm (∫ y, gRep y ∂ν) (evalSeq μ.1 z_exp)]
            exact add_le_add hμ1 hμ2
        _ = ε := add_halves ε

private noncomputable def cesaroAvg (a : ℕ → ℝ) (N : ℕ) : ℝ :=
  (1 / ((N : ℝ) + 1)) * ∑ n ∈ Finset.range (N + 1), a n

private lemma abs_cesaroAvg_le {a : ℕ → ℝ} {C : ℝ} (hC : ∀ n : ℕ, |a n| ≤ C) (N : ℕ) :
    |cesaroAvg a N| ≤ C := by
  have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  rw [cesaroAvg, abs_mul, abs_of_pos (one_div_pos.mpr hpos)]
  calc (1 / ((N : ℝ) + 1)) * |∑ n ∈ Finset.range (N + 1), a n|
      ≤ (1 / ((N : ℝ) + 1)) * ∑ n ∈ Finset.range (N + 1), |a n| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (one_div_pos.mpr hpos).le
    _ ≤ (1 / ((N : ℝ) + 1)) * ∑ _ ∈ Finset.range (N + 1), C :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦ hC n) (one_div_pos.mpr hpos).le
    _ = C := by simp [Finset.sum_const, Finset.card_range]; field_simp

private lemma cesaroAvg_add (a b : ℕ → ℝ) : cesaroAvg (a + b) = cesaroAvg a + cesaroAvg b := by
  ext N; simp only [cesaroAvg, Pi.add_apply, Finset.sum_add_distrib, mul_add]

private lemma cesaroAvg_smul (c : ℝ) (a : ℕ → ℝ) : cesaroAvg (c • a) = c • cesaroAvg a := by
  ext N; simp only [cesaroAvg, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]; ring

private lemma tendsto_cesaroAvg_shift_sub {a : ℕ → ℝ} {C : ℝ} (hC : ∀ n : ℕ, |a n| ≤ C) :
    Tendsto (fun N : ℕ ↦ cesaroAvg (fun n ↦ a (n + 1)) N - cesaroAvg a N) atTop (𝓝 0) := by
  have hdiff : ∀ N : ℕ,
      cesaroAvg (fun n ↦ a (n + 1)) N - cesaroAvg a N = (a (N + 1) - a 0) / ((N : ℝ) + 1) := by
    intro N
    have hsum : ∑ n ∈ Finset.range (N + 1), a (n + 1) =
        (∑ n ∈ Finset.range (N + 1), a n) + a (N + 1) - a 0 := by
      have h1 := (Finset.sum_range_succ' a (N + 1)).symm
      have h2 := Finset.sum_range_succ a (N + 1)
      linarith
    simp only [cesaroAvg, hsum]; ring
  simp_rw [hdiff, Metric.tendsto_atTop]
  intro ε hε
  have hC0 : 0 ≤ C := (abs_nonneg (a 0)).trans (hC 0)
  obtain ⟨K, hK⟩ := exists_nat_one_div_lt (by positivity : 0 < ε / (2 * C + 1))
  refine ⟨K, fun N hN ↦ ?_⟩
  have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hnum : |a (N + 1) - a 0| ≤ 2 * C :=
    (abs_sub _ _).trans (by rw [two_mul]; exact add_le_add (hC (N + 1)) (hC 0))
  have hN1 : 1 / ((N : ℝ) + 1) ≤ 1 / ((K : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hN 1)
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hpos]
  calc |a (N + 1) - a 0| / ((N : ℝ) + 1)
      ≤ (2 * C) * (1 / ((N : ℝ) + 1)) := by rw [div_eq_mul_one_div]; gcongr
    _ ≤ (2 * C + 1) * (1 / ((K : ℝ) + 1)) := by
        have h1 : (2 * C) * (1 / ((N : ℝ) + 1)) ≤ (2 * C) * (1 / ((K : ℝ) + 1)) := by gcongr
        have h2 : 0 ≤ 1 / ((K : ℝ) + 1) := by positivity
        linarith
    _ < (2 * C + 1) * (ε / (2 * C + 1)) := by gcongr
    _ = ε := by field_simp

private lemma measurable_cesaroCube :
    Measurable (fun (y : Cube) (N : ℕ) ↦ (⟨cesaroAvg (fun n ↦ (y n : ℝ)) N,
      abs_le.mp (abs_cesaroAvg_le (fun n ↦ abs_le.mpr (y n).2) N)⟩ : Set.Icc (-1 : ℝ) 1)) :=
  (continuous_pi fun _ ↦ Continuous.subtype_mk
    (continuous_const.mul (continuous_finsetSum _ fun n _ ↦
      continuous_subtype_val.comp (continuous_apply n))) _).measurable

/-- **Mokobodski's Theorem under Full Martin's Axiom**: assuming `Cardinal.MartinsAxiomFull.{0}`,
there exists a `MeasureTheory.MokobodskiMean` on `ℕ → ℝ`. -/
theorem exists_mokobodskiMean_of_martinsAxiomFull (hma : Cardinal.MartinsAxiomFull.{0}) :
    Nonempty MokobodskiMean := by
  obtain ⟨𝒰, h𝒰_tail, h𝒰_prob⟩ := exists_ultrafilter_mokobodski hma
  let M : (ℕ → ℝ) → ℝ := fun a ↦ ulim 𝒰 (fun μ : SimplexPt ↦ evalSeq μ.1 a)
  have hM_tendsto_zero : ∀ d : ℕ → ℝ, Tendsto d atTop (𝓝 0) → M d = 0 := by
    intro d hd
    refine ulim_eq_of_tendsto 𝒰 (Metric.tendsto_nhds.mpr fun ε hε ↦ ?_)
    obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp hd (ε / 2) (half_pos hε)
    filter_upwards [h𝒰_tail k] with μ hμ
    rw [Real.dist_eq, sub_zero]
    calc |evalSeq μ.1 d| ≤ ∑ n ∈ μ.1.support, |(μ.1 n : ℝ) * d n| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ n ∈ μ.1.support, (μ.1 n : ℝ) * |d n| := Finset.sum_congr rfl fun n _ ↦ by
          rw [abs_mul, abs_of_nonneg (Rat.cast_nonneg.mpr (μ.2.1 n))]
      _ ≤ ∑ n ∈ μ.1.support, (μ.1 n : ℝ) * (ε / 2) := Finset.sum_le_sum fun n hn ↦ by
          have hkn : k ≤ n :=
            by_contra fun hlt ↦ Finsupp.mem_support_iff.mp hn (hμ n (not_le.mp hlt))
          exact mul_le_mul_of_nonneg_left (by simpa [Real.dist_eq] using (hk n hkn).le)
            (Rat.cast_nonneg.mpr (μ.2.1 n))
      _ = ε / 2 := by
          have hsum1 : (∑ n ∈ μ.1.support, (μ.1 n : ℝ)) = 1 := by exact_mod_cast μ.2.2
          rw [← Finset.sum_mul, hsum1, one_mul]
      _ < ε := half_lt_self hε
  let mFun : (ℕ → ℝ) → ℝ := fun a ↦ M (cesaroAvg a)
  let Ψ : Cube → Cube := fun y N ↦ ⟨cesaroAvg (fun n ↦ (y n : ℝ)) N,
    abs_le.mp (abs_cesaroAvg_le (fun n ↦ abs_le.mpr (y n).2) N)⟩
  have hΨ : Measurable Ψ := measurable_cesaroCube
  have h_cesaro_bdd : ∀ {a : ℕ → ℝ} {C : ℝ}, (∀ n, |a n| ≤ C) →
      ∀ μ : SimplexPt, |evalSeq μ.1 (cesaroAvg a)| ≤ C :=
    fun hC μ ↦ abs_evalSeq_le μ.2 (abs_cesaroAvg_le hC)
  refine ⟨⟨mFun, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro a b ha hb
    obtain ⟨Ca, hCa⟩ := isBoundedSeq_iff_exists.mp ha
    obtain ⟨Cb, hCb⟩ := isBoundedSeq_iff_exists.mp hb
    have heq : (fun μ : SimplexPt ↦ evalSeq μ.1 (cesaroAvg (a + b))) =
        (fun μ : SimplexPt ↦ evalSeq μ.1 (cesaroAvg a)) +
        (fun μ : SimplexPt ↦ evalSeq μ.1 (cesaroAvg b)) := by
      ext μ; rw [cesaroAvg_add]; simp only [evalSeq, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    exact (congrArg (ulim 𝒰) heq).trans (ulim_add 𝒰 (h_cesaro_bdd hCa) (h_cesaro_bdd hCb))
  · intro c a ha
    obtain ⟨Ca, hCa⟩ := isBoundedSeq_iff_exists.mp ha
    have heq : (fun μ : SimplexPt ↦ evalSeq μ.1 (cesaroAvg (c • a))) =
        c • (fun μ : SimplexPt ↦ evalSeq μ.1 (cesaroAvg a)) := by
      ext μ; rw [cesaroAvg_smul, Pi.smul_apply, smul_eq_mul]
      simp only [evalSeq, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun n _ ↦ by ring
    exact (congrArg (ulim 𝒰) heq).trans (ulim_smul 𝒰 c (h_cesaro_bdd hCa))
  · intro a ha h0
    obtain ⟨Ca, hCa⟩ := isBoundedSeq_iff_exists.mp ha
    exact ulim_nonneg 𝒰 (h_cesaro_bdd hCa) fun μ ↦ Finset.sum_nonneg fun n _ ↦
      mul_nonneg (Rat.cast_nonneg.mpr (μ.2.1 n))
        (mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ h0 k))
  · have heq : (fun μ : SimplexPt ↦ evalSeq μ.1 (cesaroAvg (fun _ ↦ 1))) = fun _ ↦ 1 := by
      ext μ
      have hces : cesaroAvg (fun _ : ℕ ↦ (1 : ℝ)) = fun _ ↦ 1 := by
        ext N; simp [cesaroAvg, Finset.sum_const, Finset.card_range]; field_simp
      rw [hces, evalSeq]; simp only [mul_one]; exact_mod_cast μ.2.2
    exact (congrArg (ulim 𝒰) heq).trans (ulim_const 𝒰 1)
  · intro a ha
    obtain ⟨C, hC⟩ := isBoundedSeq_iff_exists.mp ha
    let d : ℕ → ℝ := cesaroAvg (fun n ↦ a (n + 1)) - cesaroAvg a
    have h1 : ∀ μ : SimplexPt, |evalSeq μ.1 d| ≤ 2 * C := fun μ ↦
      abs_evalSeq_le μ.2 fun N ↦ (abs_sub _ _).trans (by
        rw [two_mul]
        exact add_le_add (abs_cesaroAvg_le (fun n ↦ hC (n + 1)) N) (abs_cesaroAvg_le hC N))
    have hsum : (fun μ : SimplexPt ↦ evalSeq μ.1 (cesaroAvg fun n ↦ a (n + 1))) =
        (fun μ : SimplexPt ↦ evalSeq μ.1 d) +
        (fun μ : SimplexPt ↦ evalSeq μ.1 (cesaroAvg a)) := by
      ext μ; rw [show cesaroAvg (fun n ↦ a (n + 1)) = d + cesaroAvg a from by simp [d]]
      simp only [evalSeq, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    exact ((congrArg (ulim 𝒰) hsum).trans (ulim_add 𝒰 h1 (h_cesaro_bdd hC))).trans
      (by change M d + M (cesaroAvg a) = M (cesaroAvg a)
          rw [hM_tendsto_zero d (tendsto_cesaroAvg_shift_sub hC), zero_add])
  · intro s hs
    rw [MeasurableSpace.measurableSet_universallyMeasurable_iff,
      universallyMeasurableSet_iff_forall_isProbabilityMeasure]
    intro ν _
    obtain ⟨gRep, hgRep_meas, hae, -⟩ := h𝒰_prob (Measure.map Ψ ν)
    have hgΨ : NullMeasurable (gRep ∘ Ψ) ν := (hgRep_meas.comp hΨ).nullMeasurable
    have hae' : (gRep ∘ Ψ) =ᵐ[ν] (fun y : Cube ↦ mFun (fun n ↦ (y n : ℝ))) :=
      (ae_of_ae_map hΨ.aemeasurable hae).mono fun y hy ↦ hy.symm
    exact hgΨ.congr hae' hs
  · intro ν _
    obtain ⟨gRep, hgRep_meas, hae, hfub⟩ := h𝒰_prob (Measure.map Ψ ν)
    have hae' : (fun y : Cube ↦ mFun (fun n ↦ (y n : ℝ))) =ᵐ[ν] (gRep ∘ Ψ) :=
      ae_of_ae_map hΨ.aemeasurable hae
    have h_coord_meas : ∀ n : ℕ, Measurable (fun y : Cube ↦ (y n : ℝ)) :=
      fun n ↦ (continuous_subtype_val.comp (continuous_apply n)).measurable
    have h_coord_int : ∀ n : ℕ, Integrable (fun y : Cube ↦ (y n : ℝ)) ν := fun n ↦
      Integrable.of_bound (h_coord_meas n).aestronglyMeasurable 1
        (ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs] using abs_le.mpr (y n).2)
    have h_map_coord : ∀ N : ℕ,
        ∫ y', (y' N : ℝ) ∂(Measure.map Ψ ν) = cesaroAvg (fun n ↦ ∫ y, (y n : ℝ) ∂ν) N := fun N ↦ by
      rw [integral_map hΨ.aemeasurable (h_coord_meas N).aestronglyMeasurable]
      simp only [Ψ, cesaroAvg]
      rw [integral_const_mul, integral_finsetSum _ fun n _ ↦ h_coord_int n]
    calc ∫ y, mFun (fun n ↦ (y n : ℝ)) ∂ν
        = ∫ y, gRep (Ψ y) ∂ν := integral_congr_ae hae'
      _ = ∫ y', gRep y' ∂(Measure.map Ψ ν) :=
          (integral_map hΨ.aemeasurable hgRep_meas.aestronglyMeasurable).symm
      _ = M (fun N ↦ ∫ y', (y' N : ℝ) ∂(Measure.map Ψ ν)) := hfub
      _ = M (cesaroAvg (fun n ↦ ∫ y, (y n : ℝ) ∂ν)) := by congr 1; ext N; exact h_map_coord N

/-- **Existence of a Mokobodski Mean under the Continuum Hypothesis**: assuming
`Cardinal.ContinuumHypothesis`, full Martin's Axiom holds
(`Cardinal.ContinuumHypothesis.martinsAxiomFull`), yielding a `MeasureTheory.MokobodskiMean`. -/
theorem exists_mokobodskiMean_of_continuumHypothesis (hch : Cardinal.ContinuumHypothesis) :
    Nonempty MokobodskiMean :=
  exists_mokobodskiMean_of_martinsAxiomFull hch.martinsAxiomFull

end TransfiniteConstruction

end MeasureTheory
