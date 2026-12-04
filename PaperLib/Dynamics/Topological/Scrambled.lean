/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Dynamics.LinearDynamics.UpperDensity.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.Bases
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Li–Yorke and Distributional $n$-Scrambled Tuples, Sets, and Conjugacy Invariance

This module develops $n$-ary proximality, separation, distributional proximality, distributional
separation, and (distributional) scrambledness for discrete-time dynamical systems `f : X → X` on
pseudometric and compact metric spaces:

1. **Multivariate pairwise tuple distances (`Dynamics.lowerDist`, `Dynamics.upperDist`)**:
   minimum and maximum pairwise distances over distinct indices `j < k` in `Fin n` for `n ≥ 2`,
   with permutation invariance, subtuple monotonicity under injections, continuity, and Borel
   measurability on second-countable spaces.
2. **Tuple chaos predicates (`IsProximalTuple`, `IsDistProximalTuple`, `IsSeparatedTuple`,
   `IsDistSeparatedTuple`, `IsScrambledTuple`, `IsDistScrambledTuple`)**:
   totalization-free quantifier and prefix-density definitions on arbitrary (possibly unbounded)
   pseudometric spaces, exact `EReal` `liminf`/`limsup` equivalences (and `ℝ` `liminf`/`limsup`
   equivalences under `BoundedSpace` / `CompactSpace`), implications from distributional chaos to
   Li–Yorke chaos, permutation invariance, subtuple inheritance, and invariance under integer shifts
   `T ^ i` of any bijection `T : Equiv.Perm X`.
3. **$n$-scrambled and finitely scrambled sets and topological conjugacy invariance**:
   `Dynamics.IsNScrambledSet`, `Dynamics.IsDistScrambledSet`, `Dynamics.IsFinitelyScrambledSet`,
   `Dynamics.IsDistFinitelyScrambledSet`, subset and arity monotonicity, and invariance under
   uniform equivalences and compact-metric homeomorphisms (including compatible metric changes on
   compact spaces).

## Main declarations

- `Dynamics.tuplePairFinset`, `Dynamics.lowerDist`, `Dynamics.upperDist`.
- `Dynamics.IsProximalTuple`, `Dynamics.IsDistProximalTuple`, `Dynamics.IsSeparatedTuple`,
  `Dynamics.IsDistSeparatedTuple`, `Dynamics.IsScrambledTuple`, `Dynamics.IsDistScrambledTuple`.
- `Dynamics.IsNScrambledSet`, `Dynamics.IsDistScrambledSet`, `Dynamics.IsFinitelyScrambledSet`,
  `Dynamics.IsDistFinitelyScrambledSet`.
- `Dynamics.isScrambledTuple_iff_of_homeomorph_compactSpace`,
  `Dynamics.isDistScrambledTuple_iff_of_homeomorph_compactSpace`,
  `Dynamics.isNScrambledSet_iff_of_homeomorph_compactSpace`,
  `Dynamics.isDistScrambledSet_iff_of_homeomorph_compactSpace`.
-/

@[expose] public section

namespace Dynamics

open Filter Function Set Topology
open scoped Topology

section PairwiseTupleDistances

/-- Strictly increasing index pairs `(j, k) : Fin n × Fin n` with `j < k`. -/
def tuplePairFinset (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2)

lemma tuplePairFinset_def (n : ℕ) :
    tuplePairFinset n = Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2) :=
  rfl

@[simp, grind =]
lemma mem_tuplePairFinset_iff {n : ℕ} {p : Fin n × Fin n} :
    p ∈ tuplePairFinset n ↔ p.1 < p.2 := by
  simp [tuplePairFinset_def]

lemma tuplePairFinset_nonempty {n : ℕ} (hn : 2 ≤ n) : (tuplePairFinset n).Nonempty :=
  ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), mem_tuplePairFinset_iff.mpr (by simp [Fin.lt_def])⟩

variable {X : Type*} [PseudoMetricSpace X]

/-- Minimum pairwise distance $\underline{d}_X(x) = \min_{j < k < n} d_X(x(j), x(k))$ of a tuple
`x : Fin n → X` for `n ≥ 2`. -/
noncomputable def lowerDist {n : ℕ} (hn : 2 ≤ n) (x : Fin n → X) : ℝ :=
  (tuplePairFinset n).inf' (tuplePairFinset_nonempty hn) (fun p ↦ dist (x p.1) (x p.2))

lemma lowerDist_def {n : ℕ} (hn : 2 ≤ n) (x : Fin n → X) :
    lowerDist hn x =
      (tuplePairFinset n).inf' (tuplePairFinset_nonempty hn) (fun p ↦ dist (x p.1) (x p.2)) :=
  rfl

/-- Maximum pairwise distance $\overline{d}_X(x) = \max_{j < k < n} d_X(x(j), x(k))$ of a tuple
`x : Fin n → X` for `n ≥ 2`. -/
noncomputable def upperDist {n : ℕ} (hn : 2 ≤ n) (x : Fin n → X) : ℝ :=
  (tuplePairFinset n).sup' (tuplePairFinset_nonempty hn) (fun p ↦ dist (x p.1) (x p.2))

lemma upperDist_def {n : ℕ} (hn : 2 ≤ n) (x : Fin n → X) :
    upperDist hn x =
      (tuplePairFinset n).sup' (tuplePairFinset_nonempty hn) (fun p ↦ dist (x p.1) (x p.2)) :=
  rfl

lemma lt_lowerDist_iff {n : ℕ} {hn : 2 ≤ n} {x : Fin n → X} {r : ℝ} :
    r < lowerDist hn x ↔ ∀ j k : Fin n, j < k → r < dist (x j) (x k) := by
  rw [lowerDist_def, Finset.lt_inf'_iff]
  exact ⟨fun h j k hjk ↦ h (j, k) (mem_tuplePairFinset_iff.mpr hjk),
    fun h ⟨j, k⟩ hmem ↦ h j k (mem_tuplePairFinset_iff.mp hmem)⟩

lemma le_lowerDist_iff {n : ℕ} {hn : 2 ≤ n} {x : Fin n → X} {r : ℝ} :
    r ≤ lowerDist hn x ↔ ∀ j k : Fin n, j < k → r ≤ dist (x j) (x k) := by
  rw [lowerDist_def, Finset.le_inf'_iff]
  exact ⟨fun h j k hjk ↦ h (j, k) (mem_tuplePairFinset_iff.mpr hjk),
    fun h ⟨j, k⟩ hmem ↦ h j k (mem_tuplePairFinset_iff.mp hmem)⟩

lemma lowerDist_lt_iff {n : ℕ} {hn : 2 ≤ n} {x : Fin n → X} {r : ℝ} :
    lowerDist hn x < r ↔ ∃ j k : Fin n, j < k ∧ dist (x j) (x k) < r := by
  rw [← not_iff_not, not_lt, not_exists]
  simp only [not_exists, not_and, not_lt]
  exact le_lowerDist_iff

lemma upperDist_lt_iff {n : ℕ} {hn : 2 ≤ n} {x : Fin n → X} {r : ℝ} :
    upperDist hn x < r ↔ ∀ j k : Fin n, j < k → dist (x j) (x k) < r := by
  rw [upperDist_def, Finset.sup'_lt_iff]
  exact ⟨fun h j k hjk ↦ h (j, k) (mem_tuplePairFinset_iff.mpr hjk),
    fun h ⟨j, k⟩ hmem ↦ h j k (mem_tuplePairFinset_iff.mp hmem)⟩

lemma upperDist_le_iff {n : ℕ} {hn : 2 ≤ n} {x : Fin n → X} {r : ℝ} :
    upperDist hn x ≤ r ↔ ∀ j k : Fin n, j < k → dist (x j) (x k) ≤ r := by
  rw [upperDist_def, Finset.sup'_le_iff]
  exact ⟨fun h j k hjk ↦ h (j, k) (mem_tuplePairFinset_iff.mpr hjk),
    fun h ⟨j, k⟩ hmem ↦ h j k (mem_tuplePairFinset_iff.mp hmem)⟩

lemma lt_upperDist_iff {n : ℕ} {hn : 2 ≤ n} {x : Fin n → X} {r : ℝ} :
    r < upperDist hn x ↔ ∃ j k : Fin n, j < k ∧ r < dist (x j) (x k) := by
  rw [← not_iff_not, not_lt, not_exists]
  simp only [not_exists, not_and, not_lt]
  exact upperDist_le_iff

lemma lowerDist_nonneg {n : ℕ} (hn : 2 ≤ n) (x : Fin n → X) : 0 ≤ lowerDist hn x :=
  le_lowerDist_iff.mpr fun _ _ _ ↦ dist_nonneg

lemma upperDist_nonneg {n : ℕ} (hn : 2 ≤ n) (x : Fin n → X) : 0 ≤ upperDist hn x := by
  let j : Fin n := ⟨0, by omega⟩
  let k : Fin n := ⟨1, by omega⟩
  have hjk : j < k := by simp [j, k, Fin.lt_def]
  exact (lowerDist_nonneg hn x).trans <|
    (le_lowerDist_iff.mp le_rfl j k hjk).trans (upperDist_le_iff.mp le_rfl j k hjk)

lemma lowerDist_le_upperDist {n : ℕ} (hn : 2 ≤ n) (x : Fin n → X) :
    lowerDist hn x ≤ upperDist hn x := by
  let j : Fin n := ⟨0, by omega⟩
  let k : Fin n := ⟨1, by omega⟩
  have hjk : j < k := by simp [j, k, Fin.lt_def]
  exact (le_lowerDist_iff.mp le_rfl j k hjk).trans (upperDist_le_iff.mp le_rfl j k hjk)

lemma lowerDist_le_comp_injective {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {ι : Fin m → Fin n} (hι : Injective ι) (x : Fin n → X) :
    lowerDist hn x ≤ lowerDist hm (x ∘ ι) := by
  refine le_lowerDist_iff.mpr fun j k hjk ↦ ?_
  rcases lt_or_gt_of_ne (hι.ne hjk.ne) with hlt | hgt
  · exact le_lowerDist_iff.mp le_rfl _ _ hlt
  · simpa only [comp_apply, dist_comm] using le_lowerDist_iff.mp le_rfl _ _ hgt

lemma upperDist_comp_injective_le {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {ι : Fin m → Fin n} (hι : Injective ι) (x : Fin n → X) :
    upperDist hm (x ∘ ι) ≤ upperDist hn x := by
  refine upperDist_le_iff.mpr fun j k hjk ↦ ?_
  rcases lt_or_gt_of_ne (hι.ne hjk.ne) with hlt | hgt
  · exact upperDist_le_iff.mp le_rfl _ _ hlt
  · simpa only [comp_apply, dist_comm] using upperDist_le_iff.mp le_rfl _ _ hgt

@[simp]
lemma lowerDist_comp_perm {n : ℕ} (hn : 2 ≤ n) (x : Fin n → X) (σ : Equiv.Perm (Fin n)) :
    lowerDist hn (x ∘ σ) = lowerDist hn x := by
  refine le_antisymm ?_ (lowerDist_le_comp_injective hn hn σ.injective x)
  have hle := lowerDist_le_comp_injective hn hn σ.symm.injective (x ∘ σ)
  simpa [Function.comp_assoc] using hle

@[simp]
lemma upperDist_comp_perm {n : ℕ} (hn : 2 ≤ n) (x : Fin n → X) (σ : Equiv.Perm (Fin n)) :
    upperDist hn (x ∘ σ) = upperDist hn x := by
  refine le_antisymm (upperDist_comp_injective_le hn hn σ.injective x) ?_
  have hle := upperDist_comp_injective_le hn hn σ.symm.injective (x ∘ σ)
  simpa [Function.comp_assoc] using hle

private lemma continuous_finset_inf' {α ι : Type*} [TopologicalSpace α]
    {s : Finset ι} (hs : s.Nonempty) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ s.inf' hs (fun i ↦ f i a)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i =>
    simpa using hf i (Finset.mem_singleton_self i)
  | cons i s hi hne ih =>
    have hcont_i : Continuous (f i) := hf i (Finset.mem_cons_self i s)
    have hcont_s : Continuous (fun a ↦ s.inf' hne (fun j ↦ f j a)) :=
      ih fun j hj ↦ hf j (Finset.mem_cons_of_mem hj)
    have heq : (fun a ↦ (Finset.cons i s hi).inf' (Finset.cons_nonempty hi)
        (fun j ↦ f j a)) = fun a ↦ min (f i a) (s.inf' hne (fun j ↦ f j a)) :=
      funext fun a ↦ Finset.inf'_cons hne (fun j ↦ f j a)
    rw [heq]
    exact hcont_i.min hcont_s

private lemma continuous_finset_sup' {α ι : Type*} [TopologicalSpace α]
    {s : Finset ι} (hs : s.Nonempty) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ s.sup' hs (fun i ↦ f i a)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i =>
    simpa using hf i (Finset.mem_singleton_self i)
  | cons i s hi hne ih =>
    have hcont_i : Continuous (f i) := hf i (Finset.mem_cons_self i s)
    have hcont_s : Continuous (fun a ↦ s.sup' hne (fun j ↦ f j a)) :=
      ih fun j hj ↦ hf j (Finset.mem_cons_of_mem hj)
    have heq : (fun a ↦ (Finset.cons i s hi).sup' (Finset.cons_nonempty hi)
        (fun j ↦ f j a)) = fun a ↦ max (f i a) (s.sup' hne (fun j ↦ f j a)) :=
      funext fun a ↦ Finset.sup'_cons hne (fun j ↦ f j a)
    rw [heq]
    exact hcont_i.max hcont_s

/-- Continuity of `lowerDist hn : (Fin n → X) → ℝ`. -/
theorem continuous_lowerDist {n : ℕ} (hn : 2 ≤ n) : Continuous (lowerDist (X := X) hn) :=
  continuous_finset_inf' (tuplePairFinset_nonempty hn)
    (fun p (x : Fin n → X) ↦ dist (x p.1) (x p.2))
    fun p _ ↦ continuous_dist.comp₂ (continuous_apply p.1) (continuous_apply p.2)

/-- Continuity of `upperDist hn : (Fin n → X) → ℝ`. -/
theorem continuous_upperDist {n : ℕ} (hn : 2 ≤ n) : Continuous (upperDist (X := X) hn) :=
  continuous_finset_sup' (tuplePairFinset_nonempty hn)
    (fun p (x : Fin n → X) ↦ dist (x p.1) (x p.2))
    fun p _ ↦ continuous_dist.comp₂ (continuous_apply p.1) (continuous_apply p.2)

private lemma measurable_finset_inf' {α ι : Type*} [MeasurableSpace α]
    {s : Finset ι} (hs : s.Nonempty) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun a ↦ s.inf' hs (fun i ↦ f i a)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i =>
    simpa using hf i (Finset.mem_singleton_self i)
  | cons i s hi hne ih =>
    have hm_i : Measurable (f i) := hf i (Finset.mem_cons_self i s)
    have hm_s : Measurable (fun a ↦ s.inf' hne (fun j ↦ f j a)) :=
      ih fun j hj ↦ hf j (Finset.mem_cons_of_mem hj)
    have heq : (fun a ↦ (Finset.cons i s hi).inf' (Finset.cons_nonempty hi)
        (fun j ↦ f j a)) = fun a ↦ min (f i a) (s.inf' hne (fun j ↦ f j a)) :=
      funext fun a ↦ Finset.inf'_cons hne (fun j ↦ f j a)
    rw [heq]
    exact (continuous_min.measurable).comp (hm_i.prodMk hm_s)

private lemma measurable_finset_sup' {α ι : Type*} [MeasurableSpace α]
    {s : Finset ι} (hs : s.Nonempty) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun a ↦ s.sup' hs (fun i ↦ f i a)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i =>
    simpa using hf i (Finset.mem_singleton_self i)
  | cons i s hi hne ih =>
    have hm_i : Measurable (f i) := hf i (Finset.mem_cons_self i s)
    have hm_s : Measurable (fun a ↦ s.sup' hne (fun j ↦ f j a)) :=
      ih fun j hj ↦ hf j (Finset.mem_cons_of_mem hj)
    have heq : (fun a ↦ (Finset.cons i s hi).sup' (Finset.cons_nonempty hi)
        (fun j ↦ f j a)) = fun a ↦ max (f i a) (s.sup' hne (fun j ↦ f j a)) :=
      funext fun a ↦ Finset.sup'_cons hne (fun j ↦ f j a)
    rw [heq]
    exact (continuous_max.measurable).comp (hm_i.prodMk hm_s)

/-- Measurability of `lowerDist hn : (Fin n → X) → ℝ` on a second-countable Borel space. -/
theorem measurable_lowerDist [SecondCountableTopology X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {n : ℕ} (hn : 2 ≤ n) :
    Measurable (lowerDist (X := X) hn) :=
  measurable_finset_inf' (tuplePairFinset_nonempty hn)
    (fun p (x : Fin n → X) ↦ dist (x p.1) (x p.2))
    fun p _ ↦ Measurable.dist (measurable_pi_apply p.1) (measurable_pi_apply p.2)

/-- Measurability of `upperDist hn : (Fin n → X) → ℝ` on a second-countable Borel space. -/
theorem measurable_upperDist [SecondCountableTopology X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {n : ℕ} (hn : 2 ≤ n) :
    Measurable (upperDist (X := X) hn) :=
  measurable_finset_sup' (tuplePairFinset_nonempty hn)
    (fun p (x : Fin n → X) ↦ dist (x p.1) (x p.2))
    fun p _ ↦ Measurable.dist (measurable_pi_apply p.1) (measurable_pi_apply p.2)

end PairwiseTupleDistances

section ScrambledTuples

variable {X : Type*} [PseudoMetricSpace X]

/-- A finite tuple `x : Fin n → X` is **proximal** for `f : X → X` if `2 ≤ n` and
$\liminf_{i \to \infty} \overline{d}_X(f^i \circ x) = 0$. -/
def IsProximalTuple (f : X → X) {n : ℕ} (x : Fin n → X) : Prop :=
  2 ≤ n ∧ ∀ ε > 0, ∀ N : ℕ, ∃ i ≥ N, ∀ j k : Fin n, j < k → dist (f^[i] (x j)) (f^[i] (x k)) < ε

lemma isProximalTuple_def (f : X → X) {n : ℕ} (x : Fin n → X) :
    IsProximalTuple f x =
      (2 ≤ n ∧ ∀ ε > 0, ∀ N : ℕ, ∃ i ≥ N,
        ∀ j k : Fin n, j < k → dist (f^[i] (x j)) (f^[i] (x k)) < ε) :=
  rfl

lemma isProximalTuple_iff {f : X → X} {n : ℕ} {x : Fin n → X} :
    IsProximalTuple f x ↔
      2 ≤ n ∧ ∀ ε > 0, ∀ N : ℕ, ∃ i ≥ N,
        ∀ j k : Fin n, j < k → dist (f^[i] (x j)) (f^[i] (x k)) < ε :=
  Iff.rfl

lemma isProximalTuple_iff_upperDist {f : X → X} {n : ℕ} (hn : 2 ≤ n) {x : Fin n → X} :
    IsProximalTuple f x ↔ ∀ ε > 0, ∀ N : ℕ, ∃ i ≥ N, upperDist hn (f^[i] ∘ x) < ε := by
  simp only [isProximalTuple_iff, hn, true_and, upperDist_lt_iff, comp_apply]

/-- Unbounded-safe `EReal` `liminf` characterization of `IsProximalTuple`: even when `X` is
unbounded, `IsProximalTuple f x` holds iff $\liminf_{i \to \infty} \overline{d}_X(f^i \circ x) = 0$
in `EReal`. -/
theorem isProximalTuple_iff_liminf_ereal {f : X → X} {n : ℕ} (hn : 2 ≤ n) {x : Fin n → X} :
    IsProximalTuple f x ↔
      Filter.liminf (fun i : ℕ ↦ (upperDist hn (f^[i] ∘ x) : EReal)) Filter.atTop = 0 := by
  rw [isProximalTuple_iff_upperDist hn]
  have hnonneg : (0 : EReal) ≤
      Filter.liminf (fun i : ℕ ↦ (upperDist hn (f^[i] ∘ x) : EReal)) Filter.atTop :=
    Filter.le_liminf_of_le (by isBoundedDefault)
      (Filter.Eventually.of_forall fun i ↦ by exact_mod_cast upperDist_nonneg hn (f^[i] ∘ x))
  constructor
  · intro h
    refine le_antisymm ?_ hnonneg
    refine le_of_forall_gt_imp_ge_of_dense fun r hr ↦ ?_
    rcases eq_or_ne r ⊤ with rfl | hr_top
    · exact le_top
    · have hr_bot : r ≠ ⊥ := (lt_of_le_of_lt bot_le hr).ne'
      lift r to ℝ using ⟨hr_top, hr_bot⟩
      have hr_pos : 0 < r := by exact_mod_cast hr
      refine Filter.liminf_le_of_frequently_le ?_ (by isBoundedDefault)
      rw [Filter.frequently_atTop]
      intro N
      obtain ⟨i, hiN, hi⟩ := h r hr_pos N
      exact ⟨i, hiN, by exact_mod_cast hi.le⟩
  · intro hlim ε hε N
    have hlt : Filter.liminf (fun i : ℕ ↦ (upperDist hn (f^[i] ∘ x) : EReal)) Filter.atTop <
        (ε : EReal) := by
      rw [hlim]
      exact_mod_cast hε
    have hfreq := Filter.frequently_lt_of_liminf_lt (by isBoundedDefault) hlt
    obtain ⟨i, hiN, hi⟩ := Filter.frequently_atTop.mp hfreq N
    exact ⟨i, hiN, by exact_mod_cast hi⟩

/-- On a bounded (in particular compact) pseudometric space, `IsProximalTuple f x` agrees with the
real-valued `Filter.liminf` condition $\liminf_{i \to \infty} \overline{d}_X(f^i \circ x) = 0$. -/
theorem isProximalTuple_iff_liminf_real [BoundedSpace X] {f : X → X} {n : ℕ} (hn : 2 ≤ n)
    {x : Fin n → X} :
    IsProximalTuple f x ↔
      Filter.liminf (fun i : ℕ ↦ upperDist hn (f^[i] ∘ x)) Filter.atTop = 0 := by
  rw [isProximalTuple_iff_upperDist hn]
  obtain ⟨B, hB⟩ := (Metric.boundedSpace_iff.mp (inferInstance : BoundedSpace X))
  have hleB : ∀ i : ℕ, upperDist hn (f^[i] ∘ x) ≤ max B 0 := fun i ↦
    upperDist_le_iff.mpr fun j k _ ↦ (hB _ _).trans (le_max_left _ _)
  have hcobdd : Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop
      (fun i : ℕ ↦ upperDist hn (f^[i] ∘ x)) :=
    Filter.isCoboundedUnder_ge_of_le Filter.atTop hleB
  have hbdd : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop
      (fun i : ℕ ↦ upperDist hn (f^[i] ∘ x)) :=
    Filter.isBoundedUnder_of ⟨0, fun i ↦ upperDist_nonneg hn _⟩
  have hnonneg : 0 ≤ Filter.liminf (fun i : ℕ ↦ upperDist hn (f^[i] ∘ x)) Filter.atTop :=
    Filter.le_liminf_of_le hcobdd (Filter.Eventually.of_forall fun i ↦ upperDist_nonneg hn _)
  constructor
  · intro h
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) hnonneg
    rw [zero_add]
    refine Filter.liminf_le_of_frequently_le ?_ hbdd
    rw [Filter.frequently_atTop]
    intro N
    obtain ⟨i, hiN, hi⟩ := h ε hε N
    exact ⟨i, hiN, hi.le⟩
  · intro hlim ε hε N
    have hfreq := Filter.frequently_lt_of_liminf_lt hcobdd (hlim.symm ▸ hε)
    exact Filter.frequently_atTop.mp hfreq N

/-- A finite tuple `x : Fin n → X` is **distributionally proximal** for `f : X → X` if `2 ≤ n`
and for every `ε > 0`, the hitting set
$\{i \in \mathbb{N} \mid \overline{d}_X(f^i \circ x) < \varepsilon\}$ has upper natural density $1$.
-/
def IsDistProximalTuple (f : X → X) {n : ℕ} (x : Fin n → X) : Prop :=
  2 ≤ n ∧ ∀ ε > 0,
    upperNaturalDensity
      {i : ℕ | ∀ j k : Fin n, j < k → dist (f^[i] (x j)) (f^[i] (x k)) < ε} = 1

lemma isDistProximalTuple_def (f : X → X) {n : ℕ} (x : Fin n → X) :
    IsDistProximalTuple f x =
      (2 ≤ n ∧ ∀ ε > 0,
        upperNaturalDensity
          {i : ℕ | ∀ j k : Fin n, j < k → dist (f^[i] (x j)) (f^[i] (x k)) < ε} = 1) :=
  rfl

lemma isDistProximalTuple_iff {f : X → X} {n : ℕ} {x : Fin n → X} :
    IsDistProximalTuple f x ↔
      2 ≤ n ∧ ∀ ε > 0,
        upperNaturalDensity
          {i : ℕ | ∀ j k : Fin n, j < k → dist (f^[i] (x j)) (f^[i] (x k)) < ε} = 1 :=
  Iff.rfl

theorem isDistProximalTuple_iff_upperDist {f : X → X} {n : ℕ} (hn : 2 ≤ n) {x : Fin n → X} :
    IsDistProximalTuple f x ↔
      ∀ ε > 0, upperNaturalDensity {i : ℕ | upperDist hn (f^[i] ∘ x) < ε} = 1 := by
  simp only [isDistProximalTuple_iff, hn, true_and, upperDist_lt_iff, comp_apply]

theorem isDistProximalTuple_iff_limsup_prefixCard {f : X → X} {n : ℕ} (hn : 2 ≤ n)
    {x : Fin n → X} :
    IsDistProximalTuple f x ↔
      ∀ ε > 0,
        Filter.limsup
          (fun i : ℕ ↦ (prefixCard {i' : ℕ | upperDist hn (f^[i'] ∘ x) < ε} i : ℝ) / (i : ℝ))
          Filter.atTop = 1 := by
  rw [isDistProximalTuple_iff_upperDist hn]
  refine forall₂_congr fun ε _ ↦ ?_
  rw [← upperNaturalDensity_eq_limsup_prefixCard]

/-- Every distributionally proximal tuple is proximal. -/
lemma IsDistProximalTuple.isProximalTuple {f : X → X} {n : ℕ} {x : Fin n → X}
    (hx : IsDistProximalTuple f x) : IsProximalTuple f x := by
  refine ⟨hx.1, fun ε hε N ↦ ?_⟩
  have hpos : 0 < upperNaturalDensity
      {i : ℕ | ∀ j k : Fin n, j < k → dist (f^[i] (x j)) (f^[i] (x k)) < ε} := by
    rw [hx.2 ε hε]
    norm_num
  obtain ⟨i, hi_mem, hiN⟩ := (infinite_of_upperNaturalDensity_pos hpos).exists_gt N
  exact ⟨i, hiN.le, hi_mem⟩

/-- A finite tuple `x : Fin n → X` is **separated** for `f : X → X` if `2 ≤ n` and
$\limsup_{i \to \infty} \underline{d}_X(f^i \circ x) > 0$. -/
def IsSeparatedTuple (f : X → X) {n : ℕ} (x : Fin n → X) : Prop :=
  2 ≤ n ∧ ∃ ε > 0, ∀ N : ℕ, ∃ i ≥ N, ∀ j k : Fin n, j < k → ε ≤ dist (f^[i] (x j)) (f^[i] (x k))

lemma isSeparatedTuple_def (f : X → X) {n : ℕ} (x : Fin n → X) :
    IsSeparatedTuple f x =
      (2 ≤ n ∧ ∃ ε > 0, ∀ N : ℕ, ∃ i ≥ N,
        ∀ j k : Fin n, j < k → ε ≤ dist (f^[i] (x j)) (f^[i] (x k))) :=
  rfl

lemma isSeparatedTuple_iff {f : X → X} {n : ℕ} {x : Fin n → X} :
    IsSeparatedTuple f x ↔
      2 ≤ n ∧ ∃ ε > 0, ∀ N : ℕ, ∃ i ≥ N,
        ∀ j k : Fin n, j < k → ε ≤ dist (f^[i] (x j)) (f^[i] (x k)) :=
  Iff.rfl

lemma isSeparatedTuple_iff_lowerDist {f : X → X} {n : ℕ} (hn : 2 ≤ n) {x : Fin n → X} :
    IsSeparatedTuple f x ↔ ∃ ε > 0, ∀ N : ℕ, ∃ i ≥ N, ε ≤ lowerDist hn (f^[i] ∘ x) := by
  simp only [isSeparatedTuple_iff, hn, true_and, le_lowerDist_iff, comp_apply]

/-- Unbounded-safe `EReal` `limsup` characterization of `IsSeparatedTuple`: even when `X` is
unbounded, `IsSeparatedTuple f x` holds iff
$0 < \limsup_{i \to \infty} \underline{d}_X(f^i \circ x)$ in `EReal`. -/
theorem isSeparatedTuple_iff_limsup_ereal {f : X → X} {n : ℕ} (hn : 2 ≤ n) {x : Fin n → X} :
    IsSeparatedTuple f x ↔
      (0 : EReal) <
        Filter.limsup (fun i : ℕ ↦ (lowerDist hn (f^[i] ∘ x) : EReal)) Filter.atTop := by
  rw [isSeparatedTuple_iff_lowerDist hn]
  constructor
  · rintro ⟨ε, hε, hfreq⟩
    have hle : (ε : EReal) ≤
        Filter.limsup (fun i : ℕ ↦ (lowerDist hn (f^[i] ∘ x) : EReal)) Filter.atTop := by
      refine Filter.le_limsup_of_frequently_le ?_ (by isBoundedDefault)
      rw [Filter.frequently_atTop]
      intro N
      obtain ⟨i, hiN, hi⟩ := hfreq N
      exact ⟨i, hiN, by exact_mod_cast hi⟩
    exact lt_of_lt_of_le (by exact_mod_cast hε) hle
  · intro hpos
    have hlt : ∃ ε : ℝ, 0 < ε ∧
        (ε : EReal) <
          Filter.limsup (fun i : ℕ ↦ (lowerDist hn (f^[i] ∘ x) : EReal)) Filter.atTop := by
      let L := Filter.limsup (fun i : ℕ ↦ (lowerDist hn (f^[i] ∘ x) : EReal)) Filter.atTop
      rcases eq_or_ne L ⊤ with htop | hntop
      · exact ⟨1, zero_lt_one, by change (1 : EReal) < L; rw [htop]; exact EReal.coe_lt_top 1⟩
      · have hnbot : L ≠ ⊥ := (lt_of_le_of_lt bot_le hpos).ne'
        have hcoe : (L.toReal : EReal) = L := EReal.coe_toReal hntop hnbot
        have hLpos : 0 < L.toReal := by
          rw [← EReal.coe_lt_coe_iff, hcoe]
          exact hpos
        exact ⟨L.toReal / 2, half_pos hLpos, by
          change ((L.toReal / 2 : ℝ) : EReal) < L
          rw [← hcoe]
          exact EReal.coe_lt_coe_iff.mpr (half_lt_self hLpos)⟩
    obtain ⟨ε, hε, hεlt⟩ := hlt
    refine ⟨ε, hε, fun N ↦ ?_⟩
    have hfreq := Filter.frequently_lt_of_lt_limsup (by isBoundedDefault) hεlt
    obtain ⟨i, hiN, hi⟩ := Filter.frequently_atTop.mp hfreq N
    exact ⟨i, hiN, by exact_mod_cast hi.le⟩

/-- On a bounded (in particular compact) pseudometric space, `IsSeparatedTuple f x` agrees with the
real-valued `Filter.liminf` condition $0 < \limsup_{i \to \infty} \underline{d}_X(f^i \circ x)$. -/
theorem isSeparatedTuple_iff_limsup_real [BoundedSpace X] {f : X → X} {n : ℕ} (hn : 2 ≤ n)
    {x : Fin n → X} :
    IsSeparatedTuple f x ↔
      0 < Filter.limsup (fun i : ℕ ↦ lowerDist hn (f^[i] ∘ x)) Filter.atTop := by
  rw [isSeparatedTuple_iff_lowerDist hn]
  obtain ⟨B, hB⟩ := (Metric.boundedSpace_iff.mp (inferInstance : BoundedSpace X))
  have hbdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun i : ℕ ↦ lowerDist hn (f^[i] ∘ x)) :=
    Filter.isBoundedUnder_of ⟨max B 0, fun i ↦
      (lowerDist_le_upperDist hn _).trans <|
        upperDist_le_iff.mpr fun j k _ ↦ (hB _ _).trans (le_max_left _ _)⟩
  constructor
  · rintro ⟨ε, hε, hfreq⟩
    have hle : ε ≤ Filter.limsup (fun i : ℕ ↦ lowerDist hn (f^[i] ∘ x)) Filter.atTop := by
      refine Filter.le_limsup_of_frequently_le ?_ hbdd
      exact Filter.frequently_atTop.mpr hfreq
    exact hε.trans_le hle
  · intro hpos
    refine ⟨Filter.limsup (fun i : ℕ ↦ lowerDist hn (f^[i] ∘ x)) Filter.atTop / 2,
      half_pos hpos, fun N ↦ ?_⟩
    have hfreq := Filter.frequently_lt_of_lt_limsup
      (Filter.isCoboundedUnder_le_of_le Filter.atTop fun i ↦ lowerDist_nonneg hn _)
      (half_lt_self hpos)
    obtain ⟨i, hiN, hi⟩ := Filter.frequently_atTop.mp hfreq N
    exact ⟨i, hiN, hi.le⟩

/-- A finite tuple `x : Fin n → X` is **distributionally separated** for `f : X → X` if `2 ≤ n`
and there exists `ε > 0` such that
$\liminf_{i \to \infty} |\{i' < i \mid \underline{d}_X(f^{i'} \circ x) < \varepsilon\}| / i = 0$. -/
def IsDistSeparatedTuple (f : X → X) {n : ℕ} (x : Fin n → X) : Prop :=
  2 ≤ n ∧ ∃ ε > 0,
    Filter.liminf
      (fun i : ℕ ↦
        (prefixCard
          {i' : ℕ | ∃ j k : Fin n, j < k ∧ dist (f^[i'] (x j)) (f^[i'] (x k)) < ε} i : ℝ) /
          (i : ℝ))
      Filter.atTop = 0

lemma isDistSeparatedTuple_def (f : X → X) {n : ℕ} (x : Fin n → X) :
    IsDistSeparatedTuple f x =
      (2 ≤ n ∧ ∃ ε > 0,
        Filter.liminf
          (fun i : ℕ ↦
            (prefixCard
              {i' : ℕ | ∃ j k : Fin n, j < k ∧ dist (f^[i'] (x j)) (f^[i'] (x k)) < ε} i : ℝ) /
              (i : ℝ))
          Filter.atTop = 0) :=
  rfl

lemma isDistSeparatedTuple_iff {f : X → X} {n : ℕ} {x : Fin n → X} :
    IsDistSeparatedTuple f x ↔
      2 ≤ n ∧ ∃ ε > 0,
        Filter.liminf
          (fun i : ℕ ↦
            (prefixCard
              {i' : ℕ | ∃ j k : Fin n, j < k ∧ dist (f^[i'] (x j)) (f^[i'] (x k)) < ε} i : ℝ) /
              (i : ℝ))
          Filter.atTop = 0 :=
  Iff.rfl

theorem isDistSeparatedTuple_iff_lowerDist {f : X → X} {n : ℕ} (hn : 2 ≤ n) {x : Fin n → X} :
    IsDistSeparatedTuple f x ↔
      ∃ ε > 0,
        Filter.liminf
          (fun i : ℕ ↦ (prefixCard {i' : ℕ | lowerDist hn (f^[i'] ∘ x) < ε} i : ℝ) / (i : ℝ))
          Filter.atTop = 0 := by
  simp only [isDistSeparatedTuple_iff, hn, true_and, lowerDist_lt_iff, comp_apply]

theorem isDistSeparatedTuple_iff_upperNaturalDensity {f : X → X} {n : ℕ} (hn : 2 ≤ n)
    {x : Fin n → X} :
    IsDistSeparatedTuple f x ↔
      ∃ ε > 0, upperNaturalDensity {i' : ℕ | ε ≤ lowerDist hn (f^[i'] ∘ x)} = 1 := by
  rw [isDistSeparatedTuple_iff_lowerDist hn]
  refine exists_congr fun ε ↦ and_congr_right fun _ ↦ ?_
  let A : Set ℕ := {i' : ℕ | lowerDist hn (f^[i'] ∘ x) < ε}
  have hAc : Aᶜ = {i' : ℕ | ε ≤ lowerDist hn (f^[i'] ∘ x)} := by
    ext i'
    simp [A]
  rw [← hAc, upperNaturalDensity_eq_limsup_prefixCard]
  have hlim_rel :
      Filter.limsup (fun i : ℕ ↦ (prefixCard Aᶜ i : ℝ) / (i : ℝ)) Filter.atTop =
        1 - Filter.liminf (fun i : ℕ ↦ (prefixCard A i : ℝ) / (i : ℝ)) Filter.atTop := by
    have hev : (fun i : ℕ ↦ (prefixCard Aᶜ i : ℝ) / (i : ℝ)) =ᶠ[Filter.atTop]
        (fun i : ℕ ↦ 1 - (prefixCard A i : ℝ) / (i : ℝ)) := by
      refine (Filter.eventually_ge_atTop 1).mono fun i hi ↦ ?_
      have hi_pos : (0 : ℝ) < i := Nat.cast_pos.mpr hi
      have hsum : (prefixCard A i : ℝ) + (prefixCard Aᶜ i : ℝ) = i := by
        exact_mod_cast prefixCard_add_prefixCard_compl A i
      rw [eq_sub_iff_add_eq', ← add_div, hsum, div_self hi_pos.ne']
    rw [Filter.limsup_congr hev]
    exact limsup_const_sub Filter.atTop
      (fun i : ℕ ↦ (prefixCard A i : ℝ) / (i : ℝ)) (1 : ℝ)
      (isCoboundedUnder_ge_prefixCard_div_comp A id)
      (isBoundedUnder_ge_prefixCard_div_comp A id)
  rw [hlim_rel]
  constructor
  · intro h; rw [h, sub_zero]
  · intro h; linarith

/-- Every distributionally separated tuple is separated. -/
lemma IsDistSeparatedTuple.isSeparatedTuple {f : X → X} {n : ℕ} {x : Fin n → X}
    (hx : IsDistSeparatedTuple f x) : IsSeparatedTuple f x := by
  have hn : 2 ≤ n := hx.1
  obtain ⟨ε, hε, hdens⟩ := (isDistSeparatedTuple_iff_upperNaturalDensity hn).mp hx
  have hpos : 0 < upperNaturalDensity {i' : ℕ | ε ≤ lowerDist hn (f^[i'] ∘ x)} := by
    rw [hdens]; norm_num
  refine (isSeparatedTuple_iff_lowerDist hn).mpr ⟨ε, hε, fun N ↦ ?_⟩
  obtain ⟨i, hi_mem, hiN⟩ := (infinite_of_upperNaturalDensity_pos hpos).exists_gt N
  exact ⟨i, hiN.le, hi_mem⟩

/-- A finite tuple `x : Fin n → X` is **scrambled** (Li–Yorke scrambled) for `f : X → X` if it is
both proximal and separated for `f`. -/
def IsScrambledTuple (f : X → X) {n : ℕ} (x : Fin n → X) : Prop :=
  IsProximalTuple f x ∧ IsSeparatedTuple f x

lemma isScrambledTuple_def (f : X → X) {n : ℕ} (x : Fin n → X) :
    IsScrambledTuple f x = (IsProximalTuple f x ∧ IsSeparatedTuple f x) := rfl

lemma isScrambledTuple_iff {f : X → X} {n : ℕ} {x : Fin n → X} :
    IsScrambledTuple f x ↔ IsProximalTuple f x ∧ IsSeparatedTuple f x := Iff.rfl

/-- A finite tuple `x : Fin n → X` is **distributionally scrambled** for `f : X → X` if it is both
distributionally proximal and distributionally separated for `f`. -/
def IsDistScrambledTuple (f : X → X) {n : ℕ} (x : Fin n → X) : Prop :=
  IsDistProximalTuple f x ∧ IsDistSeparatedTuple f x

lemma isDistScrambledTuple_def (f : X → X) {n : ℕ} (x : Fin n → X) :
    IsDistScrambledTuple f x = (IsDistProximalTuple f x ∧ IsDistSeparatedTuple f x) := rfl

lemma isDistScrambledTuple_iff {f : X → X} {n : ℕ} {x : Fin n → X} :
    IsDistScrambledTuple f x ↔ IsDistProximalTuple f x ∧ IsDistSeparatedTuple f x := Iff.rfl

/-- Every distributionally scrambled tuple is scrambled. -/
lemma IsDistScrambledTuple.isScrambledTuple {f : X → X} {n : ℕ} {x : Fin n → X}
    (hx : IsDistScrambledTuple f x) : IsScrambledTuple f x :=
  ⟨hx.1.isProximalTuple, hx.2.isSeparatedTuple⟩

section SubtupleAndPermutation

lemma IsProximalTuple.comp_injective {f : X → X} {m n : ℕ} (hm : 2 ≤ m) {x : Fin n → X}
    (hx : IsProximalTuple f x) {ι : Fin m → Fin n} (hι : Injective ι) :
    IsProximalTuple f (x ∘ ι) := by
  have hn : 2 ≤ n := hx.1
  rw [isProximalTuple_iff_upperDist hm]
  intro ε hε N
  obtain ⟨i, hiN, hi⟩ := (isProximalTuple_iff_upperDist hn).mp hx ε hε N
  have hle : upperDist hm (f^[i] ∘ (x ∘ ι)) ≤ upperDist hn (f^[i] ∘ x) :=
    upperDist_comp_injective_le hm hn hι (f^[i] ∘ x)
  exact ⟨i, hiN, hle.trans_lt hi⟩

lemma IsDistProximalTuple.comp_injective {f : X → X} {m n : ℕ} (hm : 2 ≤ m) {x : Fin n → X}
    (hx : IsDistProximalTuple f x) {ι : Fin m → Fin n} (hι : Injective ι) :
    IsDistProximalTuple f (x ∘ ι) := by
  have hn : 2 ≤ n := hx.1
  rw [isDistProximalTuple_iff_upperDist hm]
  intro ε hε
  refine le_antisymm (upperNaturalDensity_le_one _) ?_
  rw [← (isDistProximalTuple_iff_upperDist hn).mp hx ε hε]
  refine upperNaturalDensity_mono fun i hi ↦ ?_
  exact (upperDist_comp_injective_le hm hn hι (f^[i] ∘ x)).trans_lt hi

lemma IsSeparatedTuple.comp_injective {f : X → X} {m n : ℕ} (hm : 2 ≤ m) {x : Fin n → X}
    (hx : IsSeparatedTuple f x) {ι : Fin m → Fin n} (hι : Injective ι) :
    IsSeparatedTuple f (x ∘ ι) := by
  have hn : 2 ≤ n := hx.1
  obtain ⟨ε, hε, hfreq⟩ := (isSeparatedTuple_iff_lowerDist hn).mp hx
  refine (isSeparatedTuple_iff_lowerDist hm).mpr ⟨ε, hε, fun N ↦ ?_⟩
  obtain ⟨i, hiN, hi⟩ := hfreq N
  exact ⟨i, hiN, hi.trans (lowerDist_le_comp_injective hm hn hι (f^[i] ∘ x))⟩

lemma IsDistSeparatedTuple.comp_injective {f : X → X} {m n : ℕ} (hm : 2 ≤ m) {x : Fin n → X}
    (hx : IsDistSeparatedTuple f x) {ι : Fin m → Fin n} (hι : Injective ι) :
    IsDistSeparatedTuple f (x ∘ ι) := by
  have hn : 2 ≤ n := hx.1
  obtain ⟨ε, hε, hdens⟩ := (isDistSeparatedTuple_iff_upperNaturalDensity hn).mp hx
  refine (isDistSeparatedTuple_iff_upperNaturalDensity hm).mpr ⟨ε, hε, ?_⟩
  refine le_antisymm (upperNaturalDensity_le_one _) ?_
  rw [← hdens]
  refine upperNaturalDensity_mono fun i hi ↦ ?_
  exact hi.trans (lowerDist_le_comp_injective hm hn hι (f^[i] ∘ x))

lemma IsScrambledTuple.comp_injective {f : X → X} {m n : ℕ} (hm : 2 ≤ m) {x : Fin n → X}
    (hx : IsScrambledTuple f x) {ι : Fin m → Fin n} (hι : Injective ι) :
    IsScrambledTuple f (x ∘ ι) :=
  ⟨hx.1.comp_injective hm hι, hx.2.comp_injective hm hι⟩

lemma IsDistScrambledTuple.comp_injective {f : X → X} {m n : ℕ} (hm : 2 ≤ m) {x : Fin n → X}
    (hx : IsDistScrambledTuple f x) {ι : Fin m → Fin n} (hι : Injective ι) :
    IsDistScrambledTuple f (x ∘ ι) :=
  ⟨hx.1.comp_injective hm hι, hx.2.comp_injective hm hι⟩

@[simp]
lemma isProximalTuple_comp_perm_iff {f : X → X} {n : ℕ} (x : Fin n → X)
    (σ : Equiv.Perm (Fin n)) : IsProximalTuple f (x ∘ σ) ↔ IsProximalTuple f x :=
  ⟨fun h ↦ by simpa [Function.comp_assoc] using h.comp_injective h.1 σ.symm.injective,
    fun h ↦ h.comp_injective h.1 σ.injective⟩

@[simp]
lemma isDistProximalTuple_comp_perm_iff {f : X → X} {n : ℕ} (x : Fin n → X)
    (σ : Equiv.Perm (Fin n)) : IsDistProximalTuple f (x ∘ σ) ↔ IsDistProximalTuple f x :=
  ⟨fun h ↦ by simpa [Function.comp_assoc] using h.comp_injective h.1 σ.symm.injective,
    fun h ↦ h.comp_injective h.1 σ.injective⟩

@[simp]
lemma isSeparatedTuple_comp_perm_iff {f : X → X} {n : ℕ} (x : Fin n → X)
    (σ : Equiv.Perm (Fin n)) : IsSeparatedTuple f (x ∘ σ) ↔ IsSeparatedTuple f x :=
  ⟨fun h ↦ by simpa [Function.comp_assoc] using h.comp_injective h.1 σ.symm.injective,
    fun h ↦ h.comp_injective h.1 σ.injective⟩

@[simp]
lemma isDistSeparatedTuple_comp_perm_iff {f : X → X} {n : ℕ} (x : Fin n → X)
    (σ : Equiv.Perm (Fin n)) : IsDistSeparatedTuple f (x ∘ σ) ↔ IsDistSeparatedTuple f x :=
  ⟨fun h ↦ by simpa [Function.comp_assoc] using h.comp_injective h.1 σ.symm.injective,
    fun h ↦ h.comp_injective h.1 σ.injective⟩

@[simp]
lemma isScrambledTuple_comp_perm_iff {f : X → X} {n : ℕ} (x : Fin n → X)
    (σ : Equiv.Perm (Fin n)) : IsScrambledTuple f (x ∘ σ) ↔ IsScrambledTuple f x := by
  simp only [isScrambledTuple_iff, isProximalTuple_comp_perm_iff, isSeparatedTuple_comp_perm_iff]

@[simp]
lemma isDistScrambledTuple_comp_perm_iff {f : X → X} {n : ℕ} (x : Fin n → X)
    (σ : Equiv.Perm (Fin n)) : IsDistScrambledTuple f (x ∘ σ) ↔ IsDistScrambledTuple f x := by
  simp only [isDistScrambledTuple_iff, isDistProximalTuple_comp_perm_iff,
    isDistSeparatedTuple_comp_perm_iff]

end SubtupleAndPermutation

section ZPowShiftInvariance

omit [PseudoMetricSpace X] in
private lemma equiv_perm_iterate_zpow_add {T : Equiv.Perm X} (m : ℕ) (k : ℤ) (a : X) :
    (⇑T)^[m] ((T ^ k) a) = (T ^ ((m : ℤ) + k)) a := by
  have h1 : (⇑T)^[m] ((T ^ k) a) = ((T ^ (m : ℤ)) ((T ^ k) a)) := by
    rw [zpow_natCast, Equiv.Perm.coe_pow]
  rw [h1, ← Equiv.Perm.mul_apply, ← zpow_add]

omit [PseudoMetricSpace X] in
private lemma upperNaturalDensity_shift_eq {A B : Set ℕ} (m : ℕ)
    (hshift : ∀ k : ℕ, k ∈ A ↔ k + m ∈ B) :
    upperNaturalDensity A = upperNaturalDensity B := by
  let B' : Set ℕ := (· + m) '' A
  have hB'_sub : B' ⊆ B := by
    rintro _ ⟨k, hk, rfl⟩
    exact (hshift k).mp hk
  have hB_sub : B ⊆ B' ∪ (Finset.range m : Set ℕ) := by
    intro r hr
    rcases lt_or_ge r m with hlt | hge
    · exact Or.inr (Finset.mem_coe.mpr (Finset.mem_range.mpr hlt))
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hge
      exact Or.inl ⟨k, (hshift k).mpr hr, rfl⟩
  have hB_eq : upperNaturalDensity B = upperNaturalDensity B' := by
    refine le_antisymm ?_ (upperNaturalDensity_mono hB'_sub)
    calc upperNaturalDensity B
        ≤ upperNaturalDensity (B' ∪ (Finset.range m : Set ℕ)) :=
          upperNaturalDensity_mono hB_sub
      _ = upperNaturalDensity B' :=
          upperNaturalDensity_union_finite B' (Finset.finite_toSet _)
  have hcard : ∀ n : ℕ, prefixCard B' (n + m) = prefixCard A n := by
    intro n
    have hinj : Injective (· + m : ℕ → ℕ) := fun a b h ↦ Nat.add_right_cancel h
    have himg : (· + m) '' (A ∩ Set.Iio n) = B' ∩ Set.Iio (n + m) := by
      ext r
      simp only [B', mem_image, mem_inter_iff, mem_Iio]
      constructor
      · rintro ⟨k, ⟨hk, hkn⟩, rfl⟩
        exact ⟨⟨k, hk, rfl⟩, by omega⟩
      · rintro ⟨⟨k, hk, rfl⟩, hkm⟩
        exact ⟨k, ⟨hk, by omega⟩, rfl⟩
    rw [prefixCard_def, prefixCard_def, ← himg, Set.ncard_image_of_injective _ hinj]
  have hle₁ : upperNaturalDensity A ≤ upperNaturalDensity B' := by
    simpa only [one_mul] using le_upperNaturalDensity_of_eventually_le (c := (1 : ℝ))
      (err := fun n : ℕ ↦ (m : ℝ) / (n : ℝ))
      (tendsto_const_div_atTop_nhds_zero_nat (m : ℝ))
      ((Filter.eventually_ge_atTop 1).mono fun n hn ↦ by
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        have hm1 : prefixCard B' (n + m) ≤ prefixCard B' n + m := by
          have hsub : B' ∩ Set.Iio (n + m) ⊆ (B' ∩ Set.Iio n) ∪ Set.Ico n (n + m) := by
            intro r ⟨hrB, hrnm⟩
            rcases lt_or_ge r n with hrn | hrn
            · exact Or.inl ⟨hrB, hrn⟩
            · exact Or.inr ⟨hrn, hrnm⟩
          calc prefixCard B' (n + m)
              ≤ ((B' ∩ Set.Iio n) ∪ Set.Ico n (n + m)).ncard :=
                Set.ncard_le_ncard hsub
                  (((Set.finite_Iio n).subset Set.inter_subset_right).union (Set.finite_Ico n _))
            _ ≤ prefixCard B' n + (Set.Ico n (n + m)).ncard := Set.ncard_union_le _ _
            _ = prefixCard B' n + m := by
                rw [← Finset.coe_Ico, Set.ncard_coe_finset, Nat.card_Ico, Nat.add_sub_cancel_left]
        have hle_cnt : prefixCard A n ≤ prefixCard B' n + m := (hcard n).symm.trans_le hm1
        have hle_r : (prefixCard A n : ℝ) ≤ (prefixCard B' n : ℝ) + m := by exact_mod_cast hle_cnt
        rw [one_mul, ← sub_div]
        exact div_le_div_of_nonneg_right (sub_le_iff_le_add.mpr hle_r) hn_pos.le)
  have hle₂ : upperNaturalDensity B' ≤ upperNaturalDensity A := by
    simpa only [one_mul] using le_upperNaturalDensity_of_eventually_le (c := (1 : ℝ))
      (err := fun n : ℕ ↦ (m : ℝ) / (n : ℝ))
      (tendsto_const_div_atTop_nhds_zero_nat (m : ℝ))
      ((Filter.eventually_ge_atTop m).mono fun n hn ↦ by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
        have hle_cnt : prefixCard B' (k + m) ≤ prefixCard A (k + m) + m := by
          rw [hcard k]
          calc prefixCard A k ≤ prefixCard A (k + m) :=
                Set.ncard_le_ncard (Set.inter_subset_inter_right A (Set.Iio_subset_Iio (by omega)))
                  ((Set.finite_Iio (k + m)).subset Set.inter_subset_right)
            _ ≤ prefixCard A (k + m) + m := Nat.le_add_right _ _
        have hle_r : (prefixCard B' (k + m) : ℝ) ≤ (prefixCard A (k + m) : ℝ) + m := by
          exact_mod_cast hle_cnt
        rcases eq_or_ne (k + m) 0 with hkm | hkm
        · simp [hkm]
        · have hpos : (0 : ℝ) < (k + m : ℕ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hkm)
          rw [one_mul, ← sub_div]
          exact div_le_div_of_nonneg_right (sub_le_iff_le_add.mpr hle_r) hpos.le)
  rw [hB_eq]
  exact le_antisymm hle₁ hle₂

private lemma isProximalTuple_comp_zpow_iff_of_nat (T : Equiv.Perm X) {n : ℕ} (x : Fin n → X)
    (k : ℕ) : IsProximalTuple T ((T ^ (k : ℤ)) ∘ x) ↔ IsProximalTuple T x := by
  have heq : ∀ (m : ℕ) (a : X), (⇑T)^[m] ((T ^ (k : ℤ)) a) = (⇑T)^[m + k] a := fun m a ↦ by
    rw [equiv_perm_iterate_zpow_add, ← Nat.cast_add, zpow_natCast, Equiv.Perm.coe_pow]
  simp only [isProximalTuple_iff, comp_apply, heq]
  refine and_congr_right fun _ ↦ forall₂_congr fun ε _ ↦ ⟨fun h N ↦ ?_, fun h N ↦ ?_⟩
  · obtain ⟨i, hiN, hi⟩ := h N
    exact ⟨i + k, by omega, hi⟩
  · obtain ⟨i, hiN, hi⟩ := h (N + k)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : k ≤ i)
    exact ⟨m, by omega, hi⟩

private lemma isDistProximalTuple_comp_zpow_iff_of_nat (T : Equiv.Perm X) {n : ℕ} (x : Fin n → X)
    (k : ℕ) : IsDistProximalTuple T ((T ^ (k : ℤ)) ∘ x) ↔ IsDistProximalTuple T x := by
  have heq : ∀ (m : ℕ) (a : X), (⇑T)^[m] ((T ^ (k : ℤ)) a) = (⇑T)^[m + k] a := fun m a ↦ by
    rw [equiv_perm_iterate_zpow_add, ← Nat.cast_add, zpow_natCast, Equiv.Perm.coe_pow]
  simp only [isDistProximalTuple_iff, comp_apply, heq]
  refine and_congr_right fun _ ↦ forall₂_congr fun ε _ ↦ ?_
  have hshift := upperNaturalDensity_shift_eq
    (A := {i : ℕ | ∀ j l : Fin n, j < l → dist ((⇑T)^[i + k] (x j)) ((⇑T)^[i + k] (x l)) < ε})
    (B := {i : ℕ | ∀ j l : Fin n, j < l → dist ((⇑T)^[i] (x j)) ((⇑T)^[i] (x l)) < ε})
    k (fun _ ↦ Iff.rfl)
  rw [hshift]

private lemma isSeparatedTuple_comp_zpow_iff_of_nat (T : Equiv.Perm X) {n : ℕ} (x : Fin n → X)
    (k : ℕ) : IsSeparatedTuple T ((T ^ (k : ℤ)) ∘ x) ↔ IsSeparatedTuple T x := by
  have heq : ∀ (m : ℕ) (a : X), (⇑T)^[m] ((T ^ (k : ℤ)) a) = (⇑T)^[m + k] a := fun m a ↦ by
    rw [equiv_perm_iterate_zpow_add, ← Nat.cast_add, zpow_natCast, Equiv.Perm.coe_pow]
  simp only [isSeparatedTuple_iff, comp_apply, heq]
  refine and_congr_right fun _ ↦ exists_congr fun ε ↦ and_congr_right fun _ ↦ ⟨fun h N ↦ ?_,
    fun h N ↦ ?_⟩
  · obtain ⟨i, hiN, hi⟩ := h N
    exact ⟨i + k, by omega, hi⟩
  · obtain ⟨i, hiN, hi⟩ := h (N + k)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : k ≤ i)
    exact ⟨m, by omega, hi⟩

private lemma isDistSeparatedTuple_comp_zpow_iff_of_nat (T : Equiv.Perm X) {n : ℕ} (x : Fin n → X)
    (k : ℕ) : IsDistSeparatedTuple T ((T ^ (k : ℤ)) ∘ x) ↔ IsDistSeparatedTuple T x := by
  by_cases hn : 2 ≤ n
  · have heq : ∀ (m : ℕ) (a : X), (⇑T)^[m] ((T ^ (k : ℤ)) a) = (⇑T)^[m + k] a := fun m a ↦ by
      rw [equiv_perm_iterate_zpow_add, ← Nat.cast_add, zpow_natCast, Equiv.Perm.coe_pow]
    rw [isDistSeparatedTuple_iff_upperNaturalDensity hn,
      isDistSeparatedTuple_iff_upperNaturalDensity hn]
    refine exists_congr fun ε ↦ and_congr_right fun _ ↦ ?_
    have hshift : ∀ m : ℕ,
        m ∈ {i' : ℕ | ε ≤ lowerDist hn ((⇑T)^[i'] ∘ ((T ^ (k : ℤ)) ∘ x))} ↔
          m + k ∈ {i' : ℕ | ε ≤ lowerDist hn ((⇑T)^[i'] ∘ x)} := fun m ↦ by
      have hfn : ((⇑T)^[m] ∘ ((T ^ (k : ℤ)) ∘ x)) = ((⇑T)^[m + k] ∘ x) := by
        ext j
        exact heq m (x j)
      simp only [Set.mem_ofPred_eq, hfn]
    rw [upperNaturalDensity_shift_eq k hshift]
  · simp [IsDistSeparatedTuple, hn]

/-- Shifting a tuple along any integer power `T ^ i` (`i : ℤ`) of a bijection `T : Equiv.Perm X`
preserves `IsProximalTuple T` (without continuity assumptions on `T`). -/
@[simp]
theorem isProximalTuple_comp_zpow_iff (T : Equiv.Perm X) {n : ℕ} (x : Fin n → X) (i : ℤ) :
    IsProximalTuple T ((T ^ i) ∘ x) ↔ IsProximalTuple T x := by
  cases i with
  | ofNat k =>
    exact isProximalTuple_comp_zpow_iff_of_nat T x k
  | negSucc k =>
    have hinv : (T ^ ((k + 1 : ℕ) : ℤ)) ∘ ((T ^ Int.negSucc k) ∘ x) = x := by
      ext j
      simp only [comp_apply, ← Equiv.Perm.mul_apply, ← zpow_add]
      have hsum : ((k + 1 : ℕ) : ℤ) + Int.negSucc k = 0 := by omega
      rw [hsum, zpow_zero, Equiv.Perm.coe_one, id_eq]
    have h := isProximalTuple_comp_zpow_iff_of_nat T ((T ^ Int.negSucc k) ∘ x) (k + 1)
    rw [hinv] at h
    exact h.symm

/-- Shifting a tuple along any integer power `T ^ i` (`i : ℤ`) of a bijection `T : Equiv.Perm X`
preserves `IsDistProximalTuple T`. -/
@[simp]
theorem isDistProximalTuple_comp_zpow_iff (T : Equiv.Perm X) {n : ℕ} (x : Fin n → X) (i : ℤ) :
    IsDistProximalTuple T ((T ^ i) ∘ x) ↔ IsDistProximalTuple T x := by
  cases i with
  | ofNat k =>
    exact isDistProximalTuple_comp_zpow_iff_of_nat T x k
  | negSucc k =>
    have hinv : (T ^ ((k + 1 : ℕ) : ℤ)) ∘ ((T ^ Int.negSucc k) ∘ x) = x := by
      ext j
      simp only [comp_apply, ← Equiv.Perm.mul_apply, ← zpow_add]
      have hsum : ((k + 1 : ℕ) : ℤ) + Int.negSucc k = 0 := by omega
      rw [hsum, zpow_zero, Equiv.Perm.coe_one, id_eq]
    have h := isDistProximalTuple_comp_zpow_iff_of_nat T ((T ^ Int.negSucc k) ∘ x) (k + 1)
    rw [hinv] at h
    exact h.symm

/-- Shifting a tuple along any integer power `T ^ i` (`i : ℤ`) of a bijection `T : Equiv.Perm X`
preserves `IsSeparatedTuple T`. -/
@[simp]
theorem isSeparatedTuple_comp_zpow_iff (T : Equiv.Perm X) {n : ℕ} (x : Fin n → X) (i : ℤ) :
    IsSeparatedTuple T ((T ^ i) ∘ x) ↔ IsSeparatedTuple T x := by
  cases i with
  | ofNat k =>
    exact isSeparatedTuple_comp_zpow_iff_of_nat T x k
  | negSucc k =>
    have hinv : (T ^ ((k + 1 : ℕ) : ℤ)) ∘ ((T ^ Int.negSucc k) ∘ x) = x := by
      ext j
      simp only [comp_apply, ← Equiv.Perm.mul_apply, ← zpow_add]
      have hsum : ((k + 1 : ℕ) : ℤ) + Int.negSucc k = 0 := by omega
      rw [hsum, zpow_zero, Equiv.Perm.coe_one, id_eq]
    have h := isSeparatedTuple_comp_zpow_iff_of_nat T ((T ^ Int.negSucc k) ∘ x) (k + 1)
    rw [hinv] at h
    exact h.symm

/-- Shifting a tuple along any integer power `T ^ i` (`i : ℤ`) of a bijection `T : Equiv.Perm X`
preserves `IsDistSeparatedTuple T`. -/
@[simp]
theorem isDistSeparatedTuple_comp_zpow_iff (T : Equiv.Perm X) {n : ℕ} (x : Fin n → X) (i : ℤ) :
    IsDistSeparatedTuple T ((T ^ i) ∘ x) ↔ IsDistSeparatedTuple T x := by
  cases i with
  | ofNat k =>
    exact isDistSeparatedTuple_comp_zpow_iff_of_nat T x k
  | negSucc k =>
    have hinv : (T ^ ((k + 1 : ℕ) : ℤ)) ∘ ((T ^ Int.negSucc k) ∘ x) = x := by
      ext j
      simp only [comp_apply, ← Equiv.Perm.mul_apply, ← zpow_add]
      have hsum : ((k + 1 : ℕ) : ℤ) + Int.negSucc k = 0 := by omega
      rw [hsum, zpow_zero, Equiv.Perm.coe_one, id_eq]
    have h := isDistSeparatedTuple_comp_zpow_iff_of_nat T ((T ^ Int.negSucc k) ∘ x) (k + 1)
    rw [hinv] at h
    exact h.symm

/-- Shifting a tuple along any integer power `T ^ i` (`i : ℤ`) of a bijection `T : Equiv.Perm X`
preserves `IsScrambledTuple T`. -/
@[simp]
theorem isScrambledTuple_comp_zpow_iff (T : Equiv.Perm X) {n : ℕ} (x : Fin n → X) (i : ℤ) :
    IsScrambledTuple T ((T ^ i) ∘ x) ↔ IsScrambledTuple T x := by
  simp only [isScrambledTuple_iff, isProximalTuple_comp_zpow_iff, isSeparatedTuple_comp_zpow_iff]

/-- Shifting a tuple along any integer power `T ^ i` (`i : ℤ`) of a bijection `T : Equiv.Perm X`
preserves `IsDistScrambledTuple T`. -/
@[simp]
theorem isDistScrambledTuple_comp_zpow_iff (T : Equiv.Perm X) {n : ℕ} (x : Fin n → X) (i : ℤ) :
    IsDistScrambledTuple T ((T ^ i) ∘ x) ↔ IsDistScrambledTuple T x := by
  simp only [isDistScrambledTuple_iff, isDistProximalTuple_comp_zpow_iff,
    isDistSeparatedTuple_comp_zpow_iff]

end ZPowShiftInvariance

end ScrambledTuples

section ScrambledSetsAndConjugacy

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- A subset `S ⊆ X` is **$n$-scrambled** (Li–Yorke $n$-scrambled) for `f : X → X` if `2 ≤ n`
and every injective $n$-tuple in `S` is scrambled for `f`. -/
def IsNScrambledSet (f : X → X) (n : ℕ) (S : Set X) : Prop :=
  2 ≤ n ∧ ∀ x : Fin n → X, Injective x → Set.range x ⊆ S → IsScrambledTuple f x

lemma isNScrambledSet_def (f : X → X) (n : ℕ) (S : Set X) :
    IsNScrambledSet f n S =
      (2 ≤ n ∧ ∀ x : Fin n → X, Injective x → Set.range x ⊆ S → IsScrambledTuple f x) := rfl

lemma isNScrambledSet_iff {f : X → X} {n : ℕ} {S : Set X} :
    IsNScrambledSet f n S ↔
      2 ≤ n ∧ ∀ x : Fin n → X, Injective x → Set.range x ⊆ S → IsScrambledTuple f x := Iff.rfl

/-- A subset `S ⊆ X` is **distributionally $n$-scrambled** for `f : X → X` if `2 ≤ n` and every
injective $n$-tuple in `S` is distributionally scrambled for `f`. -/
def IsDistScrambledSet (f : X → X) (n : ℕ) (S : Set X) : Prop :=
  2 ≤ n ∧ ∀ x : Fin n → X, Injective x → Set.range x ⊆ S → IsDistScrambledTuple f x

lemma isDistScrambledSet_def (f : X → X) (n : ℕ) (S : Set X) :
    IsDistScrambledSet f n S =
      (2 ≤ n ∧ ∀ x : Fin n → X, Injective x → Set.range x ⊆ S → IsDistScrambledTuple f x) := rfl

lemma isDistScrambledSet_iff {f : X → X} {n : ℕ} {S : Set X} :
    IsDistScrambledSet f n S ↔
      2 ≤ n ∧ ∀ x : Fin n → X, Injective x → Set.range x ⊆ S → IsDistScrambledTuple f x :=
  Iff.rfl

/-- A subset `S ⊆ X` is **finitely scrambled** for `f : X → X` if it is $n$-scrambled for all
`n ≥ 2`. -/
def IsFinitelyScrambledSet (f : X → X) (S : Set X) : Prop :=
  ∀ n : ℕ, 2 ≤ n → IsNScrambledSet f n S

lemma isFinitelyScrambledSet_def (f : X → X) (S : Set X) :
    IsFinitelyScrambledSet f S = (∀ n : ℕ, 2 ≤ n → IsNScrambledSet f n S) := rfl

lemma isFinitelyScrambledSet_iff {f : X → X} {S : Set X} :
    IsFinitelyScrambledSet f S ↔ ∀ n : ℕ, 2 ≤ n → IsNScrambledSet f n S := Iff.rfl

/-- A subset `S ⊆ X` is **distributionally finitely scrambled** for `f : X → X` if it is
distributionally $n$-scrambled for all `n ≥ 2`. -/
def IsDistFinitelyScrambledSet (f : X → X) (S : Set X) : Prop :=
  ∀ n : ℕ, 2 ≤ n → IsDistScrambledSet f n S

lemma isDistFinitelyScrambledSet_def (f : X → X) (S : Set X) :
    IsDistFinitelyScrambledSet f S = (∀ n : ℕ, 2 ≤ n → IsDistScrambledSet f n S) := rfl

lemma isDistFinitelyScrambledSet_iff {f : X → X} {S : Set X} :
    IsDistFinitelyScrambledSet f S ↔ ∀ n : ℕ, 2 ≤ n → IsDistScrambledSet f n S := Iff.rfl

lemma IsDistScrambledSet.isNScrambledSet {f : X → X} {n : ℕ} {S : Set X}
    (hS : IsDistScrambledSet f n S) : IsNScrambledSet f n S :=
  ⟨hS.1, fun x hx hr ↦ (hS.2 x hx hr).isScrambledTuple⟩

lemma IsDistFinitelyScrambledSet.isFinitelyScrambledSet {f : X → X} {S : Set X}
    (hS : IsDistFinitelyScrambledSet f S) : IsFinitelyScrambledSet f S :=
  fun n hn ↦ (hS n hn).isNScrambledSet

lemma IsNScrambledSet.mono {f : X → X} {n : ℕ} {S₁ S₂ : Set X} (hS₂ : IsNScrambledSet f n S₂)
    (hsub : S₁ ⊆ S₂) : IsNScrambledSet f n S₁ :=
  ⟨hS₂.1, fun x hx hr ↦ hS₂.2 x hx (hr.trans hsub)⟩

lemma IsDistScrambledSet.mono {f : X → X} {n : ℕ} {S₁ S₂ : Set X}
    (hS₂ : IsDistScrambledSet f n S₂) (hsub : S₁ ⊆ S₂) : IsDistScrambledSet f n S₁ :=
  ⟨hS₂.1, fun x hx hr ↦ hS₂.2 x hx (hr.trans hsub)⟩

lemma IsFinitelyScrambledSet.mono {f : X → X} {S₁ S₂ : Set X}
    (hS₂ : IsFinitelyScrambledSet f S₂) (hsub : S₁ ⊆ S₂) : IsFinitelyScrambledSet f S₁ :=
  fun n hn ↦ (hS₂ n hn).mono hsub

lemma IsDistFinitelyScrambledSet.mono {f : X → X} {S₁ S₂ : Set X}
    (hS₂ : IsDistFinitelyScrambledSet f S₂) (hsub : S₁ ⊆ S₂) : IsDistFinitelyScrambledSet f S₁ :=
  fun n hn ↦ (hS₂ n hn).mono hsub

omit [PseudoMetricSpace X] in
private lemma exists_extend_injective_of_infinite {S : Set X} (hS : S.Infinite)
    {m n : ℕ} (hmn : m ≤ n) (x : Fin m → X) (hx : Injective x) (hr : Set.range x ⊆ S) :
    ∃ y : Fin n → X, Injective y ∧ Set.range y ⊆ S ∧ y ∘ Fin.castLE hmn = x := by
  classical
  obtain ⟨t, ht_sub, ht_card⟩ :=
    (hS.sdiff (Set.finite_range x)).exists_subset_card_eq (n - m)
  let e : Fin (n - m) ≃ t := (Fintype.equivFinOfCardEq (by simp [ht_card])).symm
  let k_equiv : Fin m ⊕ Fin (n - m) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hmn))
  let z : Fin m ⊕ Fin (n - m) → X := Sum.elim x (fun i ↦ (e i).1)
  have hz_inj : Injective z := by
    refine Injective.sumElim hx (Subtype.val_injective.comp e.injective) fun a b h ↦ ?_
    have hmem : x a ∈ S \ Set.range x := h ▸ ht_sub (e b).2
    exact False.elim (hmem.2 ⟨a, rfl⟩)
  let y : Fin n → X := z ∘ k_equiv.symm
  refine ⟨y, hz_inj.comp k_equiv.symm.injective, ?_, ?_⟩
  · intro w hw
    obtain ⟨j, rfl⟩ := hw
    change z (k_equiv.symm j) ∈ S
    rcases hk : k_equiv.symm j with a | b
    · exact hr ⟨a, rfl⟩
    · exact (ht_sub (e b).2).1
  · ext a
    have hinl : k_equiv.symm (Fin.castLE hmn a) = Sum.inl a := by
      rw [Equiv.symm_apply_eq]
      ext
      simp [k_equiv]
    simp [y, hinl, z]

/-- Arity monotonicity on infinite sets: if `S` is infinite and $n$-scrambled, then `S` is
$m$-scrambled for every `2 ≤ m ≤ n`. -/
theorem IsNScrambledSet.le {f : X → X} {S : Set X} (hSinf : S.Infinite) {m n : ℕ} (hm : 2 ≤ m)
    (hmn : m ≤ n) (hSn : IsNScrambledSet f n S) : IsNScrambledSet f m S := by
  refine ⟨hm, fun x hx hr ↦ ?_⟩
  obtain ⟨y, hy_inj, hy_sub, rfl⟩ := exists_extend_injective_of_infinite hSinf hmn x hx hr
  exact (hSn.2 y hy_inj hy_sub).comp_injective hm (Fin.castLE_injective hmn)

/-- Arity monotonicity on infinite sets: if `S` is infinite and distributionally $n$-scrambled,
then `S` is distributionally $m$-scrambled for every `2 ≤ m ≤ n`. -/
theorem IsDistScrambledSet.le {f : X → X} {S : Set X} (hSinf : S.Infinite) {m n : ℕ}
    (hm : 2 ≤ m) (hmn : m ≤ n) (hSn : IsDistScrambledSet f n S) :
    IsDistScrambledSet f m S := by
  refine ⟨hm, fun x hx hr ↦ ?_⟩
  obtain ⟨y, hy_inj, hy_sub, rfl⟩ := exists_extend_injective_of_infinite hSinf hmn x hx hr
  exact (hSn.2 y hy_inj hy_sub).comp_injective hm (Fin.castLE_injective hmn)

section Conjugacy

private lemma isProximalTuple_of_uniformContinuous {f : X → X} {g : Y → Y} {e : X → Y}
    (he : UniformContinuous e) (hconj : Semiconj e f g) {n : ℕ} {x : Fin n → X}
    (hx : IsProximalTuple f x) : IsProximalTuple g (e ∘ x) := by
  have hn : 2 ≤ n := hx.1
  rw [isProximalTuple_iff_upperDist hn]
  intro ε hε N
  obtain ⟨δ, hδ, hmap⟩ := Metric.uniformContinuous_iff.mp he ε hε
  obtain ⟨i, hiN, hi⟩ := (isProximalTuple_iff_upperDist hn).mp hx δ hδ N
  refine ⟨i, hiN, upperDist_lt_iff.mpr fun j k hjk ↦ ?_⟩
  simp only [comp_apply]
  rw [← hconj.iterate_right i (x j), ← hconj.iterate_right i (x k)]
  exact hmap (upperDist_lt_iff.mp hi j k hjk)

private lemma isDistProximalTuple_of_uniformContinuous {f : X → X} {g : Y → Y} {e : X → Y}
    (he : UniformContinuous e) (hconj : Semiconj e f g) {n : ℕ} {x : Fin n → X}
    (hx : IsDistProximalTuple f x) : IsDistProximalTuple g (e ∘ x) := by
  have hn : 2 ≤ n := hx.1
  rw [isDistProximalTuple_iff_upperDist hn]
  intro ε hε
  obtain ⟨δ, hδ, hmap⟩ := Metric.uniformContinuous_iff.mp he ε hε
  refine le_antisymm (upperNaturalDensity_le_one _) ?_
  rw [← (isDistProximalTuple_iff_upperDist hn).mp hx δ hδ]
  refine upperNaturalDensity_mono fun i hi ↦ upperDist_lt_iff.mpr fun j k hjk ↦ ?_
  simp only [comp_apply]
  rw [← hconj.iterate_right i (x j), ← hconj.iterate_right i (x k)]
  exact hmap (upperDist_lt_iff.mp hi j k hjk)

private lemma isSeparatedTuple_of_uniformContinuous_inv {f : X → X} {g : Y → Y} {e : X → Y}
    {e_inv : Y → X} (he_inv : UniformContinuous e_inv) (hleft : LeftInverse e_inv e)
    (hconj : Semiconj e f g) {n : ℕ} {x : Fin n → X} (hx : IsSeparatedTuple f x) :
    IsSeparatedTuple g (e ∘ x) := by
  have hn : 2 ≤ n := hx.1
  obtain ⟨ε, hε, hfreq⟩ := (isSeparatedTuple_iff_lowerDist hn).mp hx
  obtain ⟨δ, hδ, hmap⟩ := Metric.uniformContinuous_iff.mp he_inv ε hε
  refine (isSeparatedTuple_iff_lowerDist hn).mpr ⟨δ, hδ, fun N ↦ ?_⟩
  obtain ⟨i, hiN, hi⟩ := hfreq N
  refine ⟨i, hiN, le_lowerDist_iff.mpr fun j k hjk ↦ ?_⟩
  by_contra! hlt
  have hij : dist (e (f^[i] (x j))) (e (f^[i] (x k))) < δ := by
    simpa only [comp_apply, ← hconj.iterate_right i (x j), ← hconj.iterate_right i (x k)] using hlt
  have hbad := hmap hij
  rw [hleft, hleft] at hbad
  exact not_lt_of_ge (le_lowerDist_iff.mp hi j k hjk) hbad

private lemma isDistSeparatedTuple_of_uniformContinuous_inv {f : X → X} {g : Y → Y} {e : X → Y}
    {e_inv : Y → X} (he_inv : UniformContinuous e_inv) (hleft : LeftInverse e_inv e)
    (hconj : Semiconj e f g) {n : ℕ} {x : Fin n → X} (hx : IsDistSeparatedTuple f x) :
    IsDistSeparatedTuple g (e ∘ x) := by
  have hn : 2 ≤ n := hx.1
  obtain ⟨ε, hε, hdens⟩ := (isDistSeparatedTuple_iff_upperNaturalDensity hn).mp hx
  obtain ⟨δ, hδ, hmap⟩ := Metric.uniformContinuous_iff.mp he_inv ε hε
  refine (isDistSeparatedTuple_iff_upperNaturalDensity hn).mpr ⟨δ, hδ, ?_⟩
  refine le_antisymm (upperNaturalDensity_le_one _) ?_
  rw [← hdens]
  refine upperNaturalDensity_mono fun i hi ↦ le_lowerDist_iff.mpr fun j k hjk ↦ ?_
  by_contra! hlt
  have hij : dist (e (f^[i] (x j))) (e (f^[i] (x k))) < δ := by
    simpa only [comp_apply, ← hconj.iterate_right i (x j), ← hconj.iterate_right i (x k)] using hlt
  have hbad := hmap hij
  rw [hleft, hleft] at hbad
  exact not_lt_of_ge (le_lowerDist_iff.mp hi j k hjk) hbad

omit [PseudoMetricSpace X] [PseudoMetricSpace Y] in
private lemma semiconj_equiv_symm {e : X ≃ Y} {f : X → X} {g : Y → Y} (hconj : Semiconj e f g) :
    Semiconj e.symm g f := fun y ↦ by
  apply e.injective
  rw [e.apply_symm_apply, hconj (e.symm y), e.apply_symm_apply]

theorem isProximalTuple_iff_of_uniformContinuous (e : X ≃ Y) (he : UniformContinuous e)
    (he_inv : UniformContinuous e.symm) {f : X → X} {g : Y → Y} (hconj : Semiconj e f g)
    {n : ℕ} (x : Fin n → X) : IsProximalTuple g (e ∘ x) ↔ IsProximalTuple f x :=
  ⟨fun h ↦ by
    have h' := isProximalTuple_of_uniformContinuous he_inv (semiconj_equiv_symm hconj) h
    have hcomp : e.symm ∘ (e ∘ x) = x := funext fun j ↦ e.symm_apply_apply (x j)
    rwa [hcomp] at h',
    fun h ↦ isProximalTuple_of_uniformContinuous he hconj h⟩

theorem isDistProximalTuple_iff_of_uniformContinuous (e : X ≃ Y) (he : UniformContinuous e)
    (he_inv : UniformContinuous e.symm) {f : X → X} {g : Y → Y} (hconj : Semiconj e f g)
    {n : ℕ} (x : Fin n → X) : IsDistProximalTuple g (e ∘ x) ↔ IsDistProximalTuple f x :=
  ⟨fun h ↦ by
    have h' := isDistProximalTuple_of_uniformContinuous he_inv (semiconj_equiv_symm hconj) h
    have hcomp : e.symm ∘ (e ∘ x) = x := funext fun j ↦ e.symm_apply_apply (x j)
    rwa [hcomp] at h',
    fun h ↦ isDistProximalTuple_of_uniformContinuous he hconj h⟩

theorem isSeparatedTuple_iff_of_uniformContinuous (e : X ≃ Y) (he : UniformContinuous e)
    (he_inv : UniformContinuous e.symm) {f : X → X} {g : Y → Y} (hconj : Semiconj e f g)
    {n : ℕ} (x : Fin n → X) : IsSeparatedTuple g (e ∘ x) ↔ IsSeparatedTuple f x :=
  ⟨fun h ↦ by
    have h' :=
      isSeparatedTuple_of_uniformContinuous_inv he e.right_inv (semiconj_equiv_symm hconj) h
    have hcomp : e.invFun ∘ (e ∘ x) = x := funext fun j ↦ e.left_inv (x j)
    rwa [hcomp] at h',
    fun h ↦ isSeparatedTuple_of_uniformContinuous_inv he_inv e.left_inv hconj h⟩

theorem isDistSeparatedTuple_iff_of_uniformContinuous (e : X ≃ Y) (he : UniformContinuous e)
    (he_inv : UniformContinuous e.symm) {f : X → X} {g : Y → Y} (hconj : Semiconj e f g)
    {n : ℕ} (x : Fin n → X) : IsDistSeparatedTuple g (e ∘ x) ↔ IsDistSeparatedTuple f x :=
  ⟨fun h ↦ by
    have h' :=
      isDistSeparatedTuple_of_uniformContinuous_inv he e.right_inv (semiconj_equiv_symm hconj) h
    have hcomp : e.invFun ∘ (e ∘ x) = x := funext fun j ↦ e.left_inv (x j)
    rwa [hcomp] at h',
    fun h ↦ isDistSeparatedTuple_of_uniformContinuous_inv he_inv e.left_inv hconj h⟩

theorem isScrambledTuple_iff_of_uniformContinuous (e : X ≃ Y) (he : UniformContinuous e)
    (he_inv : UniformContinuous e.symm) {f : X → X} {g : Y → Y} (hconj : Semiconj e f g)
    {n : ℕ} (x : Fin n → X) : IsScrambledTuple g (e ∘ x) ↔ IsScrambledTuple f x := by
  simp only [isScrambledTuple_iff,
    isProximalTuple_iff_of_uniformContinuous e he he_inv hconj,
    isSeparatedTuple_iff_of_uniformContinuous e he he_inv hconj]

theorem isDistScrambledTuple_iff_of_uniformContinuous (e : X ≃ Y) (he : UniformContinuous e)
    (he_inv : UniformContinuous e.symm) {f : X → X} {g : Y → Y} (hconj : Semiconj e f g)
    {n : ℕ} (x : Fin n → X) : IsDistScrambledTuple g (e ∘ x) ↔ IsDistScrambledTuple f x := by
  simp only [isDistScrambledTuple_iff,
    isDistProximalTuple_iff_of_uniformContinuous e he he_inv hconj,
    isDistSeparatedTuple_iff_of_uniformContinuous e he he_inv hconj]

/-- Topological conjugacy on compact pseudometric spaces preserves `IsScrambledTuple`. -/
theorem isScrambledTuple_iff_of_homeomorph_compactSpace [CompactSpace X] (e : X ≃ₜ Y)
    {f : X → X} {g : Y → Y} (hconj : Semiconj e f g) {n : ℕ} (x : Fin n → X) :
    IsScrambledTuple g (e ∘ x) ↔ IsScrambledTuple f x :=
  have : CompactSpace Y := e.compactSpace
  isScrambledTuple_iff_of_uniformContinuous e.toEquiv
    (CompactSpace.uniformContinuous_of_continuous e.continuous)
    (CompactSpace.uniformContinuous_of_continuous e.symm.continuous) hconj x

/-- Topological conjugacy on compact pseudometric spaces preserves `IsDistScrambledTuple`. -/
theorem isDistScrambledTuple_iff_of_homeomorph_compactSpace [CompactSpace X] (e : X ≃ₜ Y)
    {f : X → X} {g : Y → Y} (hconj : Semiconj e f g) {n : ℕ} (x : Fin n → X) :
    IsDistScrambledTuple g (e ∘ x) ↔ IsDistScrambledTuple f x :=
  have : CompactSpace Y := e.compactSpace
  isDistScrambledTuple_iff_of_uniformContinuous e.toEquiv
    (CompactSpace.uniformContinuous_of_continuous e.continuous)
    (CompactSpace.uniformContinuous_of_continuous e.symm.continuous) hconj x

/-- Topological conjugacy on compact pseudometric spaces preserves `IsNScrambledSet`. -/
theorem isNScrambledSet_iff_of_homeomorph_compactSpace [CompactSpace X] (e : X ≃ₜ Y)
    {f : X → X} {g : Y → Y} (hconj : Semiconj e f g) (n : ℕ) (S : Set X) :
    IsNScrambledSet g n (e '' S) ↔ IsNScrambledSet f n S := by
  refine and_congr_right fun _ ↦ ⟨fun h x hx hr ↦ ?_, fun h y hy hr ↦ ?_⟩
  · have hrange : Set.range (e ∘ x) ⊆ e '' S := by
      rintro _ ⟨j, rfl⟩
      exact ⟨x j, hr ⟨j, rfl⟩, rfl⟩
    exact (isScrambledTuple_iff_of_homeomorph_compactSpace e hconj x).mp
      (h (e ∘ x) (e.injective.comp hx) hrange)
  · have hrange : Set.range (e.symm ∘ y) ⊆ S := by
      rintro _ ⟨j, rfl⟩
      obtain ⟨a, haS, hay⟩ := hr ⟨j, rfl⟩
      simpa only [comp_apply, ← hay, e.symm_apply_apply] using haS
    have hcomp : e ∘ (e.symm ∘ y) = y := by
      ext j
      exact e.apply_symm_apply (y j)
    rw [← hcomp]
    exact (isScrambledTuple_iff_of_homeomorph_compactSpace e hconj (e.symm ∘ y)).mpr
      (h (e.symm ∘ y) (e.symm.injective.comp hy) hrange)

/-- Topological conjugacy on compact pseudometric spaces preserves `IsDistScrambledSet`. -/
theorem isDistScrambledSet_iff_of_homeomorph_compactSpace [CompactSpace X] (e : X ≃ₜ Y)
    {f : X → X} {g : Y → Y} (hconj : Semiconj e f g) (n : ℕ) (S : Set X) :
    IsDistScrambledSet g n (e '' S) ↔ IsDistScrambledSet f n S := by
  refine and_congr_right fun _ ↦ ⟨fun h x hx hr ↦ ?_, fun h y hy hr ↦ ?_⟩
  · have hrange : Set.range (e ∘ x) ⊆ e '' S := by
      rintro _ ⟨j, rfl⟩
      exact ⟨x j, hr ⟨j, rfl⟩, rfl⟩
    exact (isDistScrambledTuple_iff_of_homeomorph_compactSpace e hconj x).mp
      (h (e ∘ x) (e.injective.comp hx) hrange)
  · have hrange : Set.range (e.symm ∘ y) ⊆ S := by
      rintro _ ⟨j, rfl⟩
      obtain ⟨a, haS, hay⟩ := hr ⟨j, rfl⟩
      simpa only [comp_apply, ← hay, e.symm_apply_apply] using haS
    have hcomp : e ∘ (e.symm ∘ y) = y := by
      ext j
      exact e.apply_symm_apply (y j)
    rw [← hcomp]
    exact (isDistScrambledTuple_iff_of_homeomorph_compactSpace e hconj (e.symm ∘ y)).mpr
      (h (e.symm ∘ y) (e.symm.injective.comp hy) hrange)

omit [PseudoMetricSpace X] [PseudoMetricSpace Y] in
private lemma uniformContinuous_id_of_compact_eq {Z : Type*} (m₁ m₂ : PseudoMetricSpace Z)
    (htop : m₁.toUniformSpace.toTopologicalSpace = m₂.toUniformSpace.toTopologicalSpace)
    (hc : @CompactSpace Z m₁.toUniformSpace.toTopologicalSpace) :
    @UniformContinuous Z Z m₁.toUniformSpace m₂.toUniformSpace id := by
  have hcont : @Continuous Z Z m₁.toUniformSpace.toTopologicalSpace
      m₂.toUniformSpace.toTopologicalSpace id := by
    rw [htop]
    exact @continuous_id Z m₂.toUniformSpace.toTopologicalSpace
  exact @CompactSpace.uniformContinuous_of_continuous Z Z m₁.toUniformSpace m₂.toUniformSpace hc id
    hcont

/-- Any two pseudometrics inducing the same compact topology on a type `Z` yield identical
scrambled tuples. -/
theorem isScrambledTuple_iff_of_compact_metric_eq {Z : Type*} (m₁ m₂ : PseudoMetricSpace Z)
    (htop : m₁.toUniformSpace.toTopologicalSpace = m₂.toUniformSpace.toTopologicalSpace)
    (hc : @CompactSpace Z m₁.toUniformSpace.toTopologicalSpace) (f : Z → Z) {n : ℕ}
    (x : Fin n → Z) :
    @IsScrambledTuple Z m₁ f n x ↔ @IsScrambledTuple Z m₂ f n x := by
  have hc2 : @CompactSpace Z m₂.toUniformSpace.toTopologicalSpace := htop ▸ hc
  exact (@isScrambledTuple_iff_of_uniformContinuous Z Z m₁ m₂ (Equiv.refl Z)
    (uniformContinuous_id_of_compact_eq m₁ m₂ htop hc)
    (uniformContinuous_id_of_compact_eq m₂ m₁ htop.symm hc2) f f (fun _ ↦ rfl) n x).symm

/-- Any two pseudometrics inducing the same compact topology on a type `Z` yield identical
distributionally scrambled tuples. -/
theorem isDistScrambledTuple_iff_of_compact_metric_eq {Z : Type*} (m₁ m₂ : PseudoMetricSpace Z)
    (htop : m₁.toUniformSpace.toTopologicalSpace = m₂.toUniformSpace.toTopologicalSpace)
    (hc : @CompactSpace Z m₁.toUniformSpace.toTopologicalSpace) (f : Z → Z) {n : ℕ}
    (x : Fin n → Z) :
    @IsDistScrambledTuple Z m₁ f n x ↔ @IsDistScrambledTuple Z m₂ f n x := by
  have hc2 : @CompactSpace Z m₂.toUniformSpace.toTopologicalSpace := htop ▸ hc
  exact (@isDistScrambledTuple_iff_of_uniformContinuous Z Z m₁ m₂ (Equiv.refl Z)
    (uniformContinuous_id_of_compact_eq m₁ m₂ htop hc)
    (uniformContinuous_id_of_compact_eq m₂ m₁ htop.symm hc2) f f (fun _ ↦ rfl) n x).symm

/-- Any two pseudometrics inducing the same compact topology on a type `Z` yield identical
separated tuples. -/
theorem isSeparatedTuple_iff_of_compact_metric_eq {Z : Type*} (m₁ m₂ : PseudoMetricSpace Z)
    (htop : m₁.toUniformSpace.toTopologicalSpace = m₂.toUniformSpace.toTopologicalSpace)
    (hc : @CompactSpace Z m₁.toUniformSpace.toTopologicalSpace) (f : Z → Z) {n : ℕ}
    (x : Fin n → Z) :
    @IsSeparatedTuple Z m₁ f n x ↔ @IsSeparatedTuple Z m₂ f n x := by
  have hc2 : @CompactSpace Z m₂.toUniformSpace.toTopologicalSpace := htop ▸ hc
  exact (@isSeparatedTuple_iff_of_uniformContinuous Z Z m₁ m₂ (Equiv.refl Z)
    (uniformContinuous_id_of_compact_eq m₁ m₂ htop hc)
    (uniformContinuous_id_of_compact_eq m₂ m₁ htop.symm hc2) f f (fun _ ↦ rfl) n x).symm

end Conjugacy

end ScrambledSetsAndConjugacy

end Dynamics
